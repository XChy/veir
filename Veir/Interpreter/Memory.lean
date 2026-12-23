module

public import Veir.ForLean
public import Veir.Interfaces.DataLayoutInterfaces
import all Veir.Interfaces.DataLayoutInterfaces
public import Veir.IR.SymbolRef
public import Veir.Interpreter.RuntimeValue.Basic
public import Veir.Interpreter.Interp
public import Std.Data.ExtHashMap
import Veir.Data.Casting
import all Veir.Data.Pointer.Basic

public section

open Veir.Data
open Veir.Data.LLVM (Ptr)

namespace Veir

/--
  A memory object: `size` bytes from `base`.
  Its bytes live in `MemoryState.bytes`.
-/
@[ext]
structure MemoryObject where
  /-- The physical address of the first byte of the object. -/
  base : UInt64
  size : Nat

/-- Exclusive size bound for LLVM objects with the interpreter's 64-bit index type. -/
abbrev MemoryObject.sizeLimit : Nat := 2 ^ 63

/-- LLVM LangRef, Allocated Objects. The size must fit in a signed index,
    and even the one-past address must fit in the unsigned address space. -/
@[expose]
def MemoryObject.Valid (obj : MemoryObject) : Prop :=
  obj.size < sizeLimit ∧ obj.base.toNat + obj.size < 2 ^ 64

instance (obj : MemoryObject) : Decidable obj.Valid := by
  unfold MemoryObject.Valid
  infer_instance

/-- Check validity here too, since callers can supply objects not created by `alloc`. -/
def MemoryObject.holds (obj : MemoryObject) (addr : UInt64) (size : Nat) : Bool :=
  obj.Valid ∧ obj.base.toNat ≤ addr.toNat ∧ addr.toNat + size ≤ obj.base.toNat + obj.size

/-- A byte of memory and its poison bits; a set bit is poison. -/
structure MemoryByte where
  value : UInt8
  poison : UInt8
  fragment : Option PointerFragment := none

/-- The byte that memory holds before anything is stored to it. -/
def MemoryByte.poisoned : MemoryByte := ⟨0, 0xff, none⟩

/--
  Memory state during interpretation. Memory is one byte store keyed by
  physical address, and an object is a range of it; a byte nothing stored to
  is poison.

  Objects are disjoint. Every allocation picks a base that `CanPlace` allows,
  which maintains this, but nothing here enforces it.
-/
@[ext]
structure MemoryState where
  bytes : Std.ExtHashMap UInt64 MemoryByte
  objects : Array MemoryObject
  /-- The index in `objects` of each global and function, keyed by its decoded name. -/
  globals : Std.HashMap ByteArray Nat := {}

/--
  Object 0 is the null object at address 0. It holds no bytes, so every access
  through a null pointer is out of bounds.
-/
def MemoryState.empty : MemoryState := { bytes := {}, objects := #[⟨0, 0⟩] }

instance : Inhabited MemoryState where
  default := MemoryState.empty

/-- The byte at `addr`. -/
def MemoryState.byte (mem : MemoryState) (addr : UInt64) : MemoryByte :=
  mem.bytes.getD addr .poisoned

/-- Default for direct memory requests and non-LLVM bump allocations. -/
def MemoryState.objectAlignment : UInt64 := 16

/--
  The low addresses below which no object is allocated, so that a small
  integer never denotes an object and the null object stays alone there.
-/
def MemoryState.arenaSize : UInt64 := 0x10000

/-- Look up the allocation named by a pointer, independently of its current address. -/
def MemoryState.getObject? (mem : MemoryState) (p : Pointer) : Option MemoryObject :=
  p.object.bind (mem.objects[·]?)

/--
  The pointer that the physical address `addr` denotes: one without an object, which may access
  any object that holds the bytes (see `checkAccess`).
-/
def MemoryState.decode (_mem : MemoryState) (addr : UInt64) : Pointer :=
  ⟨none, addr⟩

/-- The pointer to the start of the object of the global `symbol`, if the memory has it. -/
def MemoryState.pointerToGlobal (mem : MemoryState) (symbol : ByteArray) : Option Pointer := do
  let i ← mem.globals[symbol]?
  let obj ← mem.objects[i]?
  return ⟨some i, obj.base⟩

/-- The pointer to the global named by `ref`, if the memory has it. -/
def MemoryState.pointerToGlobalRef (mem : MemoryState) (ref : FlatSymbolRefAttr) :
    Option Pointer := do
  mem.pointerToGlobal (← ref.getName?)

/-- The decoded name of the global whose object starts at `p`, if any. -/
def MemoryState.globalAt? (mem : MemoryState) (p : Pointer) : Option ByteArray :=
  mem.globals.keys.find? (mem.pointerToGlobal · = some p)

/-- Check the full byte count before converting it to the machine address width. -/
def memorySize (n : Nat) : Interp UInt64 :=
  if n < MemoryObject.sizeLimit then return n.toUInt64 else Interp.ub none

/-!
  ## Allocation: the memory model

  Allocation is split between the memory model, which says where a new object may go,
  and an allocator, which picks one of those places.

  The memory model (this section) says which placements are legal (`CanPlace`), when an
  allocation is impossible (`OutOfMemory`), and how a chosen placement is recorded (`place`).

  The CTree semantics leaves the pick to a nondeterministic choice (`AllocC`),
  while the deterministic LLVM interpreter and the default runner share a complete search.
-/

/--
  The `size` bytes at `base` and the object `obj` share no byte, with at least one
  unused byte between them.
-/
@[expose]
def MemoryObject.Apart (obj : MemoryObject) (base : UInt64) (size : Nat) : Prop :=
  obj.base.toNat + obj.size < base.toNat ∨ base.toNat + size < obj.base.toNat

/--
  `base` is a legal address for a new object of `size` bytes in `mem`: aligned, above
  the arena, with its end and a guard byte inside the address space, and apart from
  every object already present.

  The semantics lets an allocation pick any of these placements.
-/
structure MemoryState.CanPlace (mem : MemoryState) (base size : UInt64)
    (alignment : Nat := objectAlignment.toNat) : Prop where
  aligned : base.toNat % alignment = 0
  aboveArena : arenaSize.toNat ≤ base.toNat
  fits : base.toNat + size.toNat + 1 ≤ 2 ^ 64
  apart : ∀ obj ∈ mem.objects, obj.Apart base size.toNat

/-- Availability in this layout, independent of any placement strategy.
The LLVM object size limit is checked separately by `memorySize`. -/
def MemoryState.CanAllocate (mem : MemoryState) (size : UInt64)
    (alignment : Nat := objectAlignment.toNat) : Prop :=
  ∃ base, mem.CanPlace base size alignment

/-- Local exhaustion. Different earlier choices may have left a larger contiguous gap. -/
def MemoryState.OutOfMemory (mem : MemoryState) (size : UInt64)
    (alignment : Nat := objectAlignment.toNat) : Prop :=
  ¬ mem.CanAllocate size alignment

namespace MemoryState
variable {m : MemoryState} {base size : UInt64} {alignment : Nat}

theorem canAllocate_of_canPlace (h : m.CanPlace base size alignment) : m.CanAllocate size alignment :=
  ⟨base, h⟩

theorem not_outOfMemory_of_canPlace (h : m.CanPlace base size alignment) : ¬ m.OutOfMemory size alignment :=
  fun oom => oom (canAllocate_of_canPlace h)

theorem CanPlace.valid (h : m.CanPlace base size alignment) (small : size.toNat < MemoryObject.sizeLimit) :
    (MemoryObject.mk base size.toNat).Valid :=
  ⟨small, Nat.lt_of_succ_le h.fits⟩

instance (mem : MemoryState) (addr len : UInt64) (alignment : Nat) : Decidable (mem.CanPlace addr len alignment) :=
  decidable_of_iff (addr.toNat % alignment = 0 ∧ arenaSize.toNat ≤ addr.toNat ∧
    addr.toNat + len.toNat + 1 ≤ 2 ^ 64 ∧ ∀ obj ∈ mem.objects,
      obj.base.toNat + obj.size < addr.toNat ∨ addr.toNat + len.toNat < obj.base.toNat)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun h => ⟨h.aligned, h.aboveArena, h.fits, h.apart⟩⟩

end MemoryState

/-- Record a new object of `size` bytes at `base`, and return a pointer to its start. -/
def MemoryState.place (mem : MemoryState) (base size : UInt64) : MemoryState × Pointer :=
  ({ mem with objects := mem.objects.push ⟨base, size.toNat⟩ }, ⟨some mem.objects.size, base⟩)

/-! ## Deterministic allocation -/

/--
  The lowest address past every object, with a guard byte, and past the arena, rounded up
  to the requested alignment. Everything from here up is free.

  This is only a fast path. Lower gaps can still be usable.
-/
def MemoryState.nextBase (mem : MemoryState) (alignment : Nat := objectAlignment.toNat) : Nat :=
  let past := mem.objects.foldl (init := arenaSize.toNat) fun past obj =>
    max past (obj.base.toNat + obj.size + 1)
  alignTo past alignment

/-- Every term of a running `max` is below its result. -/
private theorem le_foldl_max (f : MemoryObject → Nat) (l : List MemoryObject) (init : Nat) :
    init ≤ l.foldl (fun past obj => max past (f obj)) init ∧
      ∀ obj ∈ l, f obj ≤ l.foldl (fun past obj => max past (f obj)) init := by
  induction l generalizing init with
  | nil => simp
  | cons o l ih =>
    obtain ⟨h1, h2⟩ := ih (max init (f o))
    refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
    intro obj hobj
    simp only [List.mem_cons] at hobj
    rcases hobj with rfl | hobj
    · simp only [List.foldl_cons]; omega
    · exact h2 obj hobj

private theorem le_alignTo (n a : Nat) : n ≤ alignTo n a := by
  unfold alignTo
  split
  · exact Nat.le_refl _
  · have h := Nat.div_add_mod (n + a - 1) a
    rw [Nat.mul_comm] at h
    have := Nat.mod_lt (n + a - 1) (show 0 < a by omega)
    omega

private theorem alignTo_mod (n : Nat) {a : Nat} (pos : 0 < a) : alignTo n a % a = 0 := by
  simp [alignTo, Nat.ne_of_gt pos, Nat.mul_mod_left]

private theorem alignTo_le_aligned {n b a : Nat} (le : n ≤ b) (pos : 0 < a)
    (aligned : b % a = 0) : alignTo n a ≤ b := by
  rw [alignTo, ite_eq_right (Nat.ne_of_gt pos)]
  have eq := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero aligned)
  have h : (n + a - 1) / a < b / a + 1 := by
    rw [Nat.div_lt_iff_lt_mul pos, Nat.add_mul, Nat.one_mul, eq]
    omega
  exact Nat.le_trans (Nat.mul_le_mul_right a (Nat.le_of_lt_succ h)) (Nat.le_of_eq eq)

/-- `nextBase` is a legal placement whenever the object fits below `2 ^ 64`. -/
theorem MemoryState.canPlace_nextBase (mem : MemoryState) (size : UInt64) {alignment : Nat}
    (pos : 0 < alignment) (h : mem.nextBase alignment + size.toNat + 1 ≤ 2 ^ 64) :
    mem.CanPlace (mem.nextBase alignment).toUInt64 size alignment := by
  have hnat : (mem.nextBase alignment).toUInt64.toNat = mem.nextBase alignment :=
    UInt64.toNat_ofNat_of_lt' (by simp [UInt64.size]; omega)
  obtain ⟨hinit, hobjs⟩ := le_foldl_max (fun obj => obj.base.toNat + obj.size + 1)
    mem.objects.toList arenaSize.toNat
  rw [Array.foldl_toList] at hinit hobjs
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnat]; exact alignTo_mod _ pos
  · rw [hnat]; exact Nat.le_trans hinit (le_alignTo _ _)
  · rw [hnat]; exact h
  · intro obj hobj
    left
    rw [hnat]
    exact Nat.le_trans (hobjs obj (by simpa using hobj)) (le_alignTo _ _)

/-- Use the aligned tail when it fits, without wrapping the address. -/
def MemoryState.bumpBase? (mem : MemoryState) (size : UInt64)
    (alignment : Nat := objectAlignment.toNat) :
    Option { base : UInt64 // mem.CanPlace base size alignment } :=
  if h : 0 < alignment ∧ mem.nextBase alignment + size.toNat + 1 ≤ 2 ^ 64 then
    some ⟨(mem.nextBase alignment).toUInt64, mem.canPlace_nextBase size h.1 h.2⟩
  else none

namespace MemoryState

/-- A gap starts at the arena or immediately after an object's guard byte.
Compute boundaries in Nat so that even an invalid input cannot wrap a bound. -/
private def boundaries (m : MemoryState) : List Nat :=
  arenaSize.toNat :: m.objects.toList.map (fun obj => obj.base.toNat + obj.size + 1)

/-- Slide a legal base down to the first aligned address after the largest
preceding boundary. Objects on the right stay disjoint because the end only decreases. -/
private theorem boundary_complete {m : MemoryState} {base size : UInt64} {alignment : Nat}
    (h : m.CanPlace base size alignment) :
    ∃ n ∈ m.boundaries, m.CanPlace (alignTo n alignment).toUInt64 size alignment := by
  let left := m.boundaries.filter (· ≤ base.toNat)
  have arena : arenaSize.toNat ∈ left :=
    List.mem_filter.mpr ⟨List.mem_cons_self, decide_eq_true h.aboveArena⟩
  let n := left.max (List.ne_nil_of_mem arena)
  have hn : n ∈ left := List.max_mem _
  obtain ⟨mem, le⟩ := List.mem_filter.mp hn
  have bound : n ≤ base.toNat := of_decide_eq_true le
  have lower : arenaSize.toNat ≤ n := List.le_max_of_mem arena
  have pos : 0 < alignment := by
    have := h.aligned
    have lo := h.aboveArena
    have arenaPos : arenaSize.toNat = 0x10000 := rfl
    by_cases z : alignment = 0
    · rw [z, Nat.mod_zero] at this
      omega
    omega
  have upper := alignTo_le_aligned bound pos h.aligned
  have low := le_alignTo n alignment
  have round : (alignTo n alignment).toUInt64.toNat = alignTo n alignment :=
    UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt upper base.toNat_lt)
  refine ⟨n, mem, ?_, by omega, by have := h.fits; omega, ?_⟩
  · rw [round]; exact alignTo_mod n pos
  · intro obj ho
    rcases h.apart obj ho with before | after
    · have hx : obj.base.toNat + obj.size + 1 ∈ left := by
        apply List.mem_filter.mpr
        exact ⟨List.mem_cons_of_mem _ (List.mem_map.mpr ⟨obj, by simpa, rfl⟩),
          decide_eq_true before⟩
      have : obj.base.toNat + obj.size + 1 ≤ n := List.le_max_of_mem hx
      exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- Try the bump placement first. Only on overflow, test at most one candidate
per object plus the arena start, in object-table order. -/
def findBase? (m : MemoryState) (size : UInt64) (alignment : Nat := objectAlignment.toNat) :
    Option {b // m.CanPlace b size alignment} :=
  match m.bumpBase? size alignment with
  | some b => some b
  | none =>
    let fits := fun n => decide (m.CanPlace (alignTo n alignment).toUInt64 size alignment)
    match h : m.boundaries.find? fits with
    | some n => some ⟨(alignTo n alignment).toUInt64, of_decide_eq_true (List.find?_some (p := fits) h)⟩
    | none => none

theorem findBase?_eq_none_iff {m : MemoryState} {size : UInt64} {alignment : Nat} :
    m.findBase? size alignment = none ↔ m.OutOfMemory size alignment := by
  constructor
  · intro h ⟨base, legal⟩
    obtain ⟨n, hn, ok⟩ := boundary_complete legal
    unfold findBase? at h
    split at h
    · cases h
    dsimp only at h
    split at h
    · cases h
    · next heq => exact List.find?_eq_none.mp heq n hn (decide_eq_true ok)
  · intro oom
    cases m.findBase? size alignment with
    | none => rfl
    | some b => exact (not_outOfMemory_of_canPlace b.property oom).elim

theorem findBase?_isSome_iff {m : MemoryState} {size : UInt64} {alignment : Nat} :
    (m.findBase? size alignment).isSome ↔ m.CanAllocate size alignment := by
  simp [Option.isSome_iff_ne_none, findBase?_eq_none_iff, OutOfMemory]

/-- Keep the original bump-only policy for non-LLVM stack operations and symbol setup. -/
def allocBump (mem : MemoryState) (size : UInt64) : Interp (MemoryState × Pointer) :=
  if size.toNat ≥ MemoryObject.sizeLimit then Interp.ub none else
  match mem.bumpBase? size with
  | some base => return mem.place base.1 size
  | none => Interp.fail none

/-- Deterministic LLVM allocation. Exhaustion of all legal placements is UB. -/
def alloc (mem : MemoryState) (size : UInt64) (alignment : Nat := objectAlignment.toNat) :
    Interp (MemoryState × Pointer) :=
  if size.toNat ≥ MemoryObject.sizeLimit then Interp.ub none else
  match mem.findBase? size alignment with
  | some base => return mem.place base.1 size
  | none => Interp.ub none

end MemoryState

/--
  Check if an access of `size` bytes at `p` is allowed.
-/
def MemoryState.checkAccess (mem : MemoryState) (p : Pointer) (size : UInt64) : Interp Unit := do
  -- An access of zero bytes is allowed at any offset, in bounds or not.
  if size = 0 then return ()

  -- A pointer without provenance may access any object that holds the bytes.
  if p.object.isNone then
    if mem.objects.any (·.holds p.address size.toNat) then return ()
    Interp.ub none

  let some obj := mem.getObject? p | Interp.ub none

  -- The `size` bytes must lie inside the object.
  if obj.holds p.address size.toNat then return ()

  Interp.ub none

/-- An access that succeeds through a pointer succeeds through its wildcard. -/
theorem MemoryState.checkAccess_wildcard_of_ok {mem : MemoryState} {p : Pointer} {size : UInt64}
    (h : mem.checkAccess p size = .ok ()) : mem.checkAccess p.wildcard size = .ok () := by
  rcases p with ⟨_ | o, a⟩
  · rwa [← Pointer.mk_none_eq_wildcard]
  · rw [← Pointer.mk_none_eq_wildcard]
    -- The object of the pointer is one that holds the bytes.
    rcases hobj : mem.objects[o]? with _ | obj
    · by_cases h0 : size = 0 <;> simp_all [MemoryState.checkAccess, MemoryState.getObject?]
    · have : obj.holds a size.toNat → mem.objects.any (·.holds a size.toNat) := fun h =>
        Array.any_eq_true'.mpr ⟨obj, Array.mem_of_getElem? hobj, h⟩
      by_cases h0 : size = 0 <;> by_cases hholds : obj.holds a size.toNat <;>
        simp_all [MemoryState.checkAccess, MemoryState.getObject?]

/-- A computation after an access check that succeeds through a pointer, and its wildcard. -/
theorem MemoryState.bind_checkAccess_wildcard_of_ok {α : Type} {mem : MemoryState} {p : Pointer}
    {size : UInt64} {k : Unit → Interp α} {v : α} (h : (mem.checkAccess p size >>= k) = .ok v) :
    (mem.checkAccess p.wildcard size >>= k) = .ok v := by
  cases hc : mem.checkAccess p size with
  | ok u => cases u; rw [hc] at h; rwa [checkAccess_wildcard_of_ok hc]
  | _ => simp [hc] at h

/--
  Check that `p` is aligned to `alignment` bytes.
  Yields UB if the address is not a multiple of the alignment.
-/
def Data.Pointer.checkAlignment (p : Pointer) (alignment : Nat) : Interp Unit :=
  if alignment = 0 ∨ p.address.toNat % alignment = 0 then return () else Interp.ub none

/-- The alignment of a pointer is that of its address. -/
@[simp, grind =]
theorem Data.Pointer.checkAlignment_wildcard (p : Data.Pointer) (alignment : Nat) :
    p.wildcard.checkAlignment alignment = p.checkAlignment alignment := by
  simp only [Data.Pointer.checkAlignment, Data.Pointer.wildcard_address]

/--
  Store raw bytes to the given address in memory,
  and set the corresponding poison bits as requested (by default, unset).
  Yields UB if the access is out of bounds.
-/
def MemoryState.store (mem : MemoryState) (p : Pointer) (val : ByteArray)
    (poison : ByteArray := ByteArray.replicate val.size 0) (h : poison.size = val.size := by grind)
    (tags : ByteProvenance := #[]) : Interp MemoryState := do
  mem.checkAccess p val.size.toUInt64
  let mut bytes := mem.bytes
  for hi : i in [0:val.size] do
    bytes := bytes.insert (p.address + i.toUInt64)
      ⟨val[i], poison[i]'(h ▸ hi.upper), tags[i]?.join⟩
  return { mem with bytes }

/--
  Poison the given number n of bytes, starting from the given address in memory.
  Yields UB if the access is out of bounds.
-/
def MemoryState.empoison (mem : MemoryState) (p : Pointer) (n : Nat) : Interp MemoryState :=
  mem.store p (ByteArray.replicate n 0) (ByteArray.replicate n 0xff) (by simp)

/--
  Recover a pointer only from its complete, ordered representation. Mixed or
  untagged bytes retain their address bits but grant no access to any object.
-/
def MemoryState.ptrOfByte (_mem : MemoryState) (b : Data.LLVM.Byte 64)
    (tags : ByteProvenance) : Ptr := Id.run do
  if b.poison ≠ 0 then return .poison
  let address := b.toUInt64
  if let some (some first) := tags[0]? then
    let p := first.pointer
    if p.address == address && tags == ByteProvenance.ofPtr (.val p) then return .val p
  return .val { Pointer.null with address }

/-- Read tags after the corresponding load has checked the access. -/
def MemoryState.loadTags (mem : MemoryState) (address : UInt64) (size : Nat) : ByteProvenance :=
  ByteProvenance.normalize <| Array.ofFn fun i : Fin size =>
    (mem.byte (address + i.val.toUInt64)).fragment

/-- The pointer at the address `i`. -/
def MemoryState.ptrFromInt (mem : MemoryState) : Data.LLVM.Int 64 → Ptr
  | .val v => .val (mem.decode (UInt64.ofBitVec v))
  | .poison => .poison

/--
  Store the `w` bits of `val` in `w / 8` bytes at `p`, with the bits set in `poison` poison.
  Yields UB if the access is out of bounds.
-/
def MemoryState.storeBits {w : Nat} (mem : MemoryState) (p : Pointer) (val poison : BitVec w)
    : Interp MemoryState :=
  let bytes (v : BitVec w) : ByteArray :=
    ⟨Array.ofFn fun (i : Fin (w / 8)) => UInt8.ofBitVec (v.extractLsb' (8 * i) 8)⟩
  mem.store p (bytes val) (bytes poison) (by simp [bytes, ByteArray.size])

/-- Store the 64 bits of `v`, poison bits included, at `p`. -/
def MemoryState.storeByte64 (mem : MemoryState) (p : Pointer) (v : Data.LLVM.Byte 64)
    (tags : ByteProvenance) : Interp MemoryState :=
  mem.store p (UInt64.ofBitVec v.val).toByteArrayLE (UInt64.ofBitVec v.poison).toByteArrayLE
    (by simp) tags

/--
  Store the integer `v` at `p`, in the fewest whole bytes that hold it. A defined
  value has zero padding; storing poison poisons the padding too, as a zero
  extension followed by a byte-sized store.
  Yields UB if the access is out of bounds.
-/
def MemoryState.storeInt {n : Nat} (mem : MemoryState) (p : Pointer) (v : Data.LLVM.Int n)
    : Interp MemoryState :=
  let w := 8 * ((n + 7) / 8)
  match v with
  | .val v => mem.storeBits p (v.setWidth w) 0
  | .poison => mem.empoison p (w / 8)

/-- The address of lane `i` of a vector at `p` whose lanes take `laneBytes` bytes each. -/
def Data.Pointer.lane (p : Pointer) (laneBytes i : Nat) : Pointer :=
  p.addBytes (i * laneBytes)

/--
  Store an LLVM value to memory.
  Yields UB if the access is out of bounds or the address is 0.

  The lanes of a vector are stored one after the other, lowest lane first. Only
  vectors whose lanes are whole bytes are supported: LLVM packs the lanes of
  other vectors bit by bit.
-/
def MemoryState.llvmStore (mem : MemoryState) (p : Pointer) (val : RuntimeValue)
    : Interp MemoryState :=
  if p = .null then Interp.ub none else
  match val with
  | .int _ v => mem.storeInt p v
  | .byte 8 v tags =>
      mem.store p (ByteArray.empty.push (UInt8.ofBitVec v.val))
        (ByteArray.empty.push (UInt8.ofBitVec v.poison)) (by simp) tags
  | .byte 64 v tags => mem.storeByte64 p v tags
  | .addr q => mem.storeByte64 p q.toByte (ByteProvenance.ofPtr q)
  | .vec n lanes => do
      if n = 0 ∨ n % 8 ≠ 0 then none else
      mem.checkAccess p (← memorySize (lanes.size * (n / 8)))
      lanes.zipIdx.foldlM (fun mem (lane, i) => mem.storeInt (p.lane (n / 8) i) lane) mem
  | _ => none

/--
  Load raw bytes from the given memory address.
  Yields UB if the access is out of bounds.
-/
def MemoryState.load (mem : MemoryState) (p : Pointer) (size : UInt64) : Interp ByteArray := do
  mem.checkAccess p size
  return ⟨Array.ofFn fun (i : Fin size.toNat) => (mem.byte (p.address + i.val.toUInt64)).value⟩

/--
  Load bitwise poison status of the given memory address.
  Yields UB if the access is out of bounds.
-/
def MemoryState.loadPoison (mem : MemoryState) (p : Pointer) (size : UInt64) : Interp ByteArray := do
  mem.checkAccess p size
  return ⟨Array.ofFn fun (i : Fin size.toNat) => (mem.byte (p.address + i.val.toUInt64)).poison⟩

/--
  Check if any of the `size` bytes at the given memory address `p` is poison.
  Yields UB if the access is out of bounds.
-/
def MemoryState.hasPoison (mem : MemoryState) (p : Pointer) (size : UInt64) : Interp Bool := do
  let poisonMask ← mem.loadPoison p size
  let mut poison := false
  for b in poisonMask do
    if b ≠ 0 then
      poison := true
      break
  return poison

/-- Load the `w` bits at `p`, poison bits included. Yields UB if the access is out of bounds. -/
def MemoryState.loadByte (mem : MemoryState) (p : Pointer) (w : Nat)
    : Interp (Data.LLVM.Byte w) := do
  if w % 8 ≠ 0 then none else
  let size := (w / 8).toUInt64
  let poison := (← mem.loadPoison p size).toBitVecLE w
  let val := (← mem.load p size).toBitVecLE w
  return ⟨val &&& ~~~poison, poison, by ext; simp⟩

/--
  Loads a `w`-bit integer from `p`. It is poison if any of the accessed bits is poison, so
  translating `llvm.load` to `g_load` is exact, and splitting a `g_load` is a refinement. A width
  that is not a multiple of 8 reads the fewest whole bytes that hold it and truncates with `nuw`:
  nonzero or poison padding makes the result poison, as in LLVM's load semantics.
  Yields UB if the access is out of bounds or `p` is null.
-/
def MemoryState.intLoad (mem : MemoryState) (p : Pointer) (w : Nat)
    : Interp (Data.LLVM.Int w) := do
  if p = .null then Interp.ub none else
  if hw : w % 8 = 0 then
    return (← mem.loadByte p w).toInt
  else
    let b ← mem.loadByte p (8 * ((w + 7) / 8))
    return b.toInt.trunc w (nuw := true) (_h := by omega)

/-- Read a whole-byte lane within an already checked vector access. -/
private def MemoryState.readLane (mem : MemoryState) (addr : UInt64) (w : Nat) :
    Data.LLVM.Byte w :=
  let bytes := Array.ofFn fun i : Fin (w / 8) => mem.byte (addr + i.val.toUInt64)
  let poison := (ByteArray.mk (bytes.map (·.poison))).toBitVecLE w
  let val := (ByteArray.mk (bytes.map (·.value))).toBitVecLE w
  ⟨val &&& ~~~poison, poison, by ext; simp⟩

/--
  Load an LLVM value from the given memory address.
  Yields UB if access is out of bounds or the address is 0.

  An integer or pointer load with any poison bit is poison as a whole, a
  `byte` load keeps poison per bit, and a vector load is poison per lane.

  Together with fresh memory being poison, this is the semantics proposed in
  "Towards Removing Undef Values from LLVM IR" (Lobo et al., PLDI 2026), not
  LangRef's, where uninitialized memory reads as `undef`.
  As Clang relies still on `undef` semantics, e.g., for a bitfield or an integer
  copy of a struct with uninitialized padding, we sometimes introduce UB where
  we should not. The solution is to introduce a freezing load to LLVM and VeIR
  and ensure that all frontends are using them.
-/
def MemoryState.llvmLoad (mem : MemoryState) (p : Pointer) (type : TypeAttr)
    : Interp RuntimeValue := do
  if p = .null then Interp.ub none else
  match type.val with
  | Attribute.integerType { bitwidth := 8, .. } =>
      let ba ← mem.load p 1
      if ← mem.hasPoison p 1 then return .int 8 .poison
      return .int 8 (.val ba[0]!.toNat)
  | Attribute.integerType { bitwidth := 16, .. } =>
      let ba ← mem.load p 2
      if ← mem.hasPoison p 2 then return .int 16 .poison
      return .int 16 (.val (ba.toBitVecLE 16))
  | Attribute.integerType { bitwidth := 32, .. } =>
      let ba ← mem.load p 4
      if ← mem.hasPoison p 4 then return .int 32 .poison
      return .int 32 (.val (ba.toBitVecLE 32))
  | Attribute.integerType { bitwidth := 64, .. } =>
      let ba ← mem.load p 8
      if ← mem.hasPoison p 8 then return .int 64 .poison
      return .int 64 (.val (BitVec.ofNat 64 ba.toUInt64LE!.toNat))
  | Attribute.integerType { bitwidth := n, .. } =>
      return .int n (← mem.intLoad p n)
  | Attribute.byteType { bitwidth := 8 } =>
      return .byte 8 (← mem.loadByte p 8) (mem.loadTags p.address 1)
  | Attribute.byteType { bitwidth := 64 } =>
      return .byte 64 (← mem.loadByte p 64) (mem.loadTags p.address 8)
  | Attribute.llvmPointerType _ =>
      return .addr (mem.ptrOfByte (← mem.loadByte p 64) (mem.loadTags p.address 8))
  | Attribute.vectorType vecType =>
      /- Each lane is loaded as an integer, so poison is per lane. A scalable
         vector has no lane count here, and lanes that are not whole bytes are
         packed bit by bit in LLVM, which is not modelled. -/
      if vecType.isScalable then none else
      let some (w, lanes) := RuntimeValue.vectorLanes? vecType 1 | none
      if w = 0 ∨ w % 8 ≠ 0 then none else
      let size ← memorySize (lanes * (w / 8))
      mem.checkAccess p size
      -- After checking the entire vector, read each lane directly by address.
      return .vec w ((Array.range lanes).map fun i =>
        (mem.readLane (p.lane (w / 8) i).address w).toInt)
  | _ => none

/--
  A load that succeeds through a pointer loads the same through its wildcard: it reads the
  pointer only through one access check and its address.
-/
theorem MemoryState.llvmLoad_wildcard_of_ok {mem : MemoryState} {p : Pointer} {type : TypeAttr}
    {v : RuntimeValue} (h : mem.llvmLoad p type = .ok v) :
    mem.llvmLoad p.wildcard type = .ok v := by
  revert h
  unfold MemoryState.llvmLoad
  by_cases hnull : p = .null
  · simp [hnull]
  simp only [hnull, Pointer.wildcard_ne_null, ↓reduceIte]
  split <;> (try simp only [MemoryState.intLoad, hnull, Pointer.wildcard_ne_null, ↓reduceIte])
  all_goals try split
  all_goals (try simp only [*, MemoryState.load, MemoryState.loadPoison, MemoryState.hasPoison,
    MemoryState.loadByte, Nat.reduceMod, Nat.reduceDiv, Nat.mul_mod_right, ne_eq,
    not_true_eq_false, ↓reduceIte, bind_assoc, pure_bind, Interp.bind_bind_self,
    Pointer.wildcard_address]) <;>
    first
      | exact MemoryState.bind_checkAccess_wildcard_of_ok
      | exact id
      | split <;> try exact id
  split
  · exact id
  simp only [Pointer.lane, Pointer.addBytes, Pointer.wildcard_address, memorySize]
  split
  · exact MemoryState.bind_checkAccess_wildcard_of_ok
  · simp

/-- The type `b8`, which keeps the poison bits of a byte loaded from memory. -/
def byte8Type : TypeAttr := TypeAttr.of LLVM.ByteType ⟨8⟩

/--
  `llvm.intr.memset`: store the `i8` value `val` to each of the `len` bytes at `p`,
  one byte at a time.
-/
def MemoryState.memset (mem : MemoryState) (p : Pointer) (val : RuntimeValue) (len : Nat)
    : Interp MemoryState := do
  let mut mem := mem
  for i in [0:len] do
    mem ← mem.llvmStore (p.addBytes i) val
  return mem

/--
  `llvm.intr.memcpy`: copy `len` bytes, poison bits included, from `src` to `dst`,
  one `b8` load and store at a time in increasing order. Either `dst` and `src`
  have the same address, or the `len` bytes at `dst` and at `src` do not overlap;
  any other overlap is UB.
-/
def MemoryState.memcpy (mem : MemoryState) (dst src : Pointer) (len : Nat)
    : Interp MemoryState := do
  let d := dst.address.toNat
  let s := src.address.toNat
  if d ≠ s ∧ d < s + len ∧ s < d + len then Interp.ub none
  let mut mem := mem
  for i in [0:len] do
    mem ← mem.llvmStore (dst.addBytes i) (← mem.llvmLoad (src.addBytes i) byte8Type)
  return mem

/--
  `llvm.intr.memmove`: copy `len` bytes, poison bits included, from `src` to `dst`.
  The regions may overlap, and afterwards `dst` holds what `src` held before the
  call. As in C's `memmove`, the bytes go through a temporary buffer.
-/
def MemoryState.memmove (mem : MemoryState) (dst src : Pointer) (len : Nat)
    : Interp MemoryState := do
  let mut bytes := #[]
  for i in [0:len] do
    bytes := bytes.push (← mem.llvmLoad (src.addBytes i) byte8Type)
  let mut mem := mem
  for i in [0:len] do
    mem ← mem.llvmStore (dst.addBytes i) bytes[i]!
  return mem

end Veir
