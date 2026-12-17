module

public import Veir.ForLean
public import Veir.Interpreter.RuntimeValue.Basic
public import Veir.Interpreter.Interp
public import Std.Data.ExtHashMap
import Veir.Data.Casting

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

  Objects are disjoint, and each new one starts past every object already
  present, which `alloc` maintains but nothing here enforces.
-/
@[ext]
structure MemoryState where
  bytes : Std.ExtHashMap UInt64 MemoryByte
  objects : Array MemoryObject
  /-- The object of each global and function, by its symbol, such as `@g`. -/
  globals : Std.HashMap String Nat := {}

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

/-- Every object starts at a multiple of this many bytes. -/
def MemoryState.objectAlignment : UInt64 := 16

/--
  The low addresses below which no object is allocated, so that a small
  integer never denotes an object and the null object stays alone there.
-/
def MemoryState.arenaSize : UInt64 := 0x10000

/--
  The address of the next object: past the end of every object with a guard
  byte between them and past the arena, rounded up to `objectAlignment`.

  TODO: This is a simplification. Eventually, addresses should be
  non-deterministic.
-/
def MemoryState.nextBase (mem : MemoryState) : Nat :=
  let past := mem.objects.foldl (init := arenaSize.toNat) fun past obj =>
    max past (obj.base.toNat + obj.size + 1)
  (past + objectAlignment.toNat - 1) / objectAlignment.toNat * objectAlignment.toNat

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
def MemoryState.pointerToGlobal (mem : MemoryState) (symbol : String) : Option Pointer := do
  let i ← mem.globals[symbol]?
  let obj ← mem.objects[i]?
  return ⟨some i, obj.base⟩

/-- The global whose object starts at `p`, if the memory has one. -/
def MemoryState.globalAt? (mem : MemoryState) (p : Pointer) : Option String :=
  mem.globals.keys.find? (mem.pointerToGlobal · = some p)

/-- Check the full byte count before converting it to the machine address width. -/
def memorySize (n : Nat) : Interp UInt64 :=
  if n < MemoryObject.sizeLimit then return n.toUInt64 else Interp.ub none

/--
  Allocate `size` bytes and return a pointer to the start of the allocation.

  An oversized object is UB. If a valid size leaves no room for the object
  and its guard byte, the interpreter fails to execute this allocation.
-/
def MemoryState.alloc (mem : MemoryState) (size : UInt64) : Interp (MemoryState × Pointer) :=
  if size.toNat ≥ MemoryObject.sizeLimit then Interp.ub none else
  let base := mem.nextBase
  if base + size.toNat + 1 > 2 ^ 64 then Interp.fail none else
  let index := mem.objects.size
  return ({ mem with objects := mem.objects.push ⟨base.toUInt64, size.toNat⟩ },
    ⟨some index, base.toUInt64⟩)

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

  let some obj := mem.getObject? p | Interp.fail none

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
  Store an LLVM value to memory.
  Yields UB if the access is out of bounds or the address is 0.
-/
def MemoryState.llvmStore (mem : MemoryState) (p : Pointer) (val : RuntimeValue)
    : Interp MemoryState :=
  if p = .null then Interp.ub none else
  match val with
  | .int n v =>
      -- An integer takes the fewest whole bytes that hold it. Defined values have zero padding;
      -- storing poison poisons the padding too, as a zero extension followed by a byte-sized store.
      let w := 8 * ((n + 7) / 8)
      match v with
      | .val v => mem.storeBits p (v.setWidth w) 0
      | .poison => mem.empoison p (w / 8)
  | .byte 8 v tags =>
      mem.store p (ByteArray.empty.push (UInt8.ofBitVec v.val))
        (ByteArray.empty.push (UInt8.ofBitVec v.poison)) (by simp) tags
  | .byte 64 v tags => mem.storeByte64 p v tags
  | .addr q => mem.storeByte64 p q.toByte (ByteProvenance.ofPtr q)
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

/--
  Load an LLVM value from the given memory address.
  Yields UB if access is out of bounds or the address is 0.

  An integer or pointer load with any poison bit is poison as a whole, and a
  `byte` load keeps poison per bit.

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
