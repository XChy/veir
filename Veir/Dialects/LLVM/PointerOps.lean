module

public import Veir.Dialects.LLVM.Properties
public import Veir.Interpreter.Memory
public import Veir.Interfaces.DataLayoutInterfaces

open Veir.Data
namespace Veir.Llvm
public section

/-- The entire path, including its endpoints, must fit one allocation.
For a wildcard the witness must be the same for all intermediate addresses. -/
def gepInBounds (mem : MemoryState) (p : Pointer) (lo hi : UInt64) : Bool :=
  let covers := fun (obj : MemoryObject) => obj.holds lo 0 && obj.holds hi 0
  match p.provenance with
  | .lost => false
  | .object _ => (mem.getObject? p).any covers
  | .wildcard => mem.objects.any covers

/-- Evaluate the ordered index steps in the 64-bit pointer index type. Check
both the accumulated offset and the address before either can wrap. -/
def evalGEP (layout : DataLayout) (props : GetelementptrProperties)
    (args : Array RuntimeValue) (mem : MemoryState) : Option LLVM.Ptr := do
  let some (RuntimeValue.addr ptr) := args[0]? | none
  let .val p := ptr | return .poison
  let flags := props.noWrapFlags.value.toNat
  guard (props.noWrapFlags.value ≥ 0 && flags ≤ 7)
  let inbounds := flags.testBit 0
  let nusw := inbounds || flags.testBit 1
  let nuw := flags.testBit 2
  let raw := props.rawConstantIndices.values
  guard (args.size == 1 + (raw.filter (· == -2147483648)).size)
  let indices := GEPIndex.decode raw (args.extract 1)
  let mut outer := Attribute.llvmArrayType { size := 0, type := props.elem_type.val }
  let mut sum := 0#64
  let mut addr := p.address.toBitVec
  let mut lo := p.address
  let mut hi := p.address
  -- Inspect the original indices: a nonzero field can have byte offset zero.
  let mut nonzero := false
  for index in indices do
    if let .const c := index then nonzero := nonzero || c != 0
    let (next, term, stride) ← match outer with
      | .vectorType v => do
        guard (!v.isScalable)
        let stride ← layout.getTypeAllocSize v.elementType
        pure (v.elementType, index, stride)
      | _ => layout.gepStep outer index
    outer := next
    let idx ← match term with
      | .const c => pure (some (BitVec.ofInt 64 c))
      | .dynamic (.int w (.val v)) => do
        let i := v.signExtend 64
        if w > 64 && ((nusw && v.toInt != i.toInt) || (nuw && v.toNat != i.toNat)) then
          pure none
        else pure (some i)
      | .dynamic (.int _ .poison) => pure none
      | _ => none
    let some idx := idx | return .poison
    nonzero := nonzero || idx != 0
    let delta := idx * BitVec.ofNat 64 stride
    let total := sum + delta
    let address := addr + delta
    if nusw && (idx.toInt * stride != delta.toInt ||
        sum.toInt + delta.toInt != total.toInt ||
        (addr.toNat : Int) + delta.toInt != (address.toNat : Int)) then
      return .poison
    if nuw && (idx.toNat * stride != delta.toNat ||
        sum.toNat + delta.toNat != total.toNat ||
        addr.toNat + delta.toNat != address.toNat) then
      return .poison
    sum := total
    addr := address
    lo := min lo (UInt64.ofBitVec addr)
    hi := max hi (UInt64.ofBitVec addr)
  if inbounds && nonzero && !gepInBounds mem p lo hi then return .poison
  return .val { p with address := UInt64.ofBitVec addr }

private def assumeNat (v : RuntimeValue) : Interp Nat :=
  match v with
  | .int _ (.val n) => .ok n.toNat
  | .int _ .poison => .ub none
  | _ => .fail none

/-- Unknown guarantees must not silently disappear from the interpreted program. -/
def assumeBundle (mem : MemoryState) (tag : String) (args : Array RuntimeValue) : Interp Unit := do
  match tag, args.toList with
  | "ignore", _ | "cold", [] => return ()
  | "noundef", [v] =>
    let poisoned := match v with
      | .vec _ xs => xs.any (· matches .poison)
      | .byte _ x _ => x.poison != 0
      | _ => v.isPoison
    if poisoned then Interp.ub none
  | "range", [.int w x, .int u lo, .int v hi] =>
    if w != u || w != v then Interp.fail none
    let .val x := x | Interp.ub none
    let .val lo := lo | Interp.ub none
    let .val hi := hi | Interp.ub none
    let (a, b, n) := (lo.toNat, hi.toNat, x.toNat)
    if a = b ∧ a ≠ 0 then Interp.fail none
    let inside := if a ≤ b then a ≤ n && n < b else a ≤ n || n < b
    if !inside then Interp.ub none
  | "separate_storage", [.addr lhs, .addr rhs] =>
    let .val p := lhs | Interp.ub none
    let .val q := rhs | Interp.ub none
    -- A wildcard cannot establish which allocation a derived pointer can access.
    let some a := mem.getObject? p | Interp.fail none
    let some b := mem.getObject? q | Interp.fail none
    if a.size = 0 || b.size = 0 then Interp.fail none
    if p.provenance == q.provenance then Interp.ub none
  | "nonnull", [.addr ptr] =>
    let .val p := ptr | Interp.ub none
    if p.address = 0 then Interp.ub none
  | "align", [.addr ptr, a] | "align", [.addr ptr, a, _] =>
    let .val p := ptr | Interp.ub none
    let alignment ← assumeNat a
    let offset ← match args[2]? with
      | some v => assumeNat v
      | none => pure 0
    let addr := (p.address - offset.toUInt64).toNat
    if addr != 0 && (alignment == 0 || alignment &&& (alignment - 1) != 0 ||
        addr % alignment != 0) then Interp.ub none
  | "dereferenceable", [.addr ptr, n] | "dereferenceable_or_null", [.addr ptr, n] =>
    let size ← assumeNat n
    if size = 0 then return ()
    let .val p := ptr | Interp.ub none
    if tag == "dereferenceable_or_null" && p.address == 0 then return ()
    mem.checkAccess p (← memorySize size)
  | _, _ => Interp.fail none

def evalAssume (props : LLVMAssumeProperties) (args : Array RuntimeValue)
    (mem : MemoryState) : Interp Unit := do
  let some (RuntimeValue.int 1 cond) := args[0]? | Interp.fail none
  let .val bit := cond | Interp.ub none
  if bit = 0 then Interp.ub none
  let tags := (props.op_bundle_tags.map (·.value)).getD #[]
  let sizes := props.op_bundle_sizes.values
  if sizes.size != tags.size then Interp.fail none
  let mut start := 1
  for tag in tags, size in sizes do
    let .stringAttr s := tag | Interp.fail none
    let stop := start + size.toNat
    if size < 0 || stop > args.size then Interp.fail none
    let some name := String.fromUTF8? s.value | Interp.fail none
    assumeBundle mem name (args.extract start stop)
    start := stop
  if start != args.size then Interp.fail none

end
end Veir.Llvm
