module

public import Veir.Data.LLVM.Byte.Basic
public import Veir.Data.LLVM.Float
public import Veir.Data.LLVM.Ptr
public import Veir.Data.RISCV.Reg.Basic
public import Veir.IR.Attribute
public import Veir.IR.Basic

public section

namespace Veir

/-- A byte of a pointer representation, numbered from the least significant byte. -/
structure PointerFragment where
  pointer : Data.Pointer
  index : Nat
deriving DecidableEq, BEq

/-- One optional tag per byte. An empty array represents untagged bits. -/
abbrev ByteProvenance := Array (Option PointerFragment)

def ByteProvenance.ofPtr : Data.LLVM.Ptr → ByteProvenance
  | .poison => #[]
  | .val p => Array.ofFn fun i : Fin 8 => some ⟨p, i.val⟩

/-- Canonicalize untagged bytes so ordinary loads agree with integer bitcasts. -/
def ByteProvenance.normalize (tags : ByteProvenance) : ByteProvenance :=
  if tags.any Option.isSome then tags else #[]

/-- Only shifts by whole bytes can transport intact pointer fragments. -/
def ByteProvenance.shift (tags : ByteProvenance) (width amount : Nat) (left : Bool) :
    ByteProvenance :=
  if tags.isEmpty || amount % 8 != 0 || amount >= width then #[] else
  let n := amount / 8
  normalize <| Array.ofFn fun i : Fin (width / 8) =>
    if left && i.val < n then none
    else tags[if left then i.val - n else i.val + n]?.join

/--
  The type-erased representation of a value used by interpretation and
  compile-time evaluation.
-/
inductive RuntimeValue where
| int (bitwidth : Nat) (value : Data.LLVM.Int bitwidth)
| byte (bitwidth : Nat) (value : Data.LLVM.Byte bitwidth) (tags : ByteProvenance := #[])
| float (type : FloatType) (value : Data.LLVM.Float type.format)
| addr (value : Data.LLVM.Ptr)
| reg (value : Data.RISCV.Reg)
/-- A canonical natural-number representative in the field identified by `fieldType`. -/
| felt (fieldType : FeltType) (value : Nat)
| ioAddr (id : Nat)
deriving Inhabited, BEq, DecidableEq

instance : ToString RuntimeValue where
  toString
    | .int _ val => ToString.toString val
    | .byte _ val _ => ToString.toString val
    | .float _ val => ToString.toString val
    | .addr val => ToString.toString val
    | .reg val => ToString.toString val
    | .felt fieldType val => s!"{val} : {fieldType}"
    | .ioAddr id => s!"ioAddr({id})"

/--
  Whether a runtime value is wholly poison. A `byte` is wholly poison when
  every one of its bits is, matching the value that `getPoisonForType`
  constructs.
-/
def RuntimeValue.isPoison : RuntimeValue → Bool
  | .int _ .poison => true
  | .byte width value _ => value.poison == BitVec.allOnes width
  | .float _ .poison => true
  | .addr .poison => true
  | _ => false

/--
  The wholly-poisoned `RuntimeValue` of type `ty`, for the types that have one.
  Used to materialize a result for an operation whose evaluation triggers UB.
-/
def RuntimeValue.getPoisonForType (ty : TypeAttr) : Option RuntimeValue :=
  match ty.val with
  | .integerType intTy => some (.int intTy.bitwidth .poison)
  | .byteType byteTy => some (.byte byteTy.bitwidth Data.LLVM.Byte.allPoison)
  | .floatType floatTy => some (.float floatTy .poison)
  | .llvmPointerType _ => some (.addr .poison)
  | _ => none

/--
  How the control flow should proceed after interpreting a terminator.
  - `return` indicates that the current block should return with the given values.
  - `branch` indicates that the interpreter should jump to another block
-/
inductive ControlFlowAction where
  | return (vals : Array RuntimeValue)
  | branch (vals : Array RuntimeValue) (dest : BlockPtr)

end Veir
