import Veir.Dialects.LLVM.Interpreter

open Veir Veir.Data

namespace VectorArithmeticTest

private abbrev Lane := LLVM.Int 8

private def run (op : Llvm) (props : Llvm.propertiesOf op) (xs ys : Array Lane) :
    Interp RuntimeValue := do
  let ty : TypeAttr := VectorType.mk #[xs.size] (.integerType (IntegerType.signless 8)) #[]
  let (#[v], _, _) ← Llvm.interpretOp' op props #[ty] #[.vec 8 xs, .vec 8 ys] #[] .empty .riscv64
    | Interp.fail none
  return v

private def check (op : Llvm) (props : Llvm.propertiesOf op) (xs ys expected : Array Lane) : Bool :=
  match run op props xs ys with
  | .ok value => value == .vec 8 expected
  | _ => false

private def x : Array Lane := #[.val 7, .val 249] -- 7 and -7
private def y : Array Lane := #[.val 2, .val 3]

#guard check .add ⟨false, false⟩ x y #[.val 9, .val 252]
#guard check .sub ⟨false, false⟩ x y #[.val 5, .val 246]
#guard check .mul ⟨false, true⟩ x y #[.val 14, .poison]
#guard check .sdiv ⟨false⟩ x y #[.val 3, .val 254]
#guard check .udiv ⟨true⟩ x y #[.poison, .val 83]
#guard check .srem () x y #[.val 1, .val 255]
#guard check .urem () x y #[.val 1, .val 0]
#guard check .and () x y #[.val 2, .val 1]
#guard check .or ⟨false⟩ x y #[.val 7, .val 251]
#guard check .xor () x y #[.val 5, .val 250]
#guard check .shl ⟨false, false⟩ x y #[.val 28, .val 200]
#guard check .lshr ⟨false⟩ x y #[.val 1, .val 31]
#guard check .ashr ⟨false⟩ x y #[.val 1, .val 255]

-- Flags and invalid shift counts only poison the affected lanes.
#guard check .or ⟨true⟩ x #[.val 8, .val 1] #[.val 15, .poison]
#guard check .shl ⟨true, false⟩ x #[.val 5, .val 1] #[.poison, .val 242]
#guard check .lshr ⟨true⟩ y #[.val 1, .val 1] #[.val 1, .poison]
#guard check .ashr ⟨false⟩ x #[.val 8, .val 2] #[.poison, .val 254]
#guard check .sdiv ⟨true⟩ #[.val 6, .val 7] y #[.val 3, .poison]
#guard check .udiv ⟨false⟩ #[.poison, .val 9] y #[.poison, .val 3]

-- One bad divisor or signed division overflow makes the whole operation UB.
#guard (run .udiv ⟨false⟩ x #[.val 1, .val 0]).isUB
#guard (run .urem () x #[.poison, .val 1]).isUB
#guard (run .sdiv ⟨false⟩ #[.val 1, .val 128] #[.val 1, .val 255]).isUB
#guard (run .srem () #[.val 128, .val 1] #[.val 255, .val 1]).isUB

-- Invalid operand shapes are interpreter failures, even if a lane would divide by zero.
#guard (run .udiv ⟨false⟩ x #[.val 0]).isFail
#guard (Llvm.interpretOp' .add ⟨false, false⟩ #[] #[.vec 8 x, .vec 16 #[.val 1, .val 2]]
  #[] .empty .riscv64).isFail

end VectorArithmeticTest
