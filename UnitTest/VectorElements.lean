import Veir.Dialects.LLVM.Interpreter

open Veir Veir.Data

namespace VectorElementsTest

private def vec (xs : Array (LLVM.Int 8)) := RuntimeValue.vec 8 xs
private def v := vec #[.val 7, .poison, .val 255]
private def u := vec #[.val 1, .val 2, .poison]
private def allPoison := vec #[.poison, .poison, .poison]

private def run (op : Llvm) (props : Llvm.propertiesOf op) (args : Array RuntimeValue)
    (ty : TypeAttr) : Interp RuntimeValue := do
  let (#[r], _, _) ← Llvm.interpretOp' op props #[ty] args #[] .empty .riscv64
    | Interp.fail none
  return r

private def yields (result : Interp RuntimeValue) (expected : RuntimeValue) : Bool :=
  match result with
  | .ok r => r == expected
  | _ => false

private def i8 : TypeAttr := IntegerType.signless 8
private def vector (n : Nat) : TypeAttr := VectorType.mk #[n] i8.val #[]
private def insert (index : RuntimeValue) := run .insertelement () #[v, .int 8 (.val 42), index] (vector 3)
private def extract (index : RuntimeValue) := run .extractelement () #[v, index] i8

-- Do not truncate an index to the machine word size or sign-extend an i1.
#guard yields (insert (.int 1 (.val 1))) (vec #[.val 7, .val 42, .val 255])
#guard yields (insert (.int 128 (.val (2 ^ 64)))) allPoison
#guard yields (insert (.int 8 (.val 3))) allPoison
#guard yields (insert (.int 8 .poison)) allPoison
#guard yields (extract (.int 8 (.val 2))) (.int 8 (.val 255))
#guard yields (extract (.int 8 (.val 1))) (.int 8 .poison)
#guard yields (extract (.int 8 (.val 3))) (.int 8 .poison)
#guard yields (extract (.int 128 (.val (2 ^ 64)))) (.int 8 .poison)
#guard yields (extract (.int 8 .poison)) (.int 8 .poison)
#guard yields (run .insertelement () #[v, .int 8 .poison, .int 32 (.val 0)] (vector 3))
  (vec #[.poison, .poison, .val 255])

private def shuffle (mask : Array Int) :=
  run .shufflevector ⟨⟨IntegerType.signless 32, mask⟩⟩ #[v, u] (vector mask.size)

-- Resizing, repeated indices, poison mask entries and poison input lanes.
#guard yields (shuffle #[4, 2, 0, 4, -1, 5]) (vec #[.val 2, .val 255, .val 7, .val 2, .poison, .poison])
#guard yields (shuffle #[3]) (vec #[.val 1])
#guard (shuffle #[6]).isFail
#guard (shuffle #[-2]).isFail

private def maskTy : TypeAttr := VectorType.mk #[3] (.integerType (IntegerType.signless 1)) #[]
private def cmp (pred : LLVM.IntPred) :=
  run .icmp ⟨pred⟩ #[v, vec #[.val 7, .val 1, .val 0]] maskTy

#guard yields (cmp .slt) (.vec 1 #[.val 0, .poison, .val 1])
#guard yields (cmp .ult) (.vec 1 #[.val 0, .poison, .val 0])
#guard yields (cmp .eq) (.vec 1 #[.val 1, .poison, .val 0])

private def choose (c : RuntimeValue) := run .select () #[c, v, u] (vector 3)
#guard yields (choose (.int 1 (.val 1))) v
#guard yields (choose (.int 1 (.val 0))) u
#guard yields (choose (.int 1 .poison)) allPoison
#guard yields (choose (.vec 1 #[.poison, .val 0, .val 1])) (vec #[.poison, .val 2, .val 255])
#guard (choose (.vec 1 #[.val 1])).isFail
#guard (choose (.int 8 (.val 1))).isFail
#guard (run .icmp ⟨.eq⟩ #[v, vec #[.val 0]] maskTy).isFail

end VectorElementsTest
