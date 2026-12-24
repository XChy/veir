import Veir.Dialects.LLVM.Interpreter

open Veir Veir.Data
namespace VectorIntrinsicsTest

private def vector (n w : Nat) : TypeAttr :=
  VectorType.mk #[n] (.integerType (IntegerType.signless w)) #[]

private def check (op : Llvm) (props : Llvm.propertiesOf op) (args : Array RuntimeValue)
    (ty : TypeAttr) (expected : RuntimeValue) : Bool := Id.run do
  let .ok (#[r], _, _) := Llvm.interpretOp' op props #[ty] args #[] .empty .riscv64 | return false
  return r == expected

private def cast (x : RuntimeValue) (ty : TypeAttr) := check .bitcast () #[x] ty
private def bytes := RuntimeValue.vec 8 #[.val 0x12, .val 0x34, .val 0x56, .val 0x78]
private def word := RuntimeValue.int 32 (.val 0x78563412)
#guard cast bytes (IntegerType.signless 32) word
#guard cast word (vector 4 8) bytes
#guard cast bytes (vector 2 16) (.vec 16 #[.val 0x3412, .val 0x7856])
#guard cast (.vec 1 #[.val 1, .val 0, .val 1]) (IntegerType.signless 3) (.int 3 (.val 5))
#guard cast (.vec 8 #[.val 0x12, .poison]) (vector 4 4) (.vec 4 #[.val 2, .val 1, .poison, .poison])
#guard cast (.vec 8 #[.val 0x12, .poison]) (IntegerType.signless 16) (.int 16 .poison)
-- A poison lane spanning a destination boundary affects both overlapping lanes.
#guard cast (.vec 6 #[.val 1, .poison, .val 3, .val 4]) (vector 3 8) (.vec 8 #[.poison, .poison, .val 16])
#guard (Llvm.bitcastValue .empty bytes (vector 3 8).val).isFail

private def xs := RuntimeValue.vec 8 #[.val 255, .val 2, .val 3]
private def partialVec := RuntimeValue.vec 8 #[.val 128, .poison, .val 0]
private def reduce (op : Llvm) (props : Llvm.propertiesOf op) (n : BitVec 8) :=
  check op props #[xs] (IntegerType.signless 8) (.int 8 (.val n)) &&
  check op props #[partialVec] (IntegerType.signless 8) (.int 8 .poison)

#guard reduce .intr__vector__reduce__add () 4
#guard reduce .intr__vector__reduce__mul () 250
#guard reduce .intr__vector__reduce__and () 2
#guard reduce .intr__vector__reduce__or () 255
#guard reduce .intr__vector__reduce__xor () 254
#guard reduce .intr__vector__reduce__smin () 255
#guard reduce .intr__vector__reduce__smax () 3
#guard reduce .intr__vector__reduce__umin () 2
#guard reduce .intr__vector__reduce__umax () 255
#guard check .intr__vector__reduce__mul () #[.vec 8 #[.val 7]] (IntegerType.signless 8) (.int 8 (.val 7))

private def unary (op : Llvm) (props : Llvm.propertiesOf op) (ys : Array (LLVM.Int 8)) :=
  check op props #[partialVec] (vector 3 8) (.vec 8 ys)
#guard unary .intr__abs ⟨true⟩ #[.poison, .poison, .val 0]
#guard unary .intr__ctlz ⟨true⟩ #[.val 0, .poison, .poison]
#guard unary .intr__cttz ⟨false⟩ #[.val 7, .poison, .val 8]
#guard unary .intr__ctpop () #[.val 1, .poison, .val 0]
#guard unary .intr__bitreverse () #[.val 1, .poison, .val 0]
#guard check .intr__bswap () #[.vec 16 #[.val 0x0102, .poison]] (vector 2 16)
  (.vec 16 #[.val 0x0201, .poison])

private def binary (op : Llvm) (props : Llvm.propertiesOf op) (a b : BitVec 8) :=
  check op props #[partialVec, xs] (vector 3 8) (.vec 8 #[.val a, .poison, .val b])
#guard binary .intr__smin () 128 0
#guard binary .intr__smax () 255 3
#guard binary .intr__umin () 128 0
#guard binary .intr__umax () 255 3
#guard binary .intr__sadd__sat () 128 3
#guard binary .intr__uadd__sat () 255 3
#guard binary .intr__ssub__sat () 129 253
#guard binary .intr__usub__sat () 0 0
#guard binary .intr__smulh () 0 0
#guard binary .intr__umulh () 127 0
#guard check .intr__scmp () #[partialVec, xs] (vector 3 2) (.vec 2 #[.val 3, .poison, .val 3])
#guard check .intr__ucmp () #[xs, partialVec] (vector 3 2) (.vec 2 #[.val 1, .poison, .val 1])

private def shifts := RuntimeValue.vec 8 #[.val 1, .val 0, .val 8]
#guard check .intr__sshl__sat () #[partialVec, shifts] (vector 3 8) (.vec 8 #[.val 128, .poison, .poison])
#guard check .intr__ushl__sat () #[partialVec, shifts] (vector 3 8) (.vec 8 #[.val 255, .poison, .poison])
#guard check .intr__fshl () #[partialVec, xs, shifts] (vector 3 8) (.vec 8 #[.val 1, .poison, .val 0])
#guard check .intr__fshr () #[partialVec, xs, shifts] (vector 3 8) (.vec 8 #[.val 127, .poison, .val 3])

-- All byte patterns, with an independent little-endian lane oracle.
#guard (List.range 256).all fun n =>
  let byte := RuntimeValue.int 8 (.val (BitVec.ofNat 8 n))
  let bits := RuntimeValue.vec 1 ((Array.range 8).map fun i =>
    .val (if n.testBit i then 1 else 0))
  let nibbles := RuntimeValue.vec 4 #[.val (BitVec.ofNat 4 (n % 16)), .val (BitVec.ofNat 4 (n / 16))]
  cast byte (vector 8 1) bits && cast bits (vector 2 4) nibbles &&
    cast nibbles (IntegerType.signless 8) byte

-- All poison patterns when packing four bytes into two independent words.
#guard (List.range 16).all fun mask =>
  let lanes := (Array.range 4).map fun i =>
    if mask.testBit i then LLVM.Int.poison else .val (BitVec.ofNat 8 (i + 1))
  let lo : LLVM.Int 16 := if mask.testBit 0 || mask.testBit 1 then .poison else .val 0x0201
  let hi : LLVM.Int 16 := if mask.testBit 2 || mask.testBit 3 then .poison else .val 0x0403
  cast (.vec 8 lanes) (vector 2 16) (.vec 16 #[lo, hi])

-- A zero lane does not mask poison in a reduction, even for and or mul.
private def zeroPoison := RuntimeValue.vec 8 #[.val 0, .poison]
#guard check .intr__vector__reduce__and () #[zeroPoison] (IntegerType.signless 8) (.int 8 .poison)
#guard check .intr__vector__reduce__mul () #[zeroPoison] (IntegerType.signless 8) (.int 8 .poison)

end VectorIntrinsicsTest
