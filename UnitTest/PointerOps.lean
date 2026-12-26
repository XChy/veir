import Veir.Dialects.LLVM.Interpreter

open Veir Veir.Data

namespace PointerOpsTest

private def mem : MemoryState :=
  { MemoryState.empty with objects := #[⟨0, 0⟩, ⟨100, 4⟩, ⟨104, 4⟩] }

private def p (addr : UInt64) : Pointer := ⟨.object 1, addr⟩
private def i8 : TypeAttr := IntegerType.signless 8
private def dyn : Int := -2147483648

private def gep (flags : Int) (ptr : Pointer) (raw : Array Int)
    (args : Array RuntimeValue := #[]) (ty : TypeAttr := i8) : Option LLVM.Ptr := do
  let props : GetelementptrProperties :=
    ⟨⟨IntegerType.signless 32, raw⟩, ty, ⟨flags, IntegerType.signless 32⟩⟩
  let .ok (#[.addr r], _, _) := Llvm.interpretOp' .getelementptr props #[]
    (#[.addr (.val ptr)] ++ args) #[] mem .riscv64 | none
  return r

-- One-past is in bounds. A zero index does not require an allocated base.
#guard gep 3 (p 100) #[4] == some (.val (p 104))
#guard gep 3 (p 100) #[5] == some .poison
#guard gep 0 (p 100) #[5] == some (.val (p 105))
#guard gep 3 (p 105) #[-1] == some .poison
#guard gep 3 (p 105) #[0] == some (.val (p 105))
#guard gep 3 .null #[0] == some (.val .null)
#guard gep 3 .null #[1] == some .poison
#guard gep 3 (p 104) #[dyn] #[.int 8 (.val 255)] == some (.val (p 103))
#guard gep 3 (p 100) #[dyn] #[.int 32 .poison] == some .poison

-- The final address is inside the allocation but the first step exits it.
private def arr : TypeAttr := LLVM.ArrayType.mk 4 i8.val
#guard gep 3 (p 100) #[2, -6] #[] arr == some .poison
#guard gep 2 (p 100) #[2, -6] #[] arr == some (.val (p 102))
#guard gep 3 (p 100).wildcard #[1, 1] #[] arr == some .poison

-- Signed negative offsets, unsigned wrap, and index truncation.
#guard gep 2 (p 100) #[-1] == some (.val (p 99))
#guard gep 4 (p 100) #[-1] == some .poison
#guard gep 2 (p 0) #[-1] == some .poison
#guard gep 4 (p 0xffffffffffffffff) #[1] == some .poison
#guard gep 2 (p 100) #[dyn] #[.int 128 (.val (2 ^ 64))] == some .poison
#guard gep 4 (p 100) #[dyn] #[.int 128 (.val (2 ^ 64))] == some .poison
#guard gep 0 (p 100) #[dyn] #[.int 128 (.val (2 ^ 64))] == some (.val (p 100))
#guard gep 4 (p 0) #[dyn] #[.int 128 (.val (2 ^ 64 - 1))] == some (.val (p 0xffffffffffffffff))
#guard gep 2 (p 0) #[dyn] #[.int 128 (.val (2 ^ 64 - 1))] == some .poison

-- Separate multiplication and offset-sum overflow from base-address overflow.
#guard gep 2 (p 0) #[dyn] #[.int 64 (.val (2 ^ 62))] (IntegerType.signless 16) == some .poison
#guard gep 4 (p 0) #[dyn] #[.int 64 (.val (2 ^ 63))] (IntegerType.signless 16) == some .poison
#guard gep 2 (p 0) #[dyn, 4] #[.int 64 (.val (2 ^ 61 - 1))] arr == some .poison
#guard gep 6 (p 100) #[1] == some (.val (p 101))

private def cond (b : LLVM.Int 1) :=
  Llvm.evalAssume ⟨⟨IntegerType.signless 32, #[]⟩, none⟩ #[.int 1 b] mem

#guard (cond (.val 1)) matches .ok ()
#guard (cond (.val 0)).isUB
#guard (cond .poison).isUB

private def ptr := RuntimeValue.addr (.val (p 100))
private def n (x : BitVec 64) := RuntimeValue.int 64 (.val x)

#guard (Llvm.assumeBundle mem "align" #[ptr, n 8]).isUB
#guard (Llvm.assumeBundle mem "align" #[ptr, n 8, n 4]) matches .ok ()
#guard (Llvm.assumeBundle mem "align" #[ptr, n 3]).isUB
#guard (Llvm.assumeBundle mem "nonnull" #[.addr LLVM.Ptr.null]).isUB
#guard (Llvm.assumeBundle mem "dereferenceable" #[ptr, n 5]).isUB
#guard (Llvm.assumeBundle mem "dereferenceable_or_null" #[.addr LLVM.Ptr.null, n 8]) matches .ok ()
#guard (Llvm.assumeBundle mem "noundef" #[.vec 8 #[.val 2, .poison]]).isUB
#guard (Llvm.assumeBundle mem "unknown" #[]).isFail

-- Wrapped half-open ranges and allocation identity in assume bundles.
#guard (Llvm.assumeBundle mem "range" #[n 0, n 40, n 2]) matches .ok ()
#guard (Llvm.assumeBundle mem "range" #[n 2, n 40, n 2]).isUB
#guard (Llvm.assumeBundle mem "range" #[n 0, n 0, n 0]).isUB
#guard (Llvm.assumeBundle mem "separate_storage" #[ptr, .addr (.val (p 103))]).isUB
#guard (Llvm.assumeBundle mem "separate_storage" #[ptr, .addr (.val ⟨.object 2, 104⟩)]) matches .ok ()
#guard (Llvm.assumeBundle mem "separate_storage" #[ptr, .addr (.val (p 103).wildcard)]).isFail

-- Struct padding, vector stride and an all-zero offset with a nonzero index.
private def padded : TypeAttr := LLVM.StructType.mk none false #[i8.val, IntegerType.signless 32]
private def emptyField : TypeAttr := LLVM.StructType.mk none false #[LLVM.ArrayType.mk 0 i8.val, i8.val]
private def words : TypeAttr := VectorType.mk #[2] (.integerType (IntegerType.signless 16)) #[]
#guard gep 3 (p 100) #[0, 1] #[] padded == some (.val (p 104))
#guard gep 3 (p 100) #[0, 1] #[] words == some (.val (p 102))
#guard gep 3 (p 109) #[0, 1] #[] emptyField == some .poison

-- Check the path against mathematical addresses, without machine-word arithmetic.
-- Seven bases (including both outside neighbours), five array steps and 17 byte steps.
private def inObject (a : Int) : Bool := 100 ≤ a && a ≤ 104

#guard (List.range 7).all fun base =>
  (List.range 5).all fun arrayStep =>
    (List.range 17).all fun byteStep =>
      let start := (base : Int) + 99
      let i := (arrayStep : Int) - 2
      let j := (byteStep : Int) - 8
      let mid := start + 4 * i
      let last := mid + j
      let valid := (i == 0 && j == 0) || (inObject start && inObject mid && inObject last)
      let expected := LLVM.Ptr.val (p last.toNat.toUInt64)
      let addr := p start.toNat.toUInt64
      gep 3 addr #[i, j] #[] arr == some (if valid then expected else .poison) &&
        gep 2 addr #[i, j] #[] arr == some expected

-- Non-power-of-two and zero alignments require the all-zero pointer.
#guard (Llvm.assumeBundle mem "align" #[.addr LLVM.Ptr.null, n 0]) matches .ok ()
#guard (Llvm.assumeBundle mem "align" #[.addr LLVM.Ptr.null, n 3]) matches .ok ()
#guard (Llvm.assumeBundle mem "align" #[ptr, n 0]).isUB
#guard (Llvm.assumeBundle mem "align" #[ptr, n 8, n 3]).isUB
#guard (Llvm.assumeBundle mem "dereferenceable" #[ptr, n 4]) matches .ok ()
#guard (Llvm.assumeBundle mem "dereferenceable" #[.addr LLVM.Ptr.null, n 0]) matches .ok ()
#guard (Llvm.assumeBundle mem "dereferenceable" #[.addr LLVM.Ptr.null, n 1]).isUB


-- A plain GEP can reach address zero without acquiring null provenance.
-- A nonzero index into a zero-sized type still checks its base.
#guard gep 0 (.lost 100) #[-100] == some (.val (.lost 0))
#guard gep 3 (.lost 0) #[0] == some (.val (.lost 0))
#guard gep 3 (.lost 0) #[1] #[] (LLVM.ArrayType.mk 0 i8.val) == some .poison
#guard gep 3 (p 0) #[1] #[] (LLVM.ArrayType.mk 0 i8.val) == some .poison
#guard gep 3 .null #[1] #[] (LLVM.ArrayType.mk 0 i8.val) == some (.val .null)
#guard gep 3 (.lost 100) #[1] == some .poison
#guard (mem.checkAccess (.lost 100) 0) matches .ok ()
#guard (mem.checkAccess (.lost 100) 1).isUB

end PointerOpsTest
