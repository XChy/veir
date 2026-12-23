module

public import Veir.Interpreter.RuntimeValue
public import Veir.Interpreter.Memory
public import Veir.Interpreter.VariableState
public import Veir.Interpreter.CTree
public import Veir.DataLayout.RISCV64
public import Veir.Dialects.LLVM.OpInfo

public section

open CTree
open Veir.Data
/-!
  # CTree-based LLVM Interpreter

  This file contains relevant effects and
  a simple CTree interpreter for a subset of LLVM operations.
-/

namespace Veir

/--
Interprets an LLVM operation using CTrees.
Fallback to the `Interp` based interpreter for operations that do not rely on non-determinism.
-/
@[single_eq]
def Llvm.interpretOpCTree {EIn : Type} {E : EIn → Type}
    [CallE -< E] [ErrorE -< E] [UBE -< E] (opType : Veir.Llvm) (properties : propertiesOf opType)
    (resultTypes : Array TypeAttr) (operands : Array RuntimeValue) (blockOperands : Array BlockPtr)
    (mem : MemoryState) (layout : DataLayout := .riscv64)
    : CTree E ChoiceC (((Array RuntimeValue) × MemoryState × Option ControlFlowAction)) :=
  match opType with
  | .freeze => do
    let [val] := operands.toList | fail
    match val with
    | .int w val =>
        if let .val _ := val then
          return (#[.int w val], mem, none)
        else
          let (bv : FreezeC (.mk w)) ← CTree.choose (FreezeCIn.mk w)
          return (#[.int w (LLVM.Int.val bv)], mem, none)
    | .vec w xs =>
        let ys ← xs.mapM fun x => do
          if let .val _ := x then return x
          let bv : FreezeC (.mk w) ← CTree.choose (FreezeCIn.mk w)
          return LLVM.Int.val bv
        return (#[.vec w ys], mem, none)
    | .byte w val tags =>
        let bv : FreezeC (.mk w) ← CTree.choose (FreezeCIn.mk w)
        return (#[.byte w (.fromBitVec (val.fillPoison bv)) tags], mem, none)
    | .addr .poison =>
        let address : FreezeC (.mk 64) ← CTree.choose (FreezeCIn.mk 64)
        -- A frozen poison pointer has an arbitrary address but cannot be dereferenced.
        let ptr := { Pointer.null with address := UInt64.ofBitVec address }
        return (#[.addr (.val ptr)], mem, none)
    | .addr (.val p) => return (#[.addr (.val p)], mem, none)
    | _ => fail
  | .call => interpretCall Llvm.callInterface properties operands mem
  | .alloca => do
    let [.int _ (.val count)] := operands.toList | fail
    /- `alloca T, N` reserves `N` strides of `T`, as in LLVM. -/
    let some size := layout.getTypeAllocSize properties.elem_type.val | fail
    let size ← monadLift (memorySize (size * count.toNat))
    /- Any legal placement may be chosen; `none` means out of memory, as in `MemoryState.alloc`. -/
    let choice : AllocC ⟨mem, size⟩ ← CTree.choose (AllocCIn.mk mem size)
    let some ⟨base, _⟩ := choice.1 | ub
    let (mem, addr) := mem.place base size
    return (#[.addr (.val addr)], mem, none)
  | other =>
    monadLift (Llvm.interpretOp' other properties resultTypes operands blockOperands mem layout)

end Veir
