import Veir.Dialects.LLVM.Interpreter
import Veir.Interpreter.CTreeRunner

open Veir CTree

namespace AllocaChoiceTest

private def allocate (mem : MemoryState) (count : BitVec 64) :
    FunctionTree (MemoryState × Data.Pointer) := do
  let props : AllocaProperties :=
    { alignment := ⟨8, {bitwidth := 64}⟩, elem_type := TypeAttr.of IntegerType {bitwidth := 64},
      inalloca := false }
  let (#[.addr (.val p)], mem, _) ← Llvm.interpretOpCTree .alloca props #[]
    #[.int 64 (.val count)] #[] mem | Veir.fail
  return (mem, p)

private def pair (count : BitVec 64) (second : BitVec 64 := 1) :
    Tree (MemoryState × Data.Pointer × Data.Pointer) :=
  CTree.interp_mrec (E := CallE) (fun _ => Veir.fail) do
    let (mem, p) ← allocate .empty count
    let (mem, q) ← allocate mem second
    return (mem, p, q)

/-- Force the first placement, then let the default handler find a legal gap. -/
private def startAt (base : UInt64) : ∀ c, ChoiceC c
  | .inl c => defaultChoice (.inl c)
  | .inr ⟨mem, size⟩ =>
    if h : mem.objects.size = 1 ∧ mem.CanPlace base size then
      ⟨some ⟨base, h.2⟩, by simp⟩
    else defaultChoice (.inr ⟨mem, size⟩)

private def top : UInt64 := 0xfffffffffffffff0

#guard Id.run do
  let .ok (_, a, b) := (pair 1).run | return false
  let .ok (mem, p, q) := (pair 1).run (startAt top) | return false
  let .ok () := mem.checkAccess q 8 | return false
  return a.address < b.address && p.address == top && q.address == a.address &&
    p.object == some 1 && q.object == some 2 &&
    (mem.checkAccess { p with address := q.address } 1).isUB

#guard (pair (2 ^ 60)).run.isUB

/- The same requests can succeed or exhaust the current layout. A central
   object splits the available space into two gaps smaller than 2^63 - 8. -/
#guard Id.run do
  let large : BitVec 64 := 2 ^ 60 - 1
  let .ok _ := (pair 1 large).run | return false
  return ((pair 1 large).run (startAt (2 ^ 63))).isUB

/- Both requests fit the size limit, but no layout can fit both objects. -/
#guard (pair (2 ^ 60 - 1) (2 ^ 60 - 1)).run.isUB

/- A missing count remains an interpreter error. -/
#guard Id.run do
  let tree : Tree _ := CTree.interp_mrec (E := CallE) (fun _ => Veir.fail)
    (Llvm.interpretOpCTree .alloca (default : AllocaProperties) #[] #[] #[] .empty)
  return tree.run.isFail

/-- The top slot blocks bump allocation, and the low object blocks the arena start. -/
private def gap : MemoryState :=
  { MemoryState.empty with objects := #[⟨0, 0⟩, ⟨top, 8⟩, ⟨0x10000, 8⟩] }

example : gap.CanPlace 0x10010 8 := by decide

example (choice : AllocC ⟨gap, 8⟩) : choice.val ≠ none :=
  fun h => MemoryState.not_outOfMemory_of_canPlace
    (show gap.CanPlace 0x10010 8 by decide) (choice.property h)

example : ¬ gap.CanPlace 0x10000 8 := by decide

/- The fallback must find the interior gap, preserving a stored pointer's
   address, provenance, and access through its original ID. -/
#guard Id.run do
  let p : Data.Pointer := ⟨some 2, 0x10000⟩
  let .ok m := gap.llvmStore p (.addr (.val p)) | return false
  let none := m.bumpBase? 8 | return false
  let .ok (next, q) := m.alloc 8 | return false
  let .ok () := next.checkAccess p 8 | return false
  let .ok b := next.loadByte p 64 | return false
  let .val restored := next.ptrOfByte b (next.loadTags p.address 8) | return false
  let choice : AllocC ⟨m, 8⟩ := defaultChoice (.inr ⟨m, 8⟩)
  let some base := choice.val | return false
  return q.address == 0x10010 && q.object == some 3 && base.val == q.address && restored == p

end AllocaChoiceTest
