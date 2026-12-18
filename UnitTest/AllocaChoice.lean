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

private def pair (count : BitVec 64) : Tree (MemoryState × Data.Pointer × Data.Pointer) :=
  CTree.interp_mrec (E := CallE) (fun _ => Veir.fail) do
    let (mem, p) ← allocate .empty count
    let (mem, q) ← allocate mem 1
    return (mem, p, q)

/-- Try the higher slot first, then the lower slot. -/
private def descending : ∀ c, ChoiceC c
  | .inl c => defaultChoice (.inl c)
  | .inr ⟨mem, size⟩ =>
    let base : UInt64 := if mem.objects.size = 1 then 0x10010 else 0x10000
    if h : base.toNat % MemoryState.objectAlignment.toNat = 0 ∧
        MemoryState.arenaSize.toNat ≤ base.toNat ∧ base.toNat + size.toNat + 1 ≤ 2 ^ 64 ∧
        ∀ obj ∈ mem.objects, obj.base.toNat + obj.size < base.toNat ∨
          base.toNat + size.toNat < obj.base.toNat then
      ⟨some ⟨base, h.1, h.2.1, h.2.2.1, h.2.2.2⟩, by simp⟩
    else defaultChoice (.inr ⟨mem, size⟩)

#guard Id.run do
  let .ok (_, a, b) := (pair 1).run | return false
  let .ok (mem, p, q) := (pair 1).run descending | return false
  let .ok () := mem.checkAccess q 8 | return false
  return a.address < b.address && q.address < p.address &&
    p.object == some 1 && q.object == some 2 &&
    (mem.checkAccess { p with address := q.address } 1).isUB

#guard (pair (2 ^ 60)).run.isUB

end AllocaChoiceTest
