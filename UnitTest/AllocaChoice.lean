import Veir.Dialects.LLVM.Interpreter
import Veir.Interpreter.CTreeRunner

open Veir CTree

namespace AllocaChoiceTest

private def props (alignment : Int) : AllocaProperties :=
  { alignment := ⟨alignment, {bitwidth := 64}⟩, elem_type := TypeAttr.of IntegerType {bitwidth := 64},
    inalloca := false }

private def allocate (mem : MemoryState) (count : BitVec 64) (alignment : Int := 8) :
    FunctionTree (MemoryState × Data.Pointer) := do
  let (#[.addr (.val p)], mem, _) ← Llvm.interpretOpCTree .alloca (props alignment) #[]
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
  | .inr ⟨mem, size, alignment⟩ =>
    if h : mem.objects.size = 1 ∧ mem.CanPlace base size alignment then
      ⟨some ⟨base, h.2⟩, by simp⟩
    else defaultChoice (.inr ⟨mem, size, alignment⟩)

private def top : UInt64 := 0xfffffffffffffff0

#guard Id.run do
  let .ok (_, a, b) := (pair 1).run | return false
  let .ok (mem, p, q) := (pair 1).run (startAt top) | return false
  let .ok () := mem.checkAccess q 8 | return false
  return a.address < b.address && p.address == top && q.address == a.address &&
    p.provenance == .object 1 && q.provenance == .object 2 &&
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

example (choice : AllocC ⟨gap, 8, 16⟩) : choice.val ≠ none :=
  fun h => MemoryState.not_outOfMemory_of_canPlace
    (show gap.CanPlace 0x10010 8 by decide) (choice.property h)

example : ¬ gap.CanPlace 0x10000 8 := by decide

/- The fallback must find the interior gap, preserving a stored pointer's
   address, provenance, and access through its original ID. -/
#guard Id.run do
  let p : Data.Pointer := ⟨.object 2, 0x10000⟩
  let .ok m := gap.llvmStore p (.addr (.val p)) | return false
  let none := m.bumpBase? 8 | return false
  let .ok (next, q) := m.alloc 8 | return false
  let .ok () := next.checkAccess p 8 | return false
  let .ok b := next.loadByte p 64 | return false
  let .val restored := next.ptrOfByte b (next.loadTags p.address 8) | return false
  let choice : AllocC ⟨m, 8, 16⟩ := defaultChoice (.inr ⟨m, 8, 16⟩)
  let some base := choice.val | return false
  return q.address == 0x10010 && q.provenance == .object 3 && base.val == q.address && restored == p

-- The first available byte is odd. Explicit alignment can be weaker or
-- stronger than i64's preferred alignment. The stride must remain eight.
private def prefixMem : MemoryState :=
  { MemoryState.empty with objects := #[⟨0, 0⟩, ⟨0x10000, 2⟩] }

private def agrees (alignment : Int) (expected : UInt64) : Bool := Id.run do
  let tree : Tree _ := CTree.interp_mrec (E := CallE) (fun _ => Veir.fail)
    (allocate prefixMem 2 alignment)
  let .ok (_, p) := tree.run | return false
  let .ok (#[.addr (.val q)], m, _) := Llvm.interpretOp' .alloca (props alignment) #[]
    #[.int 64 (.val 2)] #[] prefixMem .riscv64 | return false
  let some obj := m.objects[2]? | return false
  return p == q && q.address == expected && obj.size == 16

#guard agrees 1 0x10003
#guard agrees 4 0x10004
#guard agrees 0 0x10008
#guard agrees 64 0x10040
#guard agrees (2 ^ 32) (2 ^ 32)

-- Distinguish preferred alignment from ABI alignment and from allocation stride.
private def custom : DataLayout := ⟨fun _ => some ⟨3, 4, 32⟩⟩
#guard Id.run do
  let .ok (8, 32) := Llvm.allocaRequest custom (props 0) 2 | return false
  let .ok (8, 1) := Llvm.allocaRequest custom (props 1) 2 | return false
  return true

#guard (Llvm.allocaRequest .riscv64 (props 3) 1).isFail
#guard (Llvm.allocaRequest .riscv64 (props (-8)) 1).isFail
#guard (Llvm.allocaRequest .riscv64 (props (2 ^ 33)) 1).isFail

-- A CTree handler can choose an odd address only for a byte-aligned request.
private def forced (alignment : Int) : Interp (MemoryState × Data.Pointer) :=
  let t : Tree _ := CTree.interp_mrec (E := CallE) (fun _ => Veir.fail)
    (allocate .empty 1 alignment)
  t.run (startAt 0x10003)

#guard Id.run do
  let .ok (_, p) := forced 1 | return false
  let .ok (_, q) := forced 0 | return false
  return p.address == 0x10003 && q.address == 0x10000

-- A single usable gap fits eight bytes at alignment 16 but not at 32.
private def tight : MemoryState :=
  { MemoryState.empty with objects := #[⟨0, 0⟩, ⟨0x10000, 8⟩,
    ⟨0x10020, 2 ^ 63 - 0x10021⟩, ⟨0x8000000000000000, 2 ^ 63 - 1⟩] }

example : tight.CanPlace 0x10010 8 16 := by decide
example : ¬ tight.CanPlace 0x10010 8 32 := by decide

#guard Id.run do
  let .ok (_, p) := tight.alloc 8 16 | return false
  let tree : Tree _ := CTree.interp_mrec (E := CallE) (fun _ => Veir.fail)
    (allocate tight 1 32)
  return p.address == 0x10010 && (tight.alloc 8 32).isUB && tree.run.isUB

#guard Id.run do
  let .ok (_, p) := gap.alloc 8 64 | return false
  return p.address == 0x10040

end AllocaChoiceTest
