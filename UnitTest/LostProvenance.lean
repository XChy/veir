import Veir.Interpreter.Refinement.Lemmas

open Veir Veir.Data

namespace LostProvenanceTest

private def p : Pointer := ⟨.object 1, 4294967296⟩
private def slot : Pointer := ⟨.object 2, 65536⟩
private def mem : MemoryState :=
  { MemoryState.empty with objects := #[⟨0, 0⟩, ⟨p.address, 4⟩, ⟨slot.address, 16⟩] }

example : Pointer.lost p.address ⊒ p := ⟨rfl, .inl rfl⟩
example : ¬ (p ⊒ Pointer.lost p.address) := by simp [p, Pointer.lost]
example : ¬ (Pointer.lost 0 ⊒ p) := by simp [p, Pointer.lost]

#guard (LLVM.Ptr.val (.lost p.address)).glb? (.val p) == some (.val p)
#guard (LLVM.Ptr.val p).glb? (.val (.lost p.address)) == some (.val p)
#guard ByteProvenance.ofPtr (.val (.lost 0)) == #[]
#guard ByteProvenance.ofPtr LLVM.Ptr.null != #[]

private def loadPtr (m : MemoryState) (atPtr : Pointer) : Interp LLVM.Ptr := do
  let .addr q ← m.llvmLoad atPtr (.of LLVM.PointerType .mk) | Interp.fail none
  return q

-- DSE: the low four bytes are already zero. Overwriting them erases
-- fragments but does not change the address. A second store must not
-- manufacture fragments for the pointer reconstructed without provenance.
#guard Id.run do
  let .ok t := mem.llvmStore slot (.addr (.val p)) | return false
  let .ok s := t.llvmStore slot (.int 32 (.val 0)) | return false
  let .ok (.val a) := loadPtr s slot | return false
  let .ok (.val b) := loadPtr t slot | return false
  let dest := slot.addBytes 8
  let .ok s := s.llvmStore dest (.addr (.val a)) | return false
  let .ok t := t.llvmStore dest (.addr (.val b)) | return false
  let .ok q := loadPtr s dest | return false
  let src := s.loadTags slot.address 8
  let tgt := t.loadTags slot.address 8
  return a == .lost p.address && b == p && q == .val a &&
    s.loadTags dest.address 8 == #[] && t.loadTags dest.address 8 == tgt &&
    decide (src.isRefinedBy tgt) && !decide (tgt.isRefinedBy src)

-- The memory rule is directional even when all eight data bits match.
example : (⟨0, 0, none⟩ : MemoryByte) ⊒ ⟨0, 0, some ⟨p, 0⟩⟩ :=
  ⟨by decide, .inr (.inl rfl)⟩
example : ¬ ((⟨0, 0, some ⟨p, 0⟩⟩ : MemoryByte) ⊒ ⟨0, 0, none⟩) := by
  simp [MemoryByte.isRefinedBy]
example : ¬ ((⟨0, 0, none⟩ : MemoryByte) ⊒ ⟨1, 0, some ⟨p, 0⟩⟩) := by
  simp [MemoryByte.isRefinedBy]

-- Complementary partial representations can agree on a common completion.
private def lo : ByteProvenance := #[some ⟨p, 0⟩, none]
private def hi : ByteProvenance := #[none, some ⟨p, 1⟩]
#guard lo.glb? hi == some #[some ⟨p, 0⟩, some ⟨p, 1⟩]
#guard lo.glb? #[some ⟨p, 1⟩, none] == none

-- Replacing an existing fragment with a wildcard fragment is disallowed.
#guard !decide ((ByteProvenance.ofPtr (.val p)).isRefinedBy
  (ByteProvenance.ofPtr (.val p.wildcard)))

-- Matching address bits do not repair fragments from two origins.
#guard Id.run do
  let dest := slot.addBytes 8
  let .ok m := mem.llvmStore slot (.addr (.val p)) | return false
  let .ok m := m.llvmStore dest (.addr LLVM.Ptr.null) | return false
  let .ok s := m.memcpy slot dest 1 | return false
  let .ok t := m.memmove slot dest 1 | return false
  let .ok a := loadPtr s slot | return false
  let .ok b := loadPtr t slot | return false
  return a == .val (.lost p.address) && a == b

end LostProvenanceTest
