module
public import Veir.Interpreter.Refinement.Basic
import Veir.Data.LLVM.Ptr.Lemmas
import all Veir.Interpreter.Memory
import all Veir.Interpreter.RuntimeValue.Basic
import all Veir.Data.Pointer.Basic
import all Veir.Data.LLVM.Byte.Basic

public section
namespace Veir
open Veir.Data

/-- A successful access stays successful when the pointer gains permissions. -/
theorem MemoryState.checkAccess_of_refines {m : MemoryState} {p q : Pointer} {n : UInt64}
    (h : p ⊒ q) (ok : m.checkAccess p n = .ok ()) : m.checkAccess q n = .ok () := by
  rcases p with ⟨s, a⟩
  rcases q with ⟨t, b⟩
  simp only [Pointer.isRefinedBy_iff] at h
  rcases h with ⟨rfl, rfl | rfl | rfl⟩
  · by_cases hz : n = 0 <;> simp_all [checkAccess, getObject?]
  · exact ok
  · exact checkAccess_wildcard_of_ok ok

/-- Complete representations admit no new tags. -/
private theorem ByteProvenance.complete {p : Pointer} {tags : ByteProvenance}
    (h : (ByteProvenance.ofPtr (.val p)).isRefinedBy tags)
    (notLost : p.provenance ≠ .lost) : ByteProvenance.ofPtr (.val p) = tags := by
  rcases p with ⟨_ | id | _, a⟩ <;> simp [ofPtr, isRefinedBy] at notLost h ⊢
  all_goals
    refine Array.ext (by simpa using h.1) ?_
    intro i hi hj
    have u := h.2 ⟨i, by simpa using hi⟩
    simpa [hj] using u

private theorem assembled (m : MemoryState) {x : LLVM.Byte 64} (hx : x.poison = 0)
    (a : ByteProvenance) :
    m.ptrOfByte x a = .val (Pointer.lost x.toUInt64) ∨
    ∃ p, m.ptrOfByte x a = .val p ∧ p.address = x.toUInt64 ∧ p.provenance ≠ .lost ∧
      a = ByteProvenance.ofPtr (.val p) := by
  simp only [MemoryState.ptrOfByte, ne_eq, hx, not_true_eq_false, ↓reduceIte, Id.run]
  split
  · rename_i f hf
    split
    · rename_i h
      simp at h
      refine .inr ⟨f.pointer, rfl, h.1, ?_, h.2⟩
      intro e
      rcases f with ⟨⟨o, a⟩, i⟩
      simp_all [ByteProvenance.ofPtr]
    · exact .inl rfl
  · exact .inl rfl

/-- If assembly succeeds with provenance then every byte was already tagged.
Otherwise the source is poison or lost, and a target may gain an origin. -/
theorem MemoryState.ptrOfByte_and_tags_refine (m n : MemoryState) {x y : LLVM.Byte 64}
    {a b : ByteProvenance} (bits : x ⊒ y) (tags : a.isRefinedBy b) :
    m.ptrOfByte x a ⊒ n.ptrOfByte y b ∧
    (ByteProvenance.ofPtr (m.ptrOfByte x a)).isRefinedBy
      (ByteProvenance.ofPtr (n.ptrOfByte y b)) := by
  by_cases hx : x.poison = 0
  · have eq : x = y := by
      apply LLVM.Byte.isRefinedBy_antisymm bits
      unfold LLVM.Byte.isRefinedBy at bits ⊢
      change x.poison = 0#64 at hx
      simp only [hx, BitVec.zero_or, BitVec.and_eq_allOnes_iff] at bits
      rw [hx, BitVec.not_zero, BitVec.and_allOnes, ← BitVec.not_xor_right,
        BitVec.xor_comm, BitVec.not_xor_right, bits.1, BitVec.or_allOnes]
    subst y
    rcases assembled m hx a with lost | ⟨p, _, _, hp, rfl⟩
    · rw [lost]
      refine ⟨?_, .inl rfl⟩
      rcases assembled n hx b with h | ⟨p, h, ha, _⟩ <;> rw [h] <;> simp_all [Pointer.lost]
    · rw [← ByteProvenance.complete tags hp]
      exact ⟨LLVM.Ptr.isRefinedBy_refl _, ByteProvenance.refl _⟩
  · have h : m.ptrOfByte x a = .poison := by
      simp only [ptrOfByte, hx, ↓reduceIte, ne_eq, not_false_eq_true]
      rfl
    rw [h]
    exact ⟨by simp, .inl rfl⟩

theorem MemoryState.ptrOfByte_refines (m n : MemoryState) {x y : LLVM.Byte 64}
    {a b : ByteProvenance} (bits : x ⊒ y) (tags : a.isRefinedBy b) :
    m.ptrOfByte x a ⊒ n.ptrOfByte y b :=
  (m.ptrOfByte_and_tags_refine n bits tags).1

end Veir
