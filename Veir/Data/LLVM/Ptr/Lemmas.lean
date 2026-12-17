module

public import Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.LLVM.Ptr.Basic

namespace Veir.Data.LLVM.Ptr

public section

/- # isRefinedBy -/

@[simp, grind .]
theorem isRefinedBy_refl (p : Ptr) : p ⊒ p := by
  cases p <;> simp

@[grind .]
theorem isRefinedBy_trans {p₁ p₂ p₃ : Ptr}
    (h12 : p₁ ⊒ p₂) (h23 : p₂ ⊒ p₃) : p₁ ⊒ p₃ := by
  cases p₁ <;> cases p₂ <;> cases p₃ <;> simp_all
  rcases h12 with rfl | rfl <;> rcases h23 with rfl | rfl <;> simp

theorem isRefinedBy_antisymm {p q : Ptr} (h₁ : p ⊒ q) (h₂ : q ⊒ p) : p = q := by
  cases p <;> cases q <;> simp_all
  rename_i a b
  rcases h₁ with rfl | rfl
  · rfl
  · rcases h₂ with h | h
    · exact h
    · rw [h]; simp

/--
A common refinement of two pointers: they are the same, or they are at the same address and the
refinement is the pointer there without provenance.
-/
theorem common_refinement {a b c : Pointer} (hc : a ⊒ c) (hd : b ⊒ c) :
    (a = b ∧ a ⊒ c) ∨ (a ≠ b ∧ a.address = b.address ∧ c = a.wildcard) := by
  rw [Pointer.isRefinedBy_iff] at hc hd ⊢
  have ha : c.address = a.address := by rcases hc with rfl | rfl <;> simp
  have hb : c.address = b.address := by rcases hd with rfl | rfl <;> simp
  by_cases hab : a = b
  · exact .inl ⟨hab, hc⟩
  · refine .inr ⟨hab, ha.symm.trans hb, ?_⟩
    rcases hc with rfl | rfl
    · rcases hd with h | h
      · exact absurd h hab
      · rw [h]; simp
    · rfl

theorem val_isRefinedBy_iff {p : Pointer} {q : Ptr} :
    Ptr.val p ⊒ q ↔ q = .val p ∨ q = .val p.wildcard := by
  cases q <;> simp

@[simp]
theorem toInt_val {p : Pointer} : toInt (.val p) = .val p.address.toBitVec := by
  rw [toInt]

@[simp]
theorem toInt_poison : toInt .poison = .poison := by
  rw [toInt]
/- # glb? -/

/-- `glb?` is a lower bound: what it returns refines both pointer values. -/
theorem glb?_isRefinedBy {p q m : Ptr} (h : p.glb? q = some m) : p ⊒ m ∧ q ⊒ m := by
  cases p <;> cases q <;> simp [glb?] at h <;> (repeat' split at h) <;>
    simp_all [Pointer.wildcard_eq_iff, eq_comm]

/--
`glb?` is the greatest lower bound: every pointer value that refines both refines what `glb?`
returns.
-/
theorem glb?_greatest {p q e : Ptr} (hp : p ⊒ e) (hq : q ⊒ e) :
    ∃ m, p.glb? q = some m ∧ m ⊒ e := by
  cases p <;> cases q <;> cases e <;> simp_all [glb?]
  rcases common_refinement (Pointer.isRefinedBy_iff.mpr hp)
    (Pointer.isRefinedBy_iff.mpr hq) with ⟨rfl, h⟩ | ⟨hab, hAddr, rfl⟩
  · simpa using h
  · simp [hab, hAddr]

end

end Veir.Data.LLVM.Ptr
