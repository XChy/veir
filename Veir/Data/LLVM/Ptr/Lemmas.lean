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
  cases p₁ <;> cases p₂ <;> cases p₃ <;> simp_all <;> grind

theorem isRefinedBy_antisymm {p q : Ptr} (h₁ : p ⊒ q) (h₂ : q ⊒ p) : p = q := by
  cases p <;> cases q <;> simp_all <;> grind [cases Pointer]

theorem val_isRefinedBy_iff {p : Pointer} {q : Ptr} :
    Ptr.val p ⊒ q ↔ ∃ r, q = .val r ∧ p ⊒ r := by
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
  cases p <;> cases q <;> simp [glb?] at h <;> grind [cases Ptr, cases Pointer]

/--
`glb?` is the greatest lower bound: every pointer value that refines both refines what `glb?`
returns.
-/
theorem glb?_greatest {p q e : Ptr} (hp : p ⊒ e) (hq : q ⊒ e) :
    ∃ m, p.glb? q = some m ∧ m ⊒ e := by
  cases p <;> cases q <;> cases e <;> try simp_all [glb?] <;> done
  rename_i a b c
  have eq : a.address = b.address :=
    (Pointer.isRefinedBy.address_eq hp).symm.trans (Pointer.isRefinedBy.address_eq hq)
  simp only [glb?, eq, ne_eq, not_true_eq_false, ↓reduceIte]
  repeat' split
  all_goals refine ⟨_, rfl, ?_⟩ <;> simp at * <;> grind [cases Pointer]

end

end Veir.Data.LLVM.Ptr
