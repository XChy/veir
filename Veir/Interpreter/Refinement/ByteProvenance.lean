module
public import Veir.Interpreter.RuntimeValue.Basic

public section
namespace Veir.ByteProvenance

/-- An empty array encodes all-untagged bytes. An existing fragment must
survive unchanged, including its byte index and the entire original pointer. -/
@[expose] def isRefinedBy (a b : ByteProvenance) : Prop :=
  a = #[] ∨ a.size = b.size ∧
    ∀ i : Fin a.size, a[i.val] = none ∨ a[i.val] = b[i.val]?.join

instance (a b : ByteProvenance) : Decidable (isRefinedBy a b) := by
  unfold isRefinedBy
  infer_instance

@[simp, grind .] theorem refl (a : ByteProvenance) : isRefinedBy a a := by
  simp [isRefinedBy]

@[grind .] theorem trans {a b c : ByteProvenance} (h : isRefinedBy a b)
    (k : isRefinedBy b c) : isRefinedBy a c := by
  rcases h with rfl | ⟨ab, h⟩
  · exact .inl rfl
  rcases k with rfl | ⟨bc, k⟩
  · left; simpa using ab
  refine .inr ⟨ab.trans bc, fun i => ?_⟩
  have hi := h i
  have j : i.val < b.size := ab ▸ i.isLt
  have hj := k ⟨i.val, j⟩
  simp [j] at hi hj ⊢
  grind

theorem antisymm {a b : ByteProvenance} (h : isRefinedBy a b) (k : isRefinedBy b a) :
    a = b := by
  rcases h with rfl | ⟨ab, h⟩
  · simp [isRefinedBy] at k; grind
  apply Array.ext ab
  intro i hi hj
  rcases k with rfl | ⟨_, k⟩
  · simp at hj
  have u := h ⟨i, hi⟩
  have v := k ⟨i, hj⟩
  simp [hi, hj] at u v
  grind

private def merge (a b : ByteProvenance) : ByteProvenance :=
  if a = #[] then b else Array.ofFn fun i : Fin a.size => a[i.val] <|> b[i.val]?.join

/-- Combine complementary fragments, rejecting any disagreement at a tagged position. -/
def glb? (a b : ByteProvenance) : Option ByteProvenance :=
  let m := merge a b
  if isRefinedBy a m ∧ isRefinedBy b m then some m else none

theorem glb?_refines {a b m : ByteProvenance} (h : glb? a b = some m) :
    isRefinedBy a m ∧ isRefinedBy b m := by
  unfold glb? at h
  dsimp at h
  split at h <;> cases h
  assumption

theorem glb?_greatest {a b c : ByteProvenance} (h : isRefinedBy a c) (k : isRefinedBy b c) :
    ∃ m, glb? a b = some m ∧ isRefinedBy m c := by
  by_cases ha : a = #[]
  · subst a
    exact ⟨b, by simp [glb?, merge, show isRefinedBy #[] b from .inl rfl], k⟩
  have ⟨ac, h⟩ := h.resolve_left ha
  have am : isRefinedBy a (merge a b) := by
    refine .inr ⟨by simp [merge, ha], fun i => ?_⟩
    simp [merge, ha]
    cases a[i.val] <;> simp
  have bm : isRefinedBy b (merge a b) := by
    rcases k with rfl | ⟨bc, k⟩
    · exact .inl rfl
    refine .inr ⟨by simp [merge, ha, ac, bc], fun i => ?_⟩
    have j : i.val < a.size := by omega
    have u := h ⟨i.val, j⟩
    have v := k i
    simp [merge, ha, j] at u v ⊢
    rcases u with u | u <;> rcases v with v | v <;> simp [u, v]
  refine ⟨merge a b, by simp [glb?, am, bm], .inr ⟨by simp [merge, ha, ac], ?_⟩⟩
  intro i
  have j : i.val < a.size := by simpa [merge, ha] using i.isLt
  have u := h ⟨i.val, j⟩
  simp [merge, ha] at u ⊢
  rcases k with rfl | ⟨bc, k⟩
  · simpa using u
  have l : i.val < b.size := by omega
  have v := k ⟨i.val, l⟩
  simp [l] at v ⊢
  rcases u with u | u <;> rcases v with v | v <;> simp [u, v]

end Veir.ByteProvenance
