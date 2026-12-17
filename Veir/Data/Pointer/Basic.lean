module

namespace Veir.Data

public section

/--
  A pointer into interpreter memory: the object it may access and its
  address. Its offset into the object is the address less the object's base.
  A pointer without an object (`none`) may access any object that holds the bytes.
-/
structure Pointer where
  object : Option Nat
  address : UInt64
deriving Inhabited, Repr, DecidableEq, Hashable

namespace Pointer

/-- The null pointer. -/
def null : Pointer := ⟨some 0, 0⟩

/-- The pointer `i` bytes past `p`. -/
def addBytes (p : Pointer) (i : Nat) : Pointer :=
  ⟨p.object, p.address + i.toUInt64⟩

/-- Adding `a` and then `b` bytes adds `a + b` bytes, as the address wraps around. -/
theorem addBytes_addBytes (p : Pointer) (a b : BitVec 64) :
    (p.addBytes a.toNat).addBytes b.toNat = p.addBytes (a + b).toNat := by
  simp only [addBytes, Pointer.mk.injEq, true_and, ← UInt64.toNat_inj, UInt64.toNat_add, Nat.toUInt64_eq,
    UInt64.toNat_ofNat', BitVec.toNat_add]
  omega

/-- The pointer at `p`'s address that has no provenance. -/
def wildcard (p : Pointer) : Pointer := ⟨none, p.address⟩

@[simp, grind =]
theorem wildcard_wildcard (p : Pointer) : p.wildcard.wildcard = p.wildcard := by
  simp [wildcard]

@[simp, grind =]
theorem wildcard_address (p : Pointer) : p.wildcard.address = p.address := by
  simp [wildcard]

@[simp, grind =]
theorem wildcard_object (p : Pointer) : p.wildcard.object = none := by
  simp [wildcard]

theorem mk_none_eq_wildcard (o : Option Nat) (a : UInt64) :
    (⟨none, a⟩ : Pointer) = (⟨o, a⟩ : Pointer).wildcard := by
  simp [wildcard]

theorem wildcard_eq_iff {p q : Pointer} :
    p.wildcard = q ↔ q.object = none ∧ q.address = p.address := by
  rcases q with ⟨o, a⟩
  simp [wildcard, eq_comm]

/-- A pointer without provenance is not null. -/
@[simp, grind .]
theorem wildcard_ne_null (p : Pointer) : p.wildcard ≠ null := by
  simp [wildcard, null]

/-- `p'` refines `p`: it is `p`, or the pointer at `p`'s address without provenance. -/
def isRefinedBy (p p' : Pointer) : Prop := p' = p ∨ p' = p.wildcard

@[inherit_doc] infix:50 " ⊒ " => Pointer.isRefinedBy

@[simp, grind =]
theorem isRefinedBy_iff {p p' : Pointer} : p ⊒ p' ↔ p' = p ∨ p' = p.wildcard := Iff.rfl

/-- A refinement of a pointer has the same address as the pointer. -/
theorem isRefinedBy.address_eq {p p' : Pointer} (h : p ⊒ p') : p'.address = p.address := by
  rcases h with rfl | rfl <;> rfl

/-- The pointers `i` bytes past a pointer and past its refinement refine. -/
theorem isRefinedBy.addBytes {p p' : Pointer} (h : p ⊒ p') (i : Nat) :
    p.addBytes i ⊒ p'.addBytes i := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

instance : ToString Pointer where
  toString p := match p.object with
    | some object => s!"ptr({object}, {p.address})"
    | none => s!"ptr(*, {p.address})"

end Pointer

end

end Veir.Data
