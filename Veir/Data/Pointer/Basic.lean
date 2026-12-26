module

namespace Veir.Data

public section

/-- Lost provenance grants no access, even at address zero. The null pointer
has the provenance of object zero. A wildcard may access any covering object. -/
inductive Provenance where
  | lost
  | object (id : Nat)
  | wildcard
deriving Inhabited, Repr, DecidableEq, Hashable

/-- Refinement can supply a missing origin or widen one to a wildcard. -/
def Provenance.isRefinedBy (s t : Provenance) : Prop :=
  s = .lost ∨ s = t ∨ t = .wildcard

structure Pointer where
  provenance : Provenance
  address : UInt64
deriving Inhabited, Repr, DecidableEq, Hashable

namespace Pointer

/-- The null pointer. -/
def null : Pointer := ⟨.object 0, 0⟩

/-- Address bits recovered without a complete pointer representation. -/
def lost (address : UInt64) : Pointer := ⟨.lost, address⟩

/-- The pointer `i` bytes past `p`. -/
def addBytes (p : Pointer) (i : Nat) : Pointer :=
  ⟨p.provenance, p.address + i.toUInt64⟩

/-- Adding `a` and then `b` bytes adds `a + b` bytes, as the address wraps around. -/
theorem addBytes_addBytes (p : Pointer) (a b : BitVec 64) :
    (p.addBytes a.toNat).addBytes b.toNat = p.addBytes (a + b).toNat := by
  simp only [addBytes, Pointer.mk.injEq, true_and, ← UInt64.toNat_inj, UInt64.toNat_add, Nat.toUInt64_eq,
    UInt64.toNat_ofNat', BitVec.toNat_add]
  omega

/-- The pointer at `p`'s address with unrestricted provenance. -/
def wildcard (p : Pointer) : Pointer := ⟨.wildcard, p.address⟩

@[simp, grind =]
theorem wildcard_wildcard (p : Pointer) : p.wildcard.wildcard = p.wildcard := by
  simp [wildcard]

@[simp, grind =]
theorem wildcard_address (p : Pointer) : p.wildcard.address = p.address := by
  simp [wildcard]

@[simp, grind =]
theorem wildcard_provenance (p : Pointer) : p.wildcard.provenance = .wildcard := by simp [wildcard]

@[simp, grind .]
theorem wildcard_ne_null (p : Pointer) : p.wildcard ≠ null := by
  simp [wildcard, null]

/-- Refinement preserves the address and can increase access permissions. -/
def isRefinedBy (p q : Pointer) : Prop :=
  q.address = p.address ∧ p.provenance.isRefinedBy q.provenance

@[inherit_doc] infix:50 " ⊒ " => Pointer.isRefinedBy

@[simp, grind =]
theorem isRefinedBy_iff {p q : Pointer} : p ⊒ q ↔
    q.address = p.address ∧
      (p.provenance = .lost ∨ p.provenance = q.provenance ∨ q.provenance = .wildcard) := Iff.rfl

theorem isRefinedBy.address_eq {p q : Pointer} (h : p ⊒ q) : q.address = p.address := h.1

theorem isRefinedBy.addBytes {p q : Pointer} (h : p ⊒ q) (i : Nat) :
    p.addBytes i ⊒ q.addBytes i := by
  exact ⟨congrArg (· + i.toUInt64) h.address_eq, h.2⟩

instance : ToString Pointer where
  toString p := match p.provenance with
    | .lost => s!"ptr(lost, {p.address})"
    | .object id => s!"ptr({id}, {p.address})"
    | .wildcard => s!"ptr(*, {p.address})"

end Pointer

end

end Veir.Data
