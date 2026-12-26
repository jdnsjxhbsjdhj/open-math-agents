import Mathlib

namespace OMA.S_mo_191940

open MulAction

/- The descent unit for a diagram of sets indexed by a group G: an equivariant map Y to X is sent to the pullback of its colimit, the pairs (x, orbit of y) with the same orbit in X. -/
def unit {G X Y : Type} [Group G] [MulAction G X] [MulAction G Y] (f : Y →[G] X) (y : Y) :
    {p : X × orbitRel.Quotient G Y //
      (Quotient.mk'' p.1 : orbitRel.Quotient G X) =
        Quotient.map' f (fun a b (h : a ∈ orbit G b) => by
          obtain ⟨g, rfl⟩ := h
          exact ⟨g, (map_smul f g b).symm⟩) p.2} :=
  ⟨(f y, Quotient.mk'' y), rfl⟩

theorem main :
    ∀ (G X : Type) [Group G] [MulAction G X],
      (∀ (Y : Type) [MulAction G Y] (f : Y →[G] X), Function.Surjective (unit f)) ∧
      ((∀ (Y : Type) [MulAction G Y] (f : Y →[G] X), Function.Bijective (unit f)) ↔
        ∀ (g : G) (x : X), g • x = x → g = 1) ∧
      (∀ (Z : Type) (q : Z → orbitRel.Quotient G X),
        (∀ z, ∃ x : X, Quotient.mk'' x = q z) ∧
        (∀ (z : Z) (x x' : X), Quotient.mk'' x = q z → Quotient.mk'' x' = q z →
          ∃ g : G, g • x = x')) := by
  sorry

end OMA.S_mo_191940
