import Mathlib

/- Fiberwise descent criterion for ambient covector sets along surjective restriction maps. Two sets come from one unique intrinsic subset exactly when membership agrees on all pairs with equal restriction. This requires saturation in conormal directions and does not establish it for sheaf singular supports. -/
namespace OMA.S_mo_354764


theorem main : ∀ (V W T : Type) [AddCommGroup V] [AddCommGroup W] [AddCommGroup T]
    [Module ℂ V] [Module ℂ W] [Module ℂ T]
    (p : V →ₗ[ℂ] T) (q : W →ₗ[ℂ] T) (A : Set V) (B : Set W),
    Function.Surjective p → Function.Surjective q →
    ((∀ v w, p v = q w → (v ∈ A ↔ w ∈ B)) ↔
      ∃! S : Set T, p ⁻¹' S = A ∧ q ⁻¹' S = B) := by
  sorry

end OMA.S_mo_354764
