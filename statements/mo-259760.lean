import Mathlib

/- Split cotangent model for Higgs deformations. The canonical complex pairing is alternating and nondegenerate for every dual pair separating both sides. Symmetric shears preserve it, giving a transition criterion. No identification of the smooth locus or global extension is proved. -/
namespace OMA.S_mo_259760

noncomputable def omega {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (P : W →ₗ[ℂ] V →ₗ[ℂ] ℂ)
    (x y : V × W) : ℂ := P x.2 y.1 - P y.2 x.1

theorem main :
    ∀ (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (P : W →ₗ[ℂ] V →ₗ[ℂ] ℂ),
    (∀ w, (∀ v, P w v = 0) → w = 0) →
    (∀ v, (∀ w, P w v = 0) → v = 0) →
    (∀ x, omega P x x = 0) ∧
    (∀ x, (∀ y, omega P x y = 0) → x = 0) ∧
    ∀ S : V →ₗ[ℂ] W, (∀ u v, P (S u) v = P (S v) u) →
      ∀ x y, omega P (x.1, x.2 + S x.1) (y.1, y.2 + S y.1) = omega P x y := by
  sorry

end OMA.S_mo_259760
