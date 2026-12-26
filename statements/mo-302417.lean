import Mathlib

/-!
# Pointwise Kahler compatibility for shifted symplectic forms

Source: https://mathoverflow.net/questions/302417

The question asks whether the classical compatibility conditions w(Ju,Jv) = w(u,v) and w(u,Ju) > 0
make sense for derived stacks. This statement tests their literal transcription on a graded real
tangent space: a graded antisymmetric form w of degree n (it pairs degree i with degree n-i) and a
degree preserving complex structure J. Positivity forces all of the tangent space into the single
degree n/2, with n divisible by 4, and such structures exist for every n divisible by 4.
-/

namespace OMA.S_mo_302417

/-- Literal Kahler compatibility between a graded antisymmetric form of degree n and J. -/
structure Compatible (n : ℤ) (W : Type) [AddCommGroup W] [Module ℝ W]
    (deg : ℤ → Submodule ℝ W) (w : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] W) : Prop where
  pairing : ∀ i j, i + j ≠ n → ∀ u ∈ deg i, ∀ v ∈ deg j, w u v = 0
  antisymm : ∀ i j, ∀ u ∈ deg i, ∀ v ∈ deg j, w u v = -(((i * j).negOnePow : ℤ) : ℝ) * w v u
  J_deg : ∀ i, ∀ u ∈ deg i, J u ∈ deg i
  J_sq : ∀ u, J (J u) = -u
  J_inv : ∀ u v, w (J u) (J v) = w u v
  positive : ∀ i, ∀ u ∈ deg i, u ≠ 0 → 0 < w u (J u)

theorem main :
    (∀ (n : ℤ) (W : Type) [AddCommGroup W] [Module ℝ W] (deg : ℤ → Submodule ℝ W)
        (w : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (J : W →ₗ[ℝ] W), Compatible n W deg w J →
      (∀ i, deg i ≠ ⊥ → 2 * i = n ∧ Even i) ∧ ((∃ i, deg i ≠ ⊥) → 4 ∣ n)) ∧
    (∀ n : ℤ, 4 ∣ n → ∃ (deg : ℤ → Submodule ℝ (ℝ × ℝ))
        (w : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ) (J : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      Compatible n (ℝ × ℝ) deg w J ∧ deg (n / 2) = ⊤ ∧
      (∀ u, u ≠ 0 → ∃ v, w u v ≠ 0)) := by
  sorry

end OMA.S_mo_302417
