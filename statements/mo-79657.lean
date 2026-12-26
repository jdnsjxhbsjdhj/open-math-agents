import Mathlib

/-! Mean curvature of a C^{1,1} graph. f is differentiable on R^n with L Lipschitz first partial
derivatives. D is the i-th partial derivative, nu the horizontal part of the unit normal and H the
divergence of nu, that is the mean curvature (sum of principal curvatures) of the graph of f. -/

namespace OMA.S_mo_79657

open MeasureTheory

variable {n : ℕ}

noncomputable def D (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

noncomputable def W (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.sqrt (1 + ∑ j, D f j x ^ 2)

noncomputable def nu (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  D f i x / W f x

noncomputable def H (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, D (nu f i) i x

theorem main :
    ∀ (n : ℕ) (f : (Fin n → ℝ) → ℝ) (L : NNReal), Differentiable ℝ f →
      (∀ i, LipschitzWith L (D f i)) →
      (∀ᵐ x : Fin n → ℝ,
        (∀ i, DifferentiableAt ℝ (D f i) x) ∧
        (∀ i j, D (D f j) i x = D (D f i) j x) ∧
        (∀ i j, |D (D f j) i x| ≤ L) ∧
        H f x = (∑ i, D (D f i) i x) / W f x
          - (∑ i, ∑ j, D f i x * D f j x * D (D f j) i x) / W f x ^ 3 ∧
        |H f x| ≤ 2 * n * L) ∧
      (∀ (φ : (Fin n → ℝ) → ℝ) (K : NNReal), LipschitzWith K φ → HasCompactSupport φ →
        ∫ x, ∑ i, nu f i x * D φ i x = - ∫ x, H f x * φ x) := by
  sorry

end OMA.S_mo_79657
