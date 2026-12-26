import OMAReductions.R_wp_bochner_riesz_conjecture_R1_H2_R1_H2_R1

/-!
Split H3 interval 3 ≤ n at n = 303.
-/

namespace OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1_H2_R1_H3_R1

open MeasureTheory
open scoped FourierTransform ENNReal NNReal

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 303 → ∀ p δ : ℝ, 2 < p → 0 < δ →
    (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 < δ →
    ∃ C : ℕ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume = 1 →
      eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞)

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → ∀ p δ : ℝ, 2 < p → 0 < δ →
    (n : ℝ) * |1 / p - 1 / 2| - 1 / 2 < δ →
    ∃ C : ℕ, ∀ f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ,
      eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal p) volume = 1 →
      eLpNorm (𝓕⁻ (fun ξ : EuclideanSpace ℝ (Fin n) =>
          (((max (1 - ‖ξ‖ ^ 2) 0) ^ δ : ℝ) : ℂ) * 𝓕 (f : EuclideanSpace ℝ (Fin n) → ℂ) ξ))
        (ENNReal.ofReal p) volume ≤ (C : ℝ≥0∞)

theorem main : H1 → H2 → OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_wp_bochner_riesz_conjecture_R1_H2_R1_H2_R1_H3_R1
