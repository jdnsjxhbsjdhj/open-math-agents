import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-!
Split H3 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal Topology BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) →
    (∀ j : ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
      (((F β) ^ 2 % (F β).derivative).coeff j) β) →
    (∀ z : ℂ, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ N : ℝ → ℂ → ℝ, (∀ r ξ, N r ξ = (1 - r ^ 2) ^ (-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ n - 1)).toReal - (Erdos114.lemniscateLength
        (C ((((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ ^ (F ((r:ℂ) * ξ)).natDegree)⁻¹ *
          (F ((r:ℂ) * ξ)).comp (C (((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * X + C 0) -
          C (star ((r:ℂ) * ξ)))).toReal)) →
    ∀ R : ℝ, 0 ≤ R →
    (∀ r : ℝ, 0 ≤ r → r < 1 → ∀ ξ : ℂ, ‖ξ‖ = 1 → N r ξ < 0 →
      ∃ x : ℂ, (F 0).derivative.IsRoot x ∧ dist ξ (starRingEnd ℂ ((F 0).eval x)) ≤ R * (1 - r ^ 2)) →
    Tendsto (fun r : ℝ => ∫⁻ ξ, ENNReal.ofReal (-N r ξ)
        ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1)))
      (𝓝[Set.Ioo (0:ℝ) 1] 1) (𝓝 0)

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → ∀ F : ℂ → ℂ[X],
    (∀ β ∈ ball (0:ℂ) 1, (F β).Monic ∧ (F β).natDegree = n ∧ (F β).coeff (n-1) = 0) →
    (∀ j : ℕ, ∀ β ∈ ball (0:ℂ) 1, HasDerivAt (fun t => (F t).coeff j)
      (((F β) ^ 2 % (F β).derivative).coeff j) β) →
    (∀ z : ℂ, (F 0).derivative.IsRoot z → ‖(F 0).eval z‖ = 1) →
    ∀ N : ℝ → ℂ → ℝ, (∀ r ξ, N r ξ = (1 - r ^ 2) ^ (-(n:ℝ)⁻¹) *
      ((Erdos114.lemniscateLength (X ^ n - 1)).toReal - (Erdos114.lemniscateLength
        (C ((((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ ^ (F ((r:ℂ) * ξ)).natDegree)⁻¹ *
          (F ((r:ℂ) * ξ)).comp (C (((1 - ‖(r:ℂ) * ξ‖ ^ 2) ^ (n:ℝ)⁻¹ : ℝ) : ℂ)⁻¹ * X + C 0) -
          C (star ((r:ℂ) * ξ)))).toReal)) →
    ∀ R : ℝ, 0 ≤ R →
    (∀ r : ℝ, 0 ≤ r → r < 1 → ∀ ξ : ℂ, ‖ξ‖ = 1 → N r ξ < 0 →
      ∃ x : ℂ, (F 0).derivative.IsRoot x ∧ dist ξ (starRingEnd ℂ ((F 0).eval x)) ≤ R * (1 - r ^ 2)) →
    Tendsto (fun r : ℝ => ∫⁻ ξ, ENNReal.ofReal (-N r ξ)
        ∂((ENNReal.ofReal (2 * Real.pi))⁻¹ • (μH[1] : Measure ℂ).restrict (sphere (0:ℂ) 1)))
      (𝓝[Set.Ioo (0:ℝ) 1] 1) (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
