import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-!
Split H4 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1

open Polynomial MeasureTheory Filter Metric Set
open scoped ENNReal Topology BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → Tendsto (fun r : ℝ => ENNReal.ofReal ((1 - r ^ 2) ^ (-(n:ℝ)⁻¹)) *
          Erdos114.lemniscateLength (X ^ n - 1) - ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
            ENNReal.ofReal (2 * Real.pi * ((ascPochhammer ℝ k).eval (((n : ℝ) + 1) / (2 * n)) /
              (k.factorial : ℝ)) ^ 2))
      (𝓝[<] (1:ℝ))
      (𝓝 (ENNReal.ofReal (-(2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2))))

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → Tendsto (fun r : ℝ => ENNReal.ofReal ((1 - r ^ 2) ^ (-(n:ℝ)⁻¹)) *
          Erdos114.lemniscateLength (X ^ n - 1) - ∑' k : ℕ, ENNReal.ofReal (r ^ (2 * k)) *
            ENNReal.ofReal (2 * Real.pi * ((ascPochhammer ℝ k).eval (((n : ℝ) + 1) / (2 * n)) /
              (k.factorial : ℝ)) ^ 2))
      (𝓝[<] (1:ℝ))
      (𝓝 (ENNReal.ofReal (-(2 * Real.pi * Real.Gamma (-(1 / (n : ℝ))) /
        Real.Gamma ((1 - 1 / (n : ℝ)) / 2) ^ 2))))

theorem main : H1 → H2 → OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
