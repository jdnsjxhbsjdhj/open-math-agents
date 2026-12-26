import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2

/-!
Split H1 interval 0 < b at b = 300.
-/

namespace OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2_H1_R1

open Filter MeasureTheory
open scoped BigOperators

def H1 : Prop :=
  ∀ b : ℕ, 0 < b → b ≤ 300 → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → n ≤ k ^ 2 →
    |((∑ p ∈ (Finset.Ioc k (n + k)).filter Nat.Prime, ((n + k) / p - n / p) : ℕ) : ℝ) / k -
      Real.log (Real.log (n : ℝ) / Real.log (k : ℝ))| ≤ 1 / (b : ℝ)

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → ∀ᶠ k : ℕ in atTop, ∀ n : ℕ, k < n → n ≤ k ^ 2 →
    |((∑ p ∈ (Finset.Ioc k (n + k)).filter Nat.Prime, ((n + k) / p - n / p) : ℕ) : ℝ) / k -
      Real.log (Real.log (n : ℝ) / Real.log (k : ℝ))| ≤ 1 / (b : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 b hlo
  by_cases hle : b ≤ 300
  · exact h1 b hlo hle
  · exact h2 b (by omega)

end OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R2_H1_R1
