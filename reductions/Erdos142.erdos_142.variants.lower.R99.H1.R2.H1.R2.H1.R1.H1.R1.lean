import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1_H1_R1

open Real Erdos142

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → k % 7 ≤ 3 → ∃ c η : ℝ, 0 < c ∧ 0 < η ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Finset ℕ, (B : Set ℕ).IsAPOfLengthFree k →
    ∀ j : ℕ, ((B.filter (fun n => n < 2 ^ (j + 1))).card : ℝ) ≤
      C * (2 ^ j * exp (-c * (log ((j : ℝ) + 1)) ^ (1 + η)))

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → k % 7 ≤ 3 → ∃ c η : ℝ, 0 < c ∧ 0 < η ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Finset ℕ, (B : Set ℕ).IsAPOfLengthFree k →
    ∀ j : ℕ, ((B.filter (fun n => n < 2 ^ (j + 1))).card : ℝ) ≤
      C * (2 ^ j * exp (-c * (log ((j : ℝ) + 1)) ^ (1 + η)))

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R99_H1_R2_H1_R2_H1_R1_H1_R1
