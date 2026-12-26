import OMAReductions.R_Green46_green_46_improve_upper_conjectured_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Green46_green_46_improve_upper_conjectured_R1_H2_R1

open scoped Asymptotics

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ N : ℕ, ∀ x : ℕ, N ≤ x → Green46.maxY x ≤ (x : ℝ) ^ (1 + 1 / ((k : ℝ) + 1))

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ N : ℕ, ∀ x : ℕ, N ≤ x → Green46.maxY x ≤ (x : ℝ) ^ (1 + 1 / ((k : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_Green46_green_46_improve_upper_conjectured_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Green46_green_46_improve_upper_conjectured_R1_H2_R1
