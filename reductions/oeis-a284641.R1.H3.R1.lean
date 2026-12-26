import OMAReductions.R_oeis_a284641_R1

/-!
Split H3 interval 14245912189077 < n at n = 14245912190077.
-/

namespace OMA.R_oeis_a284641_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 14245912189077 < n → n ≤ 14245912190077 → ∃ b : Fin 12 → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n

def H2 : Prop :=
  ∀ n : ℕ, 14245912190077 < n → ∃ b : Fin 12 → ℕ, (∀ i, ∃ k : ℕ, b i = k ^ 2 * (k + 1) ^ 2 / 4) ∧ ∑ i, b i = n

theorem main : H1 → H2 → OMA.R_oeis_a284641_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 14245912190077
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a284641_R1_H3_R1
