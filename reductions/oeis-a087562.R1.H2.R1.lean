import OMAReductions.R_oeis_a087562_R1

namespace OMA.R_oeis_a087562_R1_H2_R1

open OMA.S_oeis_a087562

/-- Evaluates `stageEnd 0 = 2`, `stageEnd 1 = 3`, `stageEnd 2 = 7` and exhibits prime progressions across stages `1 ≤ n ≤ 3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 3 →
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (stageEnd (n - 1) + k * d).Prime

/-- Remaining open stages `4 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    ∃ d : ℕ, 0 < d ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → (stageEnd (n - 1) + k * d).Prime

theorem main : H1 → H2 → OMA.R_oeis_a087562_R1.H2 := by
  intro h1 h2 n hn
  by_cases hle : n ≤ 3
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a087562_R1_H2_R1
