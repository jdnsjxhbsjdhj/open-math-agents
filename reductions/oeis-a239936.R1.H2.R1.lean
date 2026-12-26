import OMAReductions.R_oeis_a239936_R1

namespace OMA.R_oeis_a239936_R1_H2_R1

open OMA.S_oeis_a239936

/-- Small-shift discharge across all `1000 < n`: whenever `q n + 1` or `q n + 2` is prime, `k ∈ {1, 2}` satisfies `0 < k < n` and `(p k + q n).Prime` (`p 1 = 1`, `p 2 = 2`). -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → ((q n + 1).Prime ∨ (q n + 2).Prime) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (p k + q n).Prime

/-- Remaining indices `1000 < n` where neither `q n + 1` nor `q n + 2` is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ¬ ((q n + 1).Prime ∨ (q n + 2).Prime) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (p k + q n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a239936_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : (q n + 1).Prime ∨ (q n + 2).Prime
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a239936_R1_H2_R1
