import OMAReductions.R_oeis_a084746_R1

namespace OMA.R_oeis_a084746_R1_H2_R1

/-- Explicit small prime witnesses `n ^ k - k` across `12 ≤ n ≤ 21` (`k = 1, 2, 1, 2, 3, 6, 1, 2, 1, 2`). -/
def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 21 → ∃ k : ℕ, 0 < k ∧ (n ^ k - k).Prime

/-- Remaining open cases `n = 11` and `21 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 11 ∨ 21 < n) → ∃ k : ℕ, 0 < k ∧ (n ^ k - k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a084746_R1.H2 := by
  intro h1 h2 n hn
  by_cases h11 : n = 11
  · exact h2 n (Or.inl h11)
  · by_cases hle : n ≤ 21
    · exact h1 n (by omega) hle
    · exact h2 n (Or.inr (by omega))

end OMA.R_oeis_a084746_R1_H2_R1
