import OMAReductions.R_oeis_a233183_R1

namespace OMA.R_oeis_a233183_R1_H2_R1

/-- Central-binomial small-`k` boundary reduction (`k ∈ {1, 2, 3}` with `C(2, 1) = 2`, `C(4, 2) = 6`, `C(6, 3) = 20`): discharges every `n > 1000` for which `2 + p_{n-1}`, `6 + p_{n-2}`, or `20 + p_{n-3}` is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000 < n →
    (Nat.Prime (2 + Nat.nth Nat.Prime (n - 2)) ∨
     Nat.Prime (6 + Nat.nth Nat.Prime (n - 3)) ∨
     Nat.Prime (20 + Nat.nth Nat.Prime (n - 4))) →
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ n = k + m ∧
      Nat.Prime (Nat.choose (2 * k) k + Nat.nth Nat.Prime (m - 1))

/-- Remaining `n > 1000` where `2 + p_{n-1}`, `6 + p_{n-2}`, and `20 + p_{n-3}` are all composite. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    ¬ Nat.Prime (2 + Nat.nth Nat.Prime (n - 2)) →
    ¬ Nat.Prime (6 + Nat.nth Nat.Prime (n - 3)) →
    ¬ Nat.Prime (20 + Nat.nth Nat.Prime (n - 4)) →
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ n = k + m ∧
      Nat.Prime (Nat.choose (2 * k) k + Nat.nth Nat.Prime (m - 1))

theorem main : H1 → H2 → OMA.R_oeis_a233183_R1.H2 := by
  intro h1 h2 n hn
  by_cases hc1 : Nat.Prime (2 + Nat.nth Nat.Prime (n - 2))
  · exact h1 n hn (Or.inl hc1)
  · by_cases hc2 : Nat.Prime (6 + Nat.nth Nat.Prime (n - 3))
    · exact h1 n hn (Or.inr (Or.inl hc2))
    · by_cases hc3 : Nat.Prime (20 + Nat.nth Nat.Prime (n - 4))
      · exact h1 n hn (Or.inr (Or.inr hc3))
      · exact h2 n hn hc1 hc2 hc3

end OMA.R_oeis_a233183_R1_H2_R1
