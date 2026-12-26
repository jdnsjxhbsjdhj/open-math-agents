import OMAReductions.R_oeis_a066881_R1

namespace OMA.R_oeis_a066881_R1_H2_R1

open ArithmeticFunction

/-- Expresses `sigma 1` directly as a finite divisor sum and excludes all powers of `2` (`k = 2^r`) for `m > 5`. -/
def H1 : Prop :=
  (∀ x : ℕ, sigma 1 x = ∑ d ∈ x.divisors, d) ∧
  (∀ m r : ℕ, 5 < m → sigma 1 (Nat.totient (2 ^ r)) ≠ m * sigma 1 (2 ^ r))

/-- Divisor-sum formulation for `m > 5` (with redundant `1 ≤ m` and powers of `2` excluded). -/
def H2 : Prop :=
  ∀ m : ℕ, 5 < m →
    ∃ k : ℕ, 2 ≤ k ∧ (∑ d ∈ (Nat.totient k).divisors, d) = m * (∑ d ∈ k.divisors, d)

theorem main : H1 → H2 → OMA.R_oeis_a066881_R1.H2 := by
  intro h1 h2 m hm _
  obtain ⟨k, hk2, heq⟩ := h2 m hm
  refine ⟨k, by omega, ?_⟩
  rw [h1.1 (Nat.totient k), h1.1 k]
  exact heq

end OMA.R_oeis_a066881_R1_H2_R1
