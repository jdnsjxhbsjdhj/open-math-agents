import OMAReductions.R_oeis_a234347_R1

namespace OMA.R_oeis_a234347_R1_H2_R1

/-- Certifies totient-power prime witnesses `3^k + 3^(φ(n - k) / 2) - 1` across `53 < n ≤ 74`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → 53 < n → n ≤ 74 →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (3 ^ k + 3 ^ (Nat.totient (n - k) / 2) - 1).Prime

/-- Remaining tail `74 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → 74 < n →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ (3 ^ k + 3 ^ (Nat.totient (n - k) / 2) - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234347_R1.H2 := by
  intro h1 h2 n h3 h53
  by_cases hle : n ≤ 74
  · exact h1 n h3 h53 hle
  · exact h2 n h3 (by omega)

end OMA.R_oeis_a234347_R1_H2_R1
