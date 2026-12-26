import OMAReductions.R_oeis_a234344_R1

namespace OMA.R_oeis_a234344_R1_H2_R1

/-- Certifies Euler-totient prime sums `2^a + 3^b` across `55 < n ≤ 75`. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → 55 < n → n ≤ 75 →
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ Nat.totient k = 2 * a ∧
      Nat.totient (n - k) = 2 * b ∧ (2 ^ a + 3 ^ b).Prime

/-- Remaining tail `75 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 5 < n → 75 < n →
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ Nat.totient k = 2 * a ∧
      Nat.totient (n - k) = 2 * b ∧ (2 ^ a + 3 ^ b).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234344_R1.H2 := by
  intro h1 h2 n h5 h55
  by_cases hle : n ≤ 75
  · exact h1 n h5 h55 hle
  · exact h2 n h5 (by omega)

end OMA.R_oeis_a234344_R1_H2_R1
