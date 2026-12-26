import OMAReductions.R_oeis_a355187_R1

namespace OMA.R_oeis_a355187_R1_H2_R1

/-- Base tolerance `k = 0`: `|16 * a(n) - 15 * 10^n| < 16 * 10^n` holds for all `n`. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N,
    ((0 : ℤ) + 1) * |16 * (((OMA.S_oeis_a355187.a n) : ℕ) : ℤ) - 15 * (((10 ^ n) : ℕ) : ℤ)| <
      16 * (((10 ^ n) : ℕ) : ℤ)

/-- Higher tolerances `k ≥ 1`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n ≥ N,
    ((k : ℤ) + 1) * |16 * (((OMA.S_oeis_a355187.a n) : ℕ) : ℤ) - 15 * (((10 ^ n) : ℕ) : ℤ)| <
      16 * (((10 ^ n) : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a355187_R1.H2 := by
  intro h1 h2 k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h1
  · exact h2 k hk

end OMA.R_oeis_a355187_R1_H2_R1
