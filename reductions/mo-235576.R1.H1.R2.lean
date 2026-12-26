import OMAReductions.R_mo_235576_R1

/-!
# A local square test for the quotient-two case of MathOverflow 235576

If 2 sigma(b²) + 1 = 3 b², then for each coprime splitting b = u v,
every divisor d of sigma(u²) admits a square root of 3, namely 3 b modulo d.
Thus a single bad divisor of a local sum excludes every coprime extension.
For example, sigma(5²) = 31, and 3 is not a square modulo 31.
The two remaining tasks use squarefree and repeated prime factors respectively.
-/

namespace OMA.R_mo_235576_R1_H1_R2

open OMA.S_mo_235576 ArithmeticFunction

private theorem local_square {b : ℕ}
    (he : 2 * sigma 1 (b ^ 2) + 1 = 3 * b ^ 2)
    (u v : ℕ) (huv : u * v = b) (hc : u.Coprime v)
    (d : ℕ) (hd : d ∣ sigma 1 (u ^ 2)) :
    ∃ x : ℕ, d ∣ x ^ 2 - 3 ∧ 3 ≤ x ^ 2 := by
  have hdiv : d ∣ sigma 1 (b ^ 2) := by
    rw [← huv, mul_pow, isMultiplicative_sigma.map_mul_of_coprime
      ((hc.pow_left 2).pow_right 2)]
    exact hd.trans (dvd_mul_right _ _)
  have hx : (3 * b) ^ 2 = 6 * sigma 1 (b ^ 2) + 3 := by
    rw [mul_pow, show (3 : ℕ) ^ 2 = 9 by rfl]
    omega
  refine ⟨3 * b, ?_, by omega⟩
  rw [hx, Nat.add_sub_cancel]
  exact hdiv.trans (dvd_mul_left _ _)

/-- On squarefree inputs the local sums for primes p are just p² + p + 1. -/
def H1 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → ¬ IsPrimePow b → Squarefree b →
    (∀ u v : ℕ, u * v = b → u.Coprime v →
      ∀ d : ℕ, d ∣ sigma 1 (u ^ 2) → ∃ x : ℕ, d ∣ x ^ 2 - 3 ∧ 3 ≤ x ^ 2) →
    2 * sigma 1 (b ^ 2) + 1 ≠ 3 * b ^ 2

/-- For repeated primes the test applies to each entire prime-power block. -/
def H2 : Prop :=
  ∀ b : ℕ, Odd b → 1 < b → ¬ IsPrimePow b → ¬ Squarefree b →
    (∀ u v : ℕ, u * v = b → u.Coprime v →
      ∀ d : ℕ, d ∣ sigma 1 (u ^ 2) → ∃ x : ℕ, d ∣ x ^ 2 - 3 ∧ 3 ≤ x ^ 2) →
    2 * sigma 1 (b ^ 2) + 1 ≠ 3 * b ^ 2

theorem main : H1 → H2 → OMA.R_mo_235576_R1.H1 := by
  intro hs hr b ho hb hn he
  have hle : b ^ 2 ≤ sigma 1 (b ^ 2) := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hpos : 0 < b ^ 2 := by positivity
  unfold properSigmaSq at he
  have eqn : 2 * sigma 1 (b ^ 2) + 1 = 3 * b ^ 2 := by omega
  by_cases h : Squarefree b
  · exact hs b ho hb hn h (local_square eqn) eqn
  · exact hr b ho hb hn h (local_square eqn) eqn

end OMA.R_mo_235576_R1_H1_R2
