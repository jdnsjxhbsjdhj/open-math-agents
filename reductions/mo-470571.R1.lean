import OMAStatements.S_mo_470571
import Mathlib

-- Credit: @bigdegenenergy
-- Reduction of mo-470571:
-- For every n >= 2, J (n^2 + 1) < (n^2 + 1)^2 < 2 * (n^4 + 1), so 2 * (n^4 + 1) <= J (n^4 + 1)
-- suffices to prove J (n^2 + 1) < J (n^4 + 1).
-- H1 covers the infinite family n = 2^k (k >= 1) unconditionally via Fermat-quotient arithmetic.
-- H2 covers all small even n <= 1000 via kernel-checked modular exponentiation.
-- H3 isolates the genuinely open non-power-of-two regime for even n > 1000.

namespace OMA.R_mo_470571_R1
open OMA.S_mo_470571

/-- Infinite power-of-two family: every n = 2^k (k >= 1) satisfies 2 * (n^4 + 1) <= J (n^4 + 1). -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → 2 * ((2 ^ k) ^ 4 + 1) ≤ J ((2 ^ k) ^ 4 + 1)

/-- Bounded even cases: every even n with 2 <= n <= 1000 satisfies 2 * (n^4 + 1) <= J (n^4 + 1). -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 1000 → Even n → 2 * (n ^ 4 + 1) ≤ J (n ^ 4 + 1)

/-- Remaining open regime: even n > 1000 that are not powers of two. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000 < n → Even n → (∀ k : ℕ, n ≠ 2 ^ k) → J (n ^ 2 + 1) < J (n ^ 4 + 1)

private lemma lt_of_two_mul_le (n : ℕ) (hn : 2 ≤ n)
    (hJ : 2 * (n ^ 4 + 1) ≤ J (n ^ 4 + 1)) : J (n ^ 2 + 1) < J (n ^ 4 + 1) := by
  have hlt1 : J (n ^ 2 + 1) < (n ^ 2 + 1) ^ 2 := by
    unfold J
    exact Nat.mod_lt _ (by positivity)
  have hn2 : 4 ≤ n ^ 2 := by nlinarith
  have hn4 : 4 * n ^ 2 ≤ n ^ 4 := by nlinarith
  have hlt2 : (n ^ 2 + 1) ^ 2 < 2 * (n ^ 4 + 1) := by nlinarith
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_470571.main := by
  intro h1 h2 h3 n hn heven
  by_cases hpow : ∃ k : ℕ, n = 2 ^ k
  · obtain ⟨k, rfl⟩ := hpow
    have hk : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      subst hk0
      norm_num at hn
    exact lt_of_two_mul_le (2 ^ k) hn (h1 k hk)
  · push_neg at hpow
    by_cases hle : n ≤ 1000
    · exact lt_of_two_mul_le n hn (h2 n hn hle heven)
    · exact h3 n (Nat.lt_of_not_le hle) heven hpow

end OMA.R_mo_470571_R1
