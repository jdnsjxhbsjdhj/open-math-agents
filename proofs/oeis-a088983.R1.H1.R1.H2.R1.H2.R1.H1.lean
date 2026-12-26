import OMAReductions.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1

/-!
# oeis-a088983.R1.H1.R1.H2.R1.H2.R1.H1: the hypotheses are incompatible

Write N = 2^a 3^b. Modulo 7, 2 = 3^2, so N = 3^(2a+b); 3 has order 6, so N = 1 (mod 7) gives
2a + b = 0 (mod 6), and b is even. Modulo 5, 3 = 2^3, so N = 2^(a+3b); 2 has order 4, so
N = 4 = 2^2 (mod 5) gives a + 3b = 2 (mod 4), and with b even, a is even. This contradicts the
hypothesis that a and b are not both even, so the step holds with nothing left to prove.
The residues are checked by `decide` over a mod 4, b mod 4 and a mod 3, b mod 6.
-/

namespace A088983C21

/-- x^a mod M depends only on a mod d when x^d = 1 (mod M). -/
theorem pow_mod_period {x d M : ℕ} (a : ℕ) (hM : 2 ≤ M) (h : x ^ d % M = 1) :
    x ^ a % M = x ^ (a % d) % M := by
  have e : x ^ a = (x ^ d) ^ (a / d) * x ^ (a % d) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [e, Nat.mul_mod, Nat.pow_mod, h, one_pow, Nat.one_mod_eq_one.mpr (by omega), one_mul,
    Nat.mod_mod]

/-- N = 4 (mod 5) and N = 1 (mod 7) force a and b to be even. -/
theorem even_even {a b : ℕ} (h5 : (2^a*3^b) % 5 = 4) (h7 : (2^a*3^b) % 7 = 1) :
    2 ∣ a ∧ 2 ∣ b := by
  have e5 : (2^a*3^b) % 5 = (2^(a%4) * 3^(b%4)) % 5 := by
    rw [Nat.mul_mod, pow_mod_period a (by norm_num) (by norm_num : 2^4 % 5 = 1),
      pow_mod_period b (by norm_num) (by norm_num : 3^4 % 5 = 1), ← Nat.mul_mod]
  have e7 : (2^a*3^b) % 7 = (2^(a%3) * 3^(b%6)) % 7 := by
    rw [Nat.mul_mod, pow_mod_period a (by norm_num) (by norm_num : 2^3 % 7 = 1),
      pow_mod_period b (by norm_num) (by norm_num : 3^6 % 7 = 1), ← Nat.mul_mod]
  rw [e5] at h5
  rw [e7] at h7
  have key5 : ∀ r : ℕ, r < 4 → ∀ s : ℕ, s < 4 → (2^r * 3^s) % 5 = 4 →
      (r + 3 * s) % 4 = 2 := by decide
  have key7 : ∀ r : ℕ, r < 3 → ∀ s : ℕ, s < 6 → (2^r * 3^s) % 7 = 1 → s % 2 = 0 := by decide
  have k5 := key5 (a % 4) (Nat.mod_lt _ (by norm_num)) (b % 4) (Nat.mod_lt _ (by norm_num)) h5
  have k7 := key7 (a % 3) (Nat.mod_lt _ (by norm_num)) (b % 6) (Nat.mod_lt _ (by norm_num)) h7
  constructor <;> omega

end A088983C21

theorem OMA.solution : OMA.R_oeis_a088983_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a b _ _ _ h5 h7 _ hsq _ _ _
  exact absurd (A088983C21.even_even h5 h7) hsq
