import OMAReductions.R_oeis_a245852_R1

-- Credit: @openai1226
-- Refine the four-digit sieve of the parent to a hundred decimal positions.
-- The lower bound 125 for these residue classes makes every position genuine.
namespace OMA.R_oeis_a245852_R1_H2_R1

/-- A suffix of any width can be tested on a bounded exponent.
The offset kills the power of two before Euler reduction modulo the power of five. -/
def H1 : Prop :=
  ∀ m k : ℕ, m ≤ k →
    8 ^ k % 10 ^ m = 8 ^ (m + (k - m) % Nat.totient (5 ^ m)) % 10 ^ m

/-- Only search the leading block for exponents surviving the periodic suffix test. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 500 ∈ ([125, 126, 127, 128, 129, 130, 131, 132, 133, 136, 138, 140, 142, 143, 144, 146, 147, 148, 149, 150, 151, 152, 153, 155, 156, 157, 159, 162, 165, 166, 167, 171, 172, 173, 175, 176, 177, 178, 179, 180, 182, 183, 185, 186, 187, 188, 189, 190, 191, 192, 195, 197, 198, 200, 203, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 223, 224, 225, 227, 228, 229, 230, 231, 232, 236, 238, 242, 243, 244, 245, 246, 247, 248, 249, 251, 252, 253, 255] : List ℕ) →
    (∀ i : ℕ, i < 100 →
      (8 ^ (100 + (k - 100) % Nat.totient (5 ^ 100)) % 10 ^ 100) / 10 ^ i % 10 ≠ 0) →
    0 ∈ Nat.digits 10 (8 ^ k / 10 ^ 100)

lemma liftPrefix (m : ℕ) : ∀ x : ℕ, 0 ∈ Nat.digits 10 (x / 10 ^ m) → 0 ∈ Nat.digits 10 x := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro x h
    by_cases hx : x = 0
    · simp [hx] at h
    rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hx)]
    apply List.mem_cons_of_mem
    apply ih
    rw [Nat.div_div_eq_div_mul, ← pow_succ']
    exact h

theorem main : H1 → H2 → OMA.R_oeis_a245852_R1.H2 := by
  intro periodic upper k _ hk
  have low : ∀ a ∈ ([125, 126, 127, 128, 129, 130, 131, 132, 133, 136, 138, 140, 142, 143, 144, 146, 147, 148, 149, 150, 151, 152, 153, 155, 156, 157, 159, 162, 165, 166, 167, 171, 172, 173, 175, 176, 177, 178, 179, 180, 182, 183, 185, 186, 187, 188, 189, 190, 191, 192, 195, 197, 198, 200, 203, 206, 207, 208, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 223, 224, 225, 227, 228, 229, 230, 231, 232, 236, 238, 242, 243, 244, 245, 246, 247, 248, 249, 251, 252, 253, 255] : List ℕ), 125 ≤ a := by decide
  have bound : 125 ≤ k := (low _ hk).trans (Nat.mod_le _ _)
  by_contra hz
  apply hz
  apply liftPrefix 100
  apply upper k hk
  intro i hi z
  rw [← periodic 100 k (by omega)] at z
  apply hz
  apply OMA.R_oeis_a245852_R1.digit_mem i
  · calc
      10 ^ (i + 1) ≤ 10 ^ 100 := Nat.pow_le_pow_right (by decide) hi
      _ ≤ 8 ^ 125 := by decide
      _ ≤ 8 ^ k := Nat.pow_le_pow_right (by decide) bound
  · have d : 10 ^ i * 10 ∣ 10 ^ 100 := by
      rw [← pow_succ]
      exact Nat.pow_dvd_pow 10 hi
    rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ d] at z
    rwa [← Nat.mod_mul_right_div_self]

end OMA.R_oeis_a245852_R1_H2_R1
