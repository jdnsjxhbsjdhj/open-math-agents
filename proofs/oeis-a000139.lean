import OMAStatements.S_oeis_a000139

-- Problem: A000139
-- Statement: statements/oeis-a000139.lean
-- First Lean proof in #7393. The factorial identity and parity reduction below
-- come from the shortenings in #14936 and #144151. Conjecture by Peter Bala.

/-!
The factorial quotient has the same parity as `Nat.choose (3 * n) (n + 1)`.
Lucas's theorem reduces oddness to the absence of a binary carry.
The parity characterization is recorded at https://oeis.org/A324964.
-/

namespace OMA.S_oeis_a000139

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d7899da09e5482a3db161e9052164d51df76739/proofs/oeis-a000139.lean
/-- Divide the cleared identity once, keeping the quotient in natural numbers. -/
private lemma factorial_parity (n : ℕ) : Odd (a n) ↔ Odd ((3*n).choose (n+1)) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n + 1 by omega)
  have h3 := Nat.choose_mul_factorial_mul_factorial (show n + 1 ≤ 3 * n + 1 by omega)
  rw [show 3 * n - n = 2 * n by omega] at h1
  rw [show 3 * n + 1 - n = 2 * n + 1 by omega] at h2
  rw [show 3 * n + 1 - (n + 1) = 2 * n by omega] at h3
  let D := (2 * n + 1).factorial * (n + 1).factorial
  have key : 2 * (3 * n).factorial + D * (8 * (3 * n + 1).choose n) =
      D * (9 * (3 * n).choose n + (3 * n + 1).choose (n + 1)) := by
    unfold D
    simp only [Nat.factorial_succ] at h2 h3 ⊢
    zify at h1 h2 h3 ⊢
    linear_combination 8 * ((n : ℤ) + 1) * h2 - 9 * (2 * (n : ℤ) + 1) * ((n : ℤ) + 1) * h1 -
      (2 * (n : ℤ) + 1) * h3
  have hd : 0 < D := by unfold D; positivity
  have h := congrArg (· / D) key
  rw [Nat.add_mul_div_left _ _ hd, Nat.mul_div_cancel_left _ hd, Nat.choose_succ_succ] at h
  simp only [Nat.succ_eq_add_one] at h
  unfold a
  unfold D at h
  rw [Nat.odd_iff, Nat.odd_iff]
  omega

/-- Lucas at two, testing only the low bit before recurring. -/
private lemma digit (n k : ℕ) : Odd (n.choose k) ↔
    k % 2 ≤ n % 2 ∧ Odd ((n / 2).choose (k / 2)) := by
  have h := @Choose.choose_modEq_choose_mod_mul_choose_div_nat n k 2 ⟨Nat.prime_two⟩
  unfold Nat.ModEq at h
  rw [Nat.odd_iff, Nat.odd_iff, h]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one k with e | e <;> simp [h, e]

private def Separated (n : ℕ) : Prop :=
  ∀ i, ¬ (n.testBit i ∧ n.testBit (i + 1))

private lemma separated_step (n : ℕ) : Separated n ↔
    ¬ (n % 2 = 1 ∧ n / 2 % 2 = 1) ∧ Separated (n / 2) := by
  simp only [Separated, Nat.mod_two_eq_one_iff_testBit_zero, Nat.testBit_div_two]
  exact ⟨fun h => ⟨h 0, fun i => h (i + 1)⟩, fun ⟨h, t⟩ i => i.casesOn h t⟩

/-- Both sides strip a final zero or the pair 01, and reject a final 11. -/
private lemma central (n : ℕ) : Odd ((3*n).choose n) ↔ Separated n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz, Separated]
    rw [digit, separated_step]
    by_cases he : n % 2 = 0
    · rw [show 3*n/2 = 3*(n/2) by omega, ih (n/2) (by omega)]
      simp [he]
    · rw [digit, separated_step (n/2)]
      by_cases hq : n % 4 = 1
      · rw [show 3*n/2/2 = 3*(n/2/2) by omega, ih (n/2/2) (by omega)]
        simp [show n % 2 = 1 by omega, show n / 2 % 2 = 0 by omega,
          show 3*n % 2 = 1 by omega]
      · omega

/-- C(3s-1,s) is twice C(3s-1,s-1) for every positive s. -/
private lemma even_row (k : ℕ) : ¬ Odd ((3*k+2).choose (k+1)) := by
  have h := Nat.choose_succ_right_eq (3*k+2) k
  rw [show 3*k+2-k = 2*(k+1) by omega, ← Nat.mul_assoc] at h
  have e := Nat.eq_of_mul_eq_mul_right (by omega : 0 < k+1) h
  rw [e, Nat.odd_iff]
  omega

end OMA.S_oeis_a000139

open OMA.S_oeis_a000139 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000139.main := by
  intro n
  rw [factorial_parity, digit]
  change _ ↔ n % 2 = 1 ∧ Separated n
  by_cases he : n % 2 = 0
  · omega
  rw [digit, separated_step n]
  by_cases hq : n % 4 = 1
  · rw [show (n+1)/2/2 = n/2/2 by omega, show 3*n/2/2 = 3*(n/2/2) by omega,
      central, separated_step (n/2)]
    simp [show n % 2 = 1 by omega, show n / 2 % 2 = 0 by omega,
      show (n+1) % 2 = 0 by omega, show 3*n/2 % 2 = 1 by omega]
    omega
  · rw [show (n+1)/2/2 = n/4+1 by omega, show 3*n/2/2 = 3*(n/4)+2 by omega]
    simp [even_row, show n % 2 = 1 by omega, show n / 2 % 2 = 1 by omega]
