import OMAStatements.S_oeis_a180319

/-!
OEIS A180319, https://oeis.org/A180319. Sequence by Graziano Aglietti.
Formulas by Colin Barker. Statement by @xor2k (#13967).
Shorter proof by @science-prince, based on the first merged proof by
@bry789123-star (#37337). See also @xor2k's proof (#22920, #187555).
Left to Solve contributors, Apache-2.0.
-/

open Finset OMA.S_oeis_a180319 PowerSeries

private def jump (k x y : ℕ) : ℕ := if ((x : ℤ) - y).natAbs = k then 1 else 0

-- Reverse the endpoints to count both directions by the same initial segment.
private lemma axis (m k : ℕ) (hk : 0 < k) :
    (∑ x ∈ range m, ∑ y ∈ range m, jump k x y) = 2 * (m - k) := by
  have h (x y : ℕ) : jump k x y =
      (if x + k = y then 1 else 0) + (if y + k = x then 1 else 0) := by
    unfold jump
    split_ifs <;> omega
  have s : (range m).filter (fun x => x + k < m) = range (m - k) := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  simp only [h, sum_add_distrib, two_mul]
  conv_lhs => rhs; rw [sum_comm]
  simp only [sum_ite_eq, mem_range]
  simp [sum_boole, s]

private lemma moves (n : ℕ) : a n =
    2 * (n - 1) * (2 * (2 * n - 2)) + 2 * (n - 2) * (2 * (2 * n - 1)) := by
  have splitMove (x y z w : ℕ) :
      (if (((x : ℤ) - z).natAbs = 1 ∧ ((y : ℤ) - w).natAbs = 2) ∨
          (((x : ℤ) - z).natAbs = 2 ∧ ((y : ℤ) - w).natAbs = 1) then 1 else 0) =
        jump 1 x z * jump 2 y w + jump 2 x z * jump 1 y w := by
    unfold jump
    split_ifs <;> omega
  simp (disch := decide) only [a, board, card_filter, sum_product, splitMove,
    sum_add_distrib, ← mul_sum, ← sum_mul, axis]

theorem OMA.solution : type_of% @OMA.S_oeis_a180319.main := by
  have closed (n : ℕ) (hn : 1 < n) : (a n : ℤ) = 4 * (4 - 9 * n + 4 * n ^ 2) := by
    rw [moves]
    simp (disch := omega) only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub, Nat.cast_one, Nat.cast_ofNat]
    ring
  have recur (n : ℕ) (hn : 4 < n) :
      (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
    simp (disch := omega) only [closed, Nat.cast_sub, Nat.cast_one, Nat.cast_ofNat]
    ring
  refine ⟨closed, recur, ?_⟩
  ext k
  rw [show ((1 - X) ^ 3 : PowerSeries ℚ) =
      1 - 3 • X ^ 1 + 3 • X ^ 2 - X ^ 3 by ring,
    show (4 * X ^ 2 * (2 + 7 * X - X ^ 2) : PowerSeries ℚ) =
      8 • X ^ 2 + 28 • X ^ 3 - 4 • X ^ 4 by ring]
  simp only [mul_add, mul_sub, mul_one, mul_smul_comm, map_add, map_sub, map_nsmul,
    coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  by_cases hk : k < 5
  · interval_cases k <;> norm_num [moves]
  · have r : (a k : ℚ) = 3 * a (k - 1) - 3 * a (k - 2) + a (k - 3) := by
      exact_mod_cast recur k (by omega)
    simp (disch := omega) only [if_pos, if_neg, nsmul_eq_mul, Nat.cast_ofNat]
    linarith
