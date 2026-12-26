import OMAReductions.R_arxiv_2603_17434_R1_H2_R1_H2_R2

-- Step arxiv-2603.17434.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction arxiv-2603.17434.R1.H2.R1.H2.R2
-- Credit: @huurou
-- Reduction and monotonicity argument: @bigdegenenergy (PR #374200).
-- Source of the recurrence and its invariant: Cherukupally, arXiv:2603.17434, §2.

open Polynomial Polynomial.Chebyshev

private noncomputable def sequenceValue (a : ℤ) (n : ℕ) : ℤ :=
  (S ℤ (n : ℤ)).eval a

private theorem sequence_zero (a : ℤ) : sequenceValue a 0 = 1 := by
  simp [sequenceValue]

private theorem sequence_one (a : ℤ) : sequenceValue a 1 = a := by
  simp [sequenceValue]

private theorem sequence_two (a : ℤ) : sequenceValue a 2 = a ^ 2 - 1 := by
  simp [sequenceValue, S_two]

private theorem sequence_step (a : ℤ) (n : ℕ) :
    sequenceValue a (n + 2) = a * sequenceValue a (n + 1) - sequenceValue a n := by
  simp [sequenceValue, Nat.cast_add, S_add_two]

private theorem positive_and_increasing {a : ℤ} (ha : 3 ≤ a) (n : ℕ) :
    0 < sequenceValue a n ∧ sequenceValue a n < sequenceValue a (n + 1) := by
  induction n with
  | zero => simp [sequence_zero, sequence_one]; omega
  | succ n ih =>
    change 0 < sequenceValue a (n + 1) ∧ sequenceValue a (n + 1) < sequenceValue a (n + 2)
    rw [sequence_step]
    have hpos := ih.1.trans ih.2
    have hprod := mul_nonneg (show 0 ≤ a - 2 by omega) hpos.le
    exact ⟨hpos, by nlinarith only [ih.2, hprod]⟩

private theorem sequence_invariant (a : ℤ) (n : ℕ) :
    sequenceValue a n ^ 2 + sequenceValue a (n + 1) ^ 2 -
      a * sequenceValue a n * sequenceValue a (n + 1) = 1 := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, sequence_zero, sequence_one]
    ring
  | succ n ih =>
    change sequenceValue a (n + 1) ^ 2 + sequenceValue a (n + 2) ^ 2 -
      a * sequenceValue a (n + 1) * sequenceValue a (n + 2) = 1
    rw [sequence_step]
    linear_combination ih

theorem OMA.solution : OMA.R_arxiv_2603_17434_R1_H2_R1_H2_R2.H1 := by
  intro a b i j ha hab _ hj hshared hcollision
  change ∃ d : ℤ, 0 ≤ d ∧ d ^ 2 = ((a : ℤ) ^ 2 - 4) * ((b : ℤ) ^ 2 - 4) at hshared
  change sequenceValue a i = sequenceValue b j at hcollision
  obtain ⟨d, _, hd⟩ := hshared
  let A : ℤ := (a : ℤ) ^ 2 - 4
  let B : ℤ := (b : ℤ) ^ 2 - 4
  let z := sequenceValue b j
  let x := 2 * sequenceValue a (i + 1) - (a : ℤ) * z
  let y := 2 * sequenceValue b (j + 1) - (b : ℤ) * z
  let N := A * B * z ^ 2 + 2 * (A + B)
  let M := |d * x * y|
  change d ^ 2 = A * B at hd
  have haInt : (3 : ℤ) ≤ a := by exact_mod_cast ha
  have habInt : (a : ℤ) < b := by exact_mod_cast hab
  have hA : 5 ≤ A := by
    dsimp [A]
    nlinarith only [haInt, sq_nonneg ((a : ℤ) - 3)]
  have hAB : A < B := by
    dsimp [A, B]
    have hprod := mul_pos (sub_pos.mpr habInt) (show (0 : ℤ) < b + a by omega)
    nlinarith only [hprod]
  have hbInt : (3 : ℤ) ≤ b := by omega
  have hmono : Monotone (sequenceValue b) :=
    (strictMono_nat_of_lt_succ fun n => (positive_and_increasing hbInt n).2).monotone
  have hBz : B < z := by
    have h := hmono hj
    rw [sequence_two] at h
    change (b : ℤ) ^ 2 - 4 < sequenceValue b j
    omega
  have hx : x ^ 2 = A * z ^ 2 + 4 := by
    have h := sequence_invariant a i
    rw [hcollision] at h
    dsimp [x, A, z]
    linear_combination 4 * h
  have hy : y ^ 2 = B * z ^ 2 + 4 := by
    have h := sequence_invariant b j
    dsimp [y, B, z]
    linear_combination 4 * h
  have hgap : N ^ 2 - M ^ 2 = 4 * (B - A) ^ 2 := by
    have hM : M ^ 2 = d ^ 2 * x ^ 2 * y ^ 2 := by
      dsimp [M]
      rw [sq_abs, mul_pow, mul_pow]
    rw [hM, hd, hx, hy]
    dsimp [N]
    ring
  have hpos : 0 < 4 * (B - A) ^ 2 :=
    mul_pos (by norm_num) (pow_pos (sub_pos.mpr hAB) 2)
  have hlt : 4 * (B - A) ^ 2 < N := by
    have hsq : (B - A) ^ 2 < z ^ 2 := by
      have hprod := mul_pos (show 0 < z - (B - A) by omega) (show 0 < z + (B - A) by omega)
      nlinarith only [hprod]
    have hmul : 4 ≤ A * B := by
      have h := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ B by omega) (show 0 ≤ A by omega)
      linarith only [h, hA]
    calc
      _ < 4 * z ^ 2 := mul_lt_mul_of_pos_left hsq (by norm_num)
      _ ≤ A * B * z ^ 2 := mul_le_mul_of_nonneg_right hmul (sq_nonneg z)
      _ ≤ N := by dsimp [N]; linarith only [hA, hAB]
  have hN : 0 < N := hpos.trans hlt
  have hM : 0 ≤ M := abs_nonneg _
  have hMN : M < N := by
    by_contra! h
    have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ M + N by omega)
    nlinarith only [hprod, hgap, hpos]
  have hprod := mul_le_mul (show (1 : ℤ) ≤ N - M by omega)
    (show N ≤ N + M by omega) hN.le (show 0 ≤ N - M by omega)
  nlinarith only [hprod, hgap, hlt]
