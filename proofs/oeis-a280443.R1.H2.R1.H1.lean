import OMAReductions.R_oeis_a280443_R1_H2_R1
import Mathlib

open Polynomial

private noncomputable def Q11 : Polynomial (ZMod 11) :=
  ∏ j ∈ (Finset.range 5).filter (fun j => j % 2 = 1),
    (1 + C (((2 * j + 1 : ℕ) : ZMod 11) ^ 2) * X) ^ 2

private lemma Q11_eq : Q11 = 1 + C 6 * X + C 6 * X ^ 3 + X ^ 4 := by
  have hf : (Finset.range 5).filter (fun j => j % 2 = 1) = {1, 3} := by decide
  unfold Q11
  rw [hf, Finset.prod_pair (by decide : (1 : ℕ) ≠ 3)]
  have c1 : (((2 * 1 + 1 : ℕ) : ZMod 11) ^ 2) = 9 := by decide
  have c3 : (((2 * 3 + 1 : ℕ) : ZMod 11) ^ 2) = 5 := by decide
  rw [c1, c3]
  have h1 : (1 + C (9 : ZMod 11) * X) ^ 2 = 1 + C 7 * X + C 4 * X ^ 2 := by
    calc
      (1 + C (9 : ZMod 11) * X) ^ 2
        = 1 + (C 9 + C 9) * X + (C 9 * C 9) * X ^ 2 := by ring
      _ = 1 + C (9 + 9) * X + C (9 * 9) * X ^ 2 := by rw [← C_add, ← C_mul]
      _ = 1 + C 7 * X + C 4 * X ^ 2 := by
          rw [show (9 + 9 : ZMod 11) = 7 by decide, show (9 * 9 : ZMod 11) = 4 by decide]
  have h2 : (1 + C (5 : ZMod 11) * X) ^ 2 = 1 + C 10 * X + C 3 * X ^ 2 := by
    calc
      (1 + C (5 : ZMod 11) * X) ^ 2
        = 1 + (C 5 + C 5) * X + (C 5 * C 5) * X ^ 2 := by ring
      _ = 1 + C (5 + 5) * X + C (5 * 5) * X ^ 2 := by rw [← C_add, ← C_mul]
      _ = 1 + C 10 * X + C 3 * X ^ 2 := by
          rw [show (5 + 5 : ZMod 11) = 10 by decide, show (5 * 5 : ZMod 11) = 3 by decide]
  rw [h1, h2]
  calc
    (1 + C (7 : ZMod 11) * X + C 4 * X ^ 2) * (1 + C 10 * X + C 3 * X ^ 2)
      = 1 + (C 7 + C 10) * X + (C 3 + C 7 * C 10 + C 4) * X ^ 2 +
        (C 7 * C 3 + C 4 * C 10) * X ^ 3 + (C 4 * C 3) * X ^ 4 := by ring
    _ = 1 + C (7 + 10) * X + C (3 + 7 * 10 + 4) * X ^ 2 +
        C (7 * 3 + 4 * 10) * X ^ 3 + C (4 * 3) * X ^ 4 := by
        simp only [← C_mul, ← C_add]
    _ = 1 + C 6 * X + C 6 * X ^ 3 + X ^ 4 := by
        rw [show (7 + 10 : ZMod 11) = 6 by decide,
            show (3 + 7 * 10 + 4 : ZMod 11) = 0 by decide,
            show (7 * 3 + 4 * 10 : ZMod 11) = 6 by decide,
            show (4 * 3 : ZMod 11) = 1 by decide, C_0, C_1]
        ring

private lemma Q11_coeff_zero {m : ℕ} (hm : m % 5 = 2) : Q11.coeff m = 0 := by
  rw [Q11_eq]
  rw [coeff_add, coeff_add, coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_C_mul,
    coeff_X_pow, coeff_X_pow]
  rw [if_neg (by omega : m ≠ 0), if_neg (by omega : ¬ 1 = m),
      if_neg (by omega : m ≠ 3), if_neg (by omega : m ≠ 4)]
  simp

private noncomputable def Q17 : Polynomial (ZMod 17) :=
  ∏ j ∈ (Finset.range 8).filter (fun j => j % 2 = 1),
    (1 + C (((2 * j + 1 : ℕ) : ZMod 17) ^ 2) * X) ^ 2

private lemma Q17_eq :
    Q17 = 1 + C 9 * X + C 12 * X ^ 2 + C 14 * X ^ 3 + C 13 * X ^ 4 +
      C 16 * X ^ 6 + C 16 * X ^ 7 + C 13 * X ^ 8 := by
  have hf : (Finset.range 8).filter (fun j => j % 2 = 1) = {1, 3, 5, 7} := by decide
  unfold Q17
  rw [hf]
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({3, 5, 7} : Finset ℕ)),
    Finset.prod_insert (by decide : (3 : ℕ) ∉ ({5, 7} : Finset ℕ)),
    Finset.prod_pair (by decide : (5 : ℕ) ≠ 7)]
  have c1 : (((2 * 1 + 1 : ℕ) : ZMod 17) ^ 2) = 9 := by decide
  have c3 : (((2 * 3 + 1 : ℕ) : ZMod 17) ^ 2) = 15 := by decide
  have c5 : (((2 * 5 + 1 : ℕ) : ZMod 17) ^ 2) = 2 := by decide
  have c7 : (((2 * 7 + 1 : ℕ) : ZMod 17) ^ 2) = 4 := by decide
  rw [c1, c3, c5, c7]
  have sq_c (a b c : ZMod 17) (hb : a + a = b) (hc : a * a = c) :
      (1 + C a * X) ^ 2 = 1 + C b * X + C c * X ^ 2 := by
    calc (1 + C a * X) ^ 2 = 1 + (C a + C a) * X + (C a * C a) * X ^ 2 := by ring
      _ = 1 + C (a + a) * X + C (a * a) * X ^ 2 := by rw [← C_add, ← C_mul]
      _ = _ := by rw [hb, hc]
  rw [sq_c 9 1 13 (by decide) (by decide),
      sq_c 15 13 4 (by decide) (by decide),
      sq_c 2 4 4 (by decide) (by decide),
      sq_c 4 8 16 (by decide) (by decide)]
  have pA : (1 + C (1 : ZMod 17) * X + C 13 * X ^ 2) *
      (1 + C 13 * X + C 4 * X ^ 2) =
      1 + C 14 * X + C 13 * X ^ 2 + C 3 * X ^ 3 + C 1 * X ^ 4 := by
    calc
      (1 + C (1 : ZMod 17) * X + C 13 * X ^ 2) * (1 + C 13 * X + C 4 * X ^ 2)
        = 1 + (C (1 : ZMod 17) + C 13) * X + (C 4 + C 1 * C 13 + C 13) * X ^ 2 +
          (C 1 * C 4 + C 13 * C 13) * X ^ 3 + (C 13 * C 4) * X ^ 4 := by ring
      _ = 1 + C ((1 : ZMod 17) + 13) * X + C (4 + 1 * 13 + 13) * X ^ 2 +
          C (1 * 4 + 13 * 13) * X ^ 3 + C (13 * 4) * X ^ 4 := by simp only [← C_mul, ← C_add]
      _ = 1 + C 14 * X + C 13 * X ^ 2 + C 3 * X ^ 3 + C 1 * X ^ 4 := by
          rw [show (1 + 13 : ZMod 17) = 14 by decide,
              show (4 + 1 * 13 + 13 : ZMod 17) = 13 by decide,
              show (1 * 4 + 13 * 13 : ZMod 17) = 3 by decide,
              show (13 * 4 : ZMod 17) = 1 by decide]
  have pB : (1 + C (4 : ZMod 17) * X + C 4 * X ^ 2) *
      (1 + C 8 * X + C 16 * X ^ 2) =
      1 + C 12 * X + C 1 * X ^ 2 + C 11 * X ^ 3 + C 13 * X ^ 4 := by
    calc
      (1 + C (4 : ZMod 17) * X + C 4 * X ^ 2) * (1 + C 8 * X + C 16 * X ^ 2)
        = 1 + (C (4 : ZMod 17) + C 8) * X + (C 16 + C 4 * C 8 + C 4) * X ^ 2 +
          (C 4 * C 16 + C 4 * C 8) * X ^ 3 + (C 4 * C 16) * X ^ 4 := by ring
      _ = 1 + C ((4 : ZMod 17) + 8) * X + C (16 + 4 * 8 + 4) * X ^ 2 +
          C (4 * 16 + 4 * 8) * X ^ 3 + C (4 * 16) * X ^ 4 := by simp only [← C_mul, ← C_add]
      _ = 1 + C 12 * X + C 1 * X ^ 2 + C 11 * X ^ 3 + C 13 * X ^ 4 := by
          rw [show (4 + 8 : ZMod 17) = 12 by decide,
              show (16 + 4 * 8 + 4 : ZMod 17) = 1 by decide,
              show (4 * 16 + 4 * 8 : ZMod 17) = 11 by decide,
              show (4 * 16 : ZMod 17) = 13 by decide]
  rw [← mul_assoc, pA, pB]
  calc
    (1 + C (14 : ZMod 17) * X + C 13 * X ^ 2 + C 3 * X ^ 3 + C 1 * X ^ 4) *
        (1 + C 12 * X + C 1 * X ^ 2 + C 11 * X ^ 3 + C 13 * X ^ 4)
      = 1 + (C 14 + C 12) * X + (C 1 + C 14 * C 12 + C 13) * X ^ 2 +
        (C 11 + C 14 * C 1 + C 13 * C 12 + C 3) * X ^ 3 +
        (C 13 + C 14 * C 11 + C 13 * C 1 + C 3 * C 12 + C 1) * X ^ 4 +
        (C 14 * C 13 + C 13 * C 11 + C 3 * C 1 + C 1 * C 12) * X ^ 5 +
        (C 13 * C 13 + C 3 * C 11 + C 1 * C 1) * X ^ 6 +
        (C 3 * C 13 + C 1 * C 11) * X ^ 7 +
        (C 1 * C 13) * X ^ 8 := by ring
    _ = 1 + C (14 + 12) * X + C (1 + 14 * 12 + 13) * X ^ 2 +
        C (11 + 14 * 1 + 13 * 12 + 3) * X ^ 3 +
        C (13 + 14 * 11 + 13 * 1 + 3 * 12 + 1) * X ^ 4 +
        C (14 * 13 + 13 * 11 + 3 * 1 + 1 * 12) * X ^ 5 +
        C (13 * 13 + 3 * 11 + 1 * 1) * X ^ 6 +
        C (3 * 13 + 1 * 11) * X ^ 7 +
        C (1 * 13) * X ^ 8 := by simp only [← C_mul, ← C_add]
    _ = 1 + C 9 * X + C 12 * X ^ 2 + C 14 * X ^ 3 + C 13 * X ^ 4 +
        C 16 * X ^ 6 + C 16 * X ^ 7 + C 13 * X ^ 8 := by
        rw [show (14 + 12 : ZMod 17) = 9 by decide,
            show (1 + 14 * 12 + 13 : ZMod 17) = 12 by decide,
            show (11 + 14 * 1 + 13 * 12 + 3 : ZMod 17) = 14 by decide,
            show (13 + 14 * 11 + 13 * 1 + 3 * 12 + 1 : ZMod 17) = 13 by decide,
            show (14 * 13 + 13 * 11 + 3 * 1 + 1 * 12 : ZMod 17) = 0 by decide,
            show (13 * 13 + 3 * 11 + 1 * 1 : ZMod 17) = 16 by decide,
            show (3 * 13 + 1 * 11 : ZMod 17) = 16 by decide,
            show (1 * 13 : ZMod 17) = 13 by decide, C_0]
        ring

private lemma Q17_coeff_zero {m : ℕ} (hm : m % 8 = 5) : Q17.coeff m = 0 := by
  rw [Q17_eq]
  simp only [coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X_pow]
  rw [if_neg (by omega : m ≠ 0), if_neg (by omega : ¬ 1 = m),
      if_neg (by omega : m ≠ 2), if_neg (by omega : m ≠ 3),
      if_neg (by omega : m ≠ 4), if_neg (by omega : m ≠ 6),
      if_neg (by omega : m ≠ 7), if_neg (by omega : m ≠ 8)]
  simp

theorem OMA.solution : OMA.R_oeis_a280443_R1_H2_R1.H1 := by
  intro n hn hres
  rcases hres with h5 | h8
  · refine ⟨11, by decide, by decide, by omega, ?_⟩
    dsimp only []
    change (∑ i ∈ Finset.range (n / 5 + 1), ((-1 : ZMod 11) ^ 5) ^ i * Q11.coeff (n - i * 5)) = 0
    apply Finset.sum_eq_zero
    intro i hi
    have hi_le : i ≤ n / 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hm : (n - i * 5) % 5 = 2 := by
      have hmul : i * 5 ≤ n := by
        have := Nat.div_mul_le_self n 5
        omega
      omega
    rw [Q11_coeff_zero hm, mul_zero]
  · refine ⟨17, by decide, by decide, by omega, ?_⟩
    dsimp only []
    change (∑ i ∈ Finset.range (n / 8 + 1), ((-1 : ZMod 17) ^ 8) ^ i * Q17.coeff (n - i * 8)) = 0
    apply Finset.sum_eq_zero
    intro i hi
    have hi_le : i ≤ n / 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hm : (n - i * 8) % 8 = 5 := by
      have hmul : i * 8 ≤ n := by
        have := Nat.div_mul_le_self n 8
        omega
      omega
    rw [Q17_coeff_zero hm, mul_zero]
