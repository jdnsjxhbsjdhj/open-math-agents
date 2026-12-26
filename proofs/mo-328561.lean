import OMAStatements.S_mo_328561
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_328561

lemma fact_add (n m : ℕ) :
    ((Nat.factorial (n + m) : ℕ) : ℚ) =
      (Nat.factorial n : ℚ) * ∏ j ∈ Finset.range m, ((n : ℚ) + j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ← ih, ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    ring

lemma gauss (m k : ℕ) (hm : 0 < m) :
    (m : ℚ) ^ (m * k) * (∏ j ∈ Finset.range m, pochQ (((j : ℚ) + 1) / (m : ℚ)) k) =
        (Nat.factorial (m * k) : ℚ) := by
  have hm' : (m : ℚ) ≠ 0 := by positivity
  induction k with
  | zero => simp [pochQ]
  | succ k ih =>
    have h : ∏ j ∈ Finset.range m, (((m * k : ℕ) : ℚ) + j + 1) =
        (m : ℚ) ^ m * ∏ j ∈ Finset.range m, (((j : ℚ) + 1) / (m : ℚ) + k) := by
      have h2 : (m : ℚ) ^ m = ∏ _j ∈ Finset.range m, (m : ℚ) := by simp
      rw [h2, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      push_cast
      field_simp
      ring
    rw [Nat.mul_succ, fact_add, h, ← ih]
    simp only [pochQ, Finset.prod_mul_distrib]
    ring

lemma pos (a : ℚ) (ha : 0 < a) (k : ℕ) : 0 < pochQ a k := by
  induction k with
  | zero => simp [pochQ]
  | succ k ih => simp only [pochQ]; positivity

lemma g1 (k : ℕ) : (Nat.factorial k : ℚ) = pochQ 1 k := by
  have h := gauss 1 k (by norm_num)
  norm_num at h
  exact h.symm

lemma g2 (k : ℕ) : (Nat.factorial (2 * k) : ℚ) =
    (2 ^ k) ^ 2 * (pochQ (1 / 2) k * pochQ 1 k) := by
  have h := gauss 2 k (by norm_num)
  norm_num [Finset.prod_range_succ] at h
  rw [← h, ← pow_mul, mul_comm k 2]

lemma g3 (k : ℕ) : (Nat.factorial (3 * k) : ℚ) =
    (3 ^ k) ^ 3 * (pochQ (1 / 3) k * pochQ (2 / 3) k * pochQ 1 k) := by
  have h := gauss 3 k (by norm_num)
  norm_num [Finset.prod_range_succ] at h
  rw [← h, ← pow_mul, mul_comm k 3]

lemma g4 (k : ℕ) : (Nat.factorial (4 * k) : ℚ) =
    (2 ^ k) ^ 8 * (pochQ (1 / 4) k * pochQ (1 / 2) k * pochQ (3 / 4) k * pochQ 1 k) := by
  have h := gauss 4 k (by norm_num)
  norm_num [Finset.prod_range_succ] at h
  have e : (4 : ℚ) ^ (4 * k) = (2 ^ k) ^ 8 := by
    rw [← pow_mul, show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1; ring
  rw [← h, e]

lemma g6 (k : ℕ) : (Nat.factorial (6 * k) : ℚ) =
    (2 ^ k) ^ 6 * (3 ^ k) ^ 6 * (pochQ (1 / 6) k * pochQ (1 / 3) k * pochQ (1 / 2) k *
      pochQ (2 / 3) k * pochQ (5 / 6) k * pochQ 1 k) := by
  have h := gauss 6 k (by norm_num)
  norm_num [Finset.prod_range_succ] at h
  have e : (6 : ℚ) ^ (6 * k) = (2 ^ k) ^ 6 * (3 ^ k) ^ 6 := by
    rw [← mul_pow, ← mul_pow, ← pow_mul, mul_comm k 6]
    norm_num
  rw [← h, e]

lemma partA (k : ℕ) : coeffA k =
        ((Nat.factorial (6 * k) * Nat.factorial (4 * k) : ℕ) : ℚ) /
          ((Nat.factorial k ^ 4 * Nat.factorial (2 * k) ^ 3 : ℕ) : ℚ) *
          (1 / ((2 : ℚ) ^ (6 * k) * (3 : ℚ) ^ (12 * k))) := by
  have e : (4 / 729 : ℚ) ^ k = (2 ^ k) ^ 2 / (3 ^ k) ^ 6 := by
    rw [← pow_mul, ← pow_mul, mul_comm k 2, mul_comm k 6, pow_mul, pow_mul, ← div_pow]
    norm_num
  have e2 : (2 : ℚ) ^ (6 * k) = (2 ^ k) ^ 6 := by rw [← pow_mul, mul_comm]
  have e3 : (3 : ℚ) ^ (12 * k) = (3 ^ k) ^ 12 := by rw [← pow_mul, mul_comm]
  unfold coeffA
  push_cast
  rw [g6, g4, g2, g1, e, e2, e3]
  have p1 := (pos 1 (by norm_num) k).ne'
  have p2 := (pos (1 / 2) (by norm_num) k).ne'
  have x0 : (2 : ℚ) ^ k ≠ 0 := by positivity
  have y0 : (3 : ℚ) ^ k ≠ 0 := by positivity
  generalize (2 : ℚ) ^ k = x at *
  generalize (3 : ℚ) ^ k = y at *
  generalize pochQ 1 k = a at *
  generalize pochQ (1 / 2) k = b at *
  field_simp

lemma partB (k : ℕ) : coeffB k =
        ((-1 : ℚ) ^ k * ((Nat.factorial (3 * k) ^ 3 * Nat.factorial (2 * k) ^ 2 : ℕ) : ℚ)) /
          ((Nat.factorial (6 * k) * Nat.factorial k ^ 7 : ℕ) : ℚ) *
          (1 / (3 : ℚ) ^ (3 * k)) := by
  have e : (-1 / 4 : ℚ) ^ k = (-1) ^ k / (2 ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, ← div_pow]
    norm_num
  have e3 : (3 : ℚ) ^ (3 * k) = (3 ^ k) ^ 3 := by rw [← pow_mul, mul_comm]
  unfold coeffB
  push_cast
  rw [g6, g3, g2, g1, e, e3]
  have p1 := (pos 1 (by norm_num) k).ne'
  have p2 := (pos (1 / 2) (by norm_num) k).ne'
  have p3 := (pos (1 / 3) (by norm_num) k).ne'
  have p4 := (pos (2 / 3) (by norm_num) k).ne'
  have p5 := (pos (1 / 6) (by norm_num) k).ne'
  have p6 := (pos (5 / 6) (by norm_num) k).ne'
  have x0 : (2 : ℚ) ^ k ≠ 0 := by positivity
  have y0 : (3 : ℚ) ^ k ≠ 0 := by positivity
  generalize (2 : ℚ) ^ k = x at *
  generalize (3 : ℚ) ^ k = y at *
  generalize pochQ 1 k = a at *
  generalize pochQ (1 / 2) k = b at *
  generalize pochQ (1 / 3) k = c at *
  generalize pochQ (2 / 3) k = d at *
  generalize pochQ (1 / 6) k = f at *
  generalize pochQ (5 / 6) k = g at *
  field_simp

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_328561.main := by
  refine ⟨OMA_Helpers.gauss, OMA_Helpers.partA, OMA_Helpers.partB, ?_⟩
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  norm_num
