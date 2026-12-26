import OMAStatements.S_mo_168358
import Mathlib

namespace OMA_Helpers

open Polynomial

lemma coeff_two_mul {A : Type} [CommRing A] (p q : A[X]) :
    (p * q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  rw [Polynomial.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ]
  ring

lemma pow_coeffs {A : Type} [CommRing A] (x : A) (k : ℕ) :
    ((1 + C x * X : A[X]) ^ k).coeff 0 = 1 ∧
    ((1 + C x * X : A[X]) ^ k).coeff 1 = (k : A) * x ∧
    ((1 + C x * X : A[X]) ^ k).coeff 2 = (Nat.choose k 2 : A) * x ^ 2 := by
  induction k with
  | zero => simp [coeff_one]
  | succ k ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e0 : (1 + C x * X : A[X]).coeff 0 = 1 := by simp
    have e1 : (1 + C x * X : A[X]).coeff 1 = x := by simp [coeff_one]
    have e2 : (1 + C x * X : A[X]).coeff 2 = 0 := by simp [coeff_one, coeff_X]
    refine ⟨?_, ?_, ?_⟩
    · rw [pow_succ, mul_coeff_zero, h0, e0, one_mul]
    · rw [pow_succ, mul_coeff_one, h0, h1, e0, e1]
      push_cast
      ring
    · rw [pow_succ, coeff_two_mul, h0, h1, h2, e0, e1, e2, Nat.choose_succ_succ' k 1,
        Nat.choose_one_right]
      push_cast
      ring

lemma cast_even {A : Type} [CommRing A] [CharP A 2] {n : ℕ} (h : n % 2 = 0) : (n : A) = 0 :=
  (CharP.cast_eq_zero_iff A 2 n).2 (Nat.dvd_of_mod_eq_zero h)

lemma cast_odd {A : Type} [CommRing A] [CharP A 2] {n : ℕ} (h : n % 2 = 1) : (n : A) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
  rw [Nat.cast_add, cast_even (by omega : (2 * m) % 2 = 0)]
  simp

lemma key {A : Type} [CommRing A] [CharP A 2] (w1 w2 x : A) (k : ℕ) :
    OMA.S_mo_168358.SmithNormal A w1 w2 x k ↔
      w1 = (k : A) * x ∧ w2 = (Nat.choose (k + 1) 2 : A) * x ^ 2 := by
  obtain ⟨h0, h1, h2⟩ := pow_coeffs x k
  have e0 : (1 + C w1 * X + C w2 * X ^ 2 : A[X]).coeff 0 = 1 := by simp
  have e1 : (1 + C w1 * X + C w2 * X ^ 2 : A[X]).coeff 1 = w1 := by
    simp [coeff_one, coeff_X_pow]
  have e2 : (1 + C w1 * X + C w2 * X ^ 2 : A[X]).coeff 2 = w2 := by
    simp [coeff_one, coeff_X]
  have t : (2 : A) = 0 := CharTwo.two_eq_zero
  have hk : (k : A) * k = k := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [cast_even h, zero_mul]
    · rw [cast_odd h, one_mul]
  unfold OMA.S_mo_168358.SmithNormal
  rw [mul_coeff_one, coeff_two_mul, h0, h1, h2, e0, e1, e2, Nat.choose_succ_succ' k 1,
    Nat.choose_one_right]
  push_cast
  constructor
  · rintro ⟨a, b⟩
    have a' : w1 = (k : A) * x := by linear_combination a - (k : A) * x * t
    refine ⟨a', ?_⟩
    subst a'
    linear_combination b - x ^ 2 * hk - ((k : A) + (Nat.choose k 2 : A)) * x ^ 2 * t
  · rintro ⟨rfl, rfl⟩
    constructor
    · linear_combination (k : A) * x * t
    · linear_combination x ^ 2 * hk + ((k : A) + (Nat.choose k 2 : A)) * x ^ 2 * t

lemma choose_eq (n m : ℕ) (h : (n + 1) * n = m * 2) : Nat.choose (n + 1) 2 = m := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel, h, Nat.mul_div_cancel _ (by norm_num)]

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_168358.main := by
  intro A _ _ w1 w2 x
  refine ⟨key w1 w2 x, fun j => ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [key, choose_eq (4 * j + 1) (2 * (4 * j * j + 3 * j) + 1) (by ring),
      cast_odd (by omega : (4 * j + 1) % 2 = 1), cast_odd (by omega), one_mul, one_mul]
  · rw [key, choose_eq (4 * j + 2) (2 * (4 * j * j + 5 * j + 1) + 1) (by ring),
      cast_even (by omega : (4 * j + 2) % 2 = 0), cast_odd (by omega), zero_mul, one_mul]
  · rw [key, choose_eq (4 * j + 3) (2 * (4 * j * j + 7 * j + 3)) (by ring),
      cast_odd (by omega : (4 * j + 3) % 2 = 1), cast_even (by omega), zero_mul, one_mul]
  · rw [key, choose_eq (4 * j + 4) (2 * (4 * j * j + 9 * j + 5)) (by ring),
      cast_even (by omega : (4 * j + 4) % 2 = 0), cast_even (by omega), zero_mul, zero_mul]
