import OMAStatements.S_mo_396279
import Mathlib

namespace OMA_Helpers
open LaurentPolynomial

noncomputable def L (K : Type) [Field K] (m : ℤ) : LaurentPolynomial K →ₗ[K] LaurentPolynomial K :=
  (AddMonoidAlgebra.coeffLinearEquiv K).symm.toLinearMap ∘ₗ
    (Finsupp.lsum K (fun k : ℤ => (-(k : K)) • Finsupp.lsingle (k + m))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

lemma T_co (K : Type) [Field K] (k n : ℤ) :
    (T k : LaurentPolynomial K).coeff n = if k = n then 1 else 0 :=
  Finsupp.single_apply

lemma L_T (K : Type) [Field K] (m k : ℤ) :
    L K m (T k) = (-(k : K)) • T (k + m) := by
  have h : (L K m (T k)).coeff = (-(k : K)) • Finsupp.single (k + m) (1 : K) := by
    change (Finsupp.lsum K (fun k : ℤ => (-(k : K)) • Finsupp.lsingle (k + m)))
      (Finsupp.single k (1 : K)) = _
    rw [Finsupp.lsum_single]
    rfl
  ext n
  rw [h]
  rfl

lemma L_coeff (K : Type) [Field K] (m : ℤ) (f : LaurentPolynomial K) (n : ℤ) :
    (L K m f).coeff n = -(((n - m : ℤ) : K)) * f.coeff (n - m) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]; ring
  | C_mul_T k a =>
    rw [← smul_eq_C_mul, map_smul, L_T]
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, T_co, smul_eq_mul]
    by_cases h : k = n - m
    · subst h; simp; ring
    · have h' : k + m ≠ n := by omega
      simp [h, h']

lemma L_mul (K : Type) [Field K] (m : ℤ) (f g : LaurentPolynomial K) :
    L K m (f * g) = L K m f * g + f * L K m g := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]; ring
  | C_mul_T k a =>
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq => simp only [map_add, mul_add, hp, hq]; ring
    | C_mul_T l b =>
      simp only [← smul_eq_C_mul, map_smul, L_T, smul_mul_assoc, mul_smul_comm, ← T_add]
      rw [show k + m + l = k + l + m by ring, show k + (l + m) = k + l + m by ring]
      simp only [smul_smul, ← add_smul]
      congr 1
      push_cast; ring

lemma L_br (K : Type) [Field K] (m n : ℤ) (f : LaurentPolynomial K) :
    L K m (L K n f) - L K n (L K m f) = ((m - n : ℤ) : K) • L K (m + n) f := by
  ext k
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul, Finsupp.sub_apply, Finsupp.smul_apply, L_coeff, smul_eq_mul]
  rw [show k - n - m = k - (m + n) by ring, show k - m - n = k - (m + n) by ring]
  push_cast; ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_396279.main := by
  intro K _
  refine ⟨L K, L_coeff K, L_T K, L_mul K, L_br K, ?_, ?_⟩
  · intro m hm f
    constructor
    · intro h k hk
      rw [L_coeff, h _ (by omega), mul_zero]
    · intro h k hk
      rw [L_coeff, h _ (by omega), mul_zero]
  · intro f
    refine ⟨?_, ?_, ?_⟩
    · rw [L_br]; norm_num
    · rw [L_br]; norm_num
    · rw [L_br]; norm_num
