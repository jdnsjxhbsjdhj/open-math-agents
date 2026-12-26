import OMAStatements.S_mo_273194
import Mathlib

namespace OMA.P_mo_273194

open OMA.S_mo_273194

lemma evalL_add (p q : LaurentPolynomial ℤ) (z : ℂˣ) :
    evalL (p + q) z = evalL p z + evalL q z := by
  unfold evalL
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)

lemma evalL_sub (p q : LaurentPolynomial ℤ) (z : ℂˣ) :
    evalL (p - q) z = evalL p z - evalL q z := by
  have h := evalL_add (p - q) q z
  rw [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

lemma evalL_one (z : ℂˣ) : evalL 1 z = 1 := by
  unfold evalL
  change (AddMonoidAlgebra.single (0 : ℤ) (1 : ℤ)).coeff.sum (fun k c => (c : ℂ) * (z : ℂ) ^ k) = 1
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  simp

lemma evalL_T (n : ℤ) (z : ℂˣ) : evalL (LaurentPolynomial.T n) z = (z : ℂ) ^ n := by
  unfold evalL LaurentPolynomial.T
  rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]
  simp

lemma star_zpow_of_norm_one (w : ℂ) (hw : ‖w‖ = 1) (m : ℤ) :
    star (w ^ m) = w ^ (-m) := by
  have hmul : star w * w = 1 := by
    apply Complex.ext
    · have : ‖w‖ ^ 2 = 1 := by rw [hw]; norm_num
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at this
      simpa [Complex.mul_re] using this
    · simp [Complex.mul_im]; ring
  have hw0 : w ≠ 0 := by intro h0; subst h0; simp at hw
  have hst : star w = w⁻¹ := eq_inv_of_mul_eq_one_left hmul
  rw [Complex.star_def, map_zpow₀, ← Complex.star_def, hst, inv_zpow, zpow_neg]

end OMA.P_mo_273194

open OMA.P_mo_273194 OMA.S_mo_273194 in
theorem OMA.solution : type_of% @OMA.S_mo_273194.main := by
  intro lam kap chi₁ sig₁ chi₂ sig₂ i j r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold zCY
    exact mul_ne_zero (zpow_ne_zero chi₁ lam.ne_zero) (zpow_ne_zero sig₁ kap.ne_zero)
  · unfold zCY
    rw [zpow_add₀ lam.ne_zero, zpow_add₀ kap.ne_zero]; ring
  · unfold zCY
    rw [show chi₁ + chi₂ - 2 = (-2) + chi₁ + chi₂ by omega,
      zpow_add₀ lam.ne_zero, zpow_add₀ lam.ne_zero, zpow_add₀ kap.ne_zero]; ring
  · intro hkap hlam
    unfold zCY
    have hst_r : star ((r : ℂ) ^ chi₁) = (r : ℂ) ^ chi₁ := by
      rw [Complex.star_def, map_zpow₀, Complex.conj_ofReal]
    rw [star_mul, star_zpow_of_norm_one (kap : ℂ) hkap sig₁, hlam, hst_r, mul_comm]
  · refine ⟨by unfold zCY; norm_num, by unfold zCY; norm_num,
      by unfold zCY; norm_num, by unfold zCY; norm_num⟩
  · rw [← add_smul]
    have h0 : (-1 : ℤ) ^ i.natAbs + (-1 : ℤ) ^ (i + 1).natAbs = 0 := by
      cases i with
      | ofNat m =>
        simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast,
          show ((m : ℤ) + 1).natAbs = m + 1 by omega, pow_succ]
        ring
      | negSucc m =>
        simp only [Int.natAbs_negSucc, show (Int.negSucc m + 1).natAbs = m by omega, pow_succ]
        ring
    rw [h0, zero_smul]
  · have hmul : ∀ m n : ℤ, (LaurentPolynomial.T m : LaurentPolynomial ℤ) * LaurentPolynomial.T n =
        LaurentPolynomial.T (m + n) := fun m n => (LaurentPolynomial.T_add m n).symm
    have h0 : (LaurentPolynomial.T 0 : LaurentPolynomial ℤ) = 1 := LaurentPolynomial.T_zero
    simp only [add_mul, mul_add, hmul]
    norm_num [h0]
    ring
  · have hmul : ∀ m n : ℤ, (LaurentPolynomial.T m : LaurentPolynomial ℤ) * LaurentPolynomial.T n =
        LaurentPolynomial.T (m + n) := fun m n => (LaurentPolynomial.T_add m n).symm
    simp only [add_mul, mul_add, mul_sub, hmul]
    norm_num
    ring
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [evalL_add, evalL_T, evalL_T]; norm_num
    · rw [evalL_add, evalL_T, evalL_T]
      simp [zpow_neg_one]
    · rw [evalL_add, evalL_add, evalL_add, evalL_one, evalL_T, evalL_T, evalL_T]; norm_num
    · rw [evalL_sub, evalL_add, evalL_add, evalL_T, evalL_T, evalL_T, evalL_T]; norm_num
