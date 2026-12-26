import OMAReductions.R_mo_373281_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_373281_R1_H3_R1_H2_R1_H1

open scoped ContDiff Manifold Matrix Topology
open OMA.S_mo_373281
open OMA.R_mo_373281_R1 (realManifold)

private abbrev C3 := ComplexCoordinates 3
private abbrev E6 := EuclideanSpace ℝ (Fin 6)

private noncomputable def b3 : Module.Basis (Fin 3) ℂ C3 := Pi.basisFun ℂ (Fin 3)

/-! Section 1: Elementary 3x3 Hermitian positive-definite matrices and normalized Cholesky. -/

private def IsHermPosDef (H : Matrix (Fin 3) (Fin 3) ℂ) : Prop :=
  H.conjTranspose = H ∧
  ∀ v : C3, v ≠ 0 → 0 < (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * H i j * v j).re

private lemma herm_diag_im_zero {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.conjTranspose = H)
    (i : Fin 3) : (H i i).im = 0 := by
  have h := congrFun (congrFun hH i) i
  simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
  have him := congrArg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

private lemma herm_diag_eq_re {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.conjTranspose = H)
    (i : Fin 3) : H i i = ((H i i).re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using herm_diag_im_zero hH i

private lemma herm_off_diag {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.conjTranspose = H)
    (i j : Fin 3) : H j i = star (H i j) := by
  have h := congrFun (congrFun hH j) i
  simpa [Matrix.conjTranspose_apply] using h.symm

private noncomputable def cholR00 (H : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  Real.sqrt (H 0 0).re

private noncomputable def cholR01 (H : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  H 0 1 / (cholR00 H : ℂ)

private noncomputable def cholR02 (H : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  H 0 2 / (cholR00 H : ℂ)

private noncomputable def cholS11 (H : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  (H 1 1).re - Complex.normSq (cholR01 H)

private noncomputable def cholR11 (H : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  Real.sqrt (cholS11 H)

private noncomputable def cholR12 (H : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  (H 1 2 - star (cholR01 H) * cholR02 H) / (cholR11 H : ℂ)

private noncomputable def cholS22 (H : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  (H 2 2).re - Complex.normSq (cholR02 H) - Complex.normSq (cholR12 H)

private noncomputable def cholR22 (H : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  Real.sqrt (cholS22 H)

private noncomputable def cholRaw (H : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(cholR00 H : ℂ), cholR01 H, cholR02 H;
     0, (cholR11 H : ℂ), cholR12 H;
     0, 0, (cholR22 H : ℂ)]

private noncomputable def cholDet (H : Matrix (Fin 3) (Fin 3) ℂ) : ℝ :=
  cholR00 H * cholR11 H * cholR22 H

private noncomputable def cholNorm (H : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (((cholDet H) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) • cholRaw H

private lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj]

private lemma herm_quad_pos_r00 {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : IsHermPosDef H) :
    0 < (H 0 0).re ∧ 0 < cholR00 H := by
  have hv : (![1, 0, 0] : C3) ≠ 0 := by
    intro h
    have := congrFun h 0
    simp at this
  have hpos := hH.2 ![1, 0, 0] hv
  simp [Fin.sum_univ_three] at hpos
  exact ⟨hpos, Real.sqrt_pos.mpr hpos⟩

private lemma herm_quad_pos_s11 {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : IsHermPosDef H) :
    0 < cholS11 H ∧ 0 < cholR11 H := by
  have ⟨h00pos, hr00pos⟩ := herm_quad_pos_r00 hH
  have hr00ne : (cholR00 H : ℂ) ≠ 0 := by exact_mod_cast hr00pos.ne'
  have hr00sq : (cholR00 H : ℂ) * (cholR00 H : ℂ) = H 0 0 := by
    rw [← Complex.ofReal_mul, cholR00, Real.mul_self_sqrt h00pos.le, ← herm_diag_eq_re hH.1 0]
  let v : C3 := ![-cholR01 H / (cholR00 H : ℂ), 1, 0]
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h 1
    simp [v] at this
  have hpos := hH.2 v hv
  have hval : (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * H i j * v j) = (cholS11 H : ℂ) := by
    simp [Fin.sum_univ_three, v]
    rw [herm_off_diag hH.1 0 1, herm_diag_eq_re hH.1 1]
    have h01 : H 0 1 = (cholR00 H : ℂ) * cholR01 H := by
      simp [cholR01, mul_div_cancel₀ _ hr00ne]
    have h10 : star (H 0 1) = (cholR00 H : ℂ) * star (cholR01 H) := by
      rw [h01, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    rw [h10, h01, ← hr00sq]
    have hns : (cholS11 H : ℂ) = ((H 1 1).re : ℂ) - star (cholR01 H) * cholR01 H := by
      rw [star_mul_self_eq_normSq]
      simp [cholS11]
    rw [hns]
    simp only [← Complex.star_def]
    field_simp [hr00ne]
    ring
  rw [hval, Complex.ofReal_re] at hpos
  exact ⟨hpos, Real.sqrt_pos.mpr hpos⟩

private lemma herm_quad_pos_s22 {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : IsHermPosDef H) :
    0 < cholS22 H ∧ 0 < cholR22 H := by
  have ⟨h00pos, hr00pos⟩ := herm_quad_pos_r00 hH
  have ⟨hs11pos, hr11pos⟩ := herm_quad_pos_s11 hH
  have hr00ne : (cholR00 H : ℂ) ≠ 0 := by exact_mod_cast hr00pos.ne'
  have hr11ne : (cholR11 H : ℂ) ≠ 0 := by exact_mod_cast hr11pos.ne'
  have hr00sq : (cholR00 H : ℂ) * (cholR00 H : ℂ) = H 0 0 := by
    rw [← Complex.ofReal_mul, cholR00, Real.mul_self_sqrt h00pos.le, ← herm_diag_eq_re hH.1 0]
  have hr11sq : (cholR11 H : ℂ) * (cholR11 H : ℂ) = H 1 1 - star (cholR01 H) * cholR01 H := by
    rw [← Complex.ofReal_mul, cholR11, Real.mul_self_sqrt hs11pos.le, cholS11, Complex.ofReal_sub,
      ← herm_diag_eq_re hH.1 1, star_mul_self_eq_normSq]
  have h01 : H 0 1 = (cholR00 H : ℂ) * cholR01 H := by
    simp [cholR01, mul_div_cancel₀ _ hr00ne]
  have h02 : H 0 2 = (cholR00 H : ℂ) * cholR02 H := by
    simp [cholR02, mul_div_cancel₀ _ hr00ne]
  have h12 : H 1 2 = star (cholR01 H) * cholR02 H + (cholR11 H : ℂ) * cholR12 H := by
    simp [cholR12, mul_div_cancel₀ _ hr11ne]
  let a : ℂ := (cholR01 H * cholR12 H / (cholR11 H : ℂ) - cholR02 H) / (cholR00 H : ℂ)
  let b : ℂ := -cholR12 H / (cholR11 H : ℂ)
  let v : C3 := ![a, b, 1]
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h 2
    simp [v] at this
  have hpos := hH.2 v hv
  have hval : (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * H i j * v j) = (cholS22 H : ℂ) := by
    let R0 : Matrix (Fin 3) (Fin 3) ℂ :=
      !![(cholR00 H : ℂ), cholR01 H, cholR02 H;
         0, (cholR11 H : ℂ), cholR12 H;
         0, 0, 0]
    have hHdiff : H = R0.conjTranspose * R0 + !![0, 0, 0; 0, 0, 0; 0, 0, (cholS22 H : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R0, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
      · exact hr00sq.symm
      · exact h01
      · exact h02
      · rw [herm_off_diag hH.1 0 1, h01]
        simp [Complex.star_def, mul_comm]
      · rw [← Complex.star_def]
        linear_combination -hr11sq
      · simpa [Complex.star_def] using h12
      · rw [herm_off_diag hH.1 0 2, h02]
        simp [Complex.star_def, mul_comm]
      · rw [herm_off_diag hH.1 1 2, h12]
        simp [Complex.star_def, mul_comm]
      · rw [herm_diag_eq_re hH.1 2]
        simp only [cholS22, Complex.ofReal_sub, ← star_mul_self_eq_normSq, Complex.star_def]
        ring
    have hR0v : R0.mulVec v = 0 := by
      ext i
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, R0, v, a, b, Fin.sum_univ_three]
      · field_simp [hr00ne, hr11ne]
        ring
      · field_simp [hr11ne]
        ring
    have hquad0 : (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * (R0.conjTranspose * R0) i j * v j) = 0 := by
      have hrewrite :
          (∑ i : Fin 3, ∑ j : Fin 3, star (v i) * (R0.conjTranspose * R0) i j * v j) =
            ∑ k : Fin 3, star (R0.mulVec v k) * (R0.mulVec v k) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, star_add, star_mul]
        ring
      rw [hrewrite, hR0v]
      simp
    conv_lhs => rw [hHdiff]
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib, hquad0, zero_add]
    simp [Fin.sum_univ_three, v]
  rw [hval, Complex.ofReal_re] at hpos
  exact ⟨hpos, Real.sqrt_pos.mpr hpos⟩

private lemma cholRaw_mul {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : IsHermPosDef H) :
    (cholRaw H).conjTranspose * cholRaw H = H := by
  have ⟨h00pos, hr00pos⟩ := herm_quad_pos_r00 hH
  have ⟨hs11pos, hr11pos⟩ := herm_quad_pos_s11 hH
  have ⟨hs22pos, _⟩ := herm_quad_pos_s22 hH
  have hr00ne : (cholR00 H : ℂ) ≠ 0 := by exact_mod_cast hr00pos.ne'
  have hr11ne : (cholR11 H : ℂ) ≠ 0 := by exact_mod_cast hr11pos.ne'
  have hr00sq : (cholR00 H : ℂ) * (cholR00 H : ℂ) = H 0 0 := by
    rw [← Complex.ofReal_mul, cholR00, Real.mul_self_sqrt h00pos.le, ← herm_diag_eq_re hH.1 0]
  have hr11sq : (cholR11 H : ℂ) * (cholR11 H : ℂ) = H 1 1 - star (cholR01 H) * cholR01 H := by
    rw [← Complex.ofReal_mul, cholR11, Real.mul_self_sqrt hs11pos.le, cholS11, Complex.ofReal_sub,
      ← herm_diag_eq_re hH.1 1, star_mul_self_eq_normSq]
  have hr22sq : (cholR22 H : ℂ) * (cholR22 H : ℂ) =
      H 2 2 - star (cholR02 H) * cholR02 H - star (cholR12 H) * cholR12 H := by
    rw [← Complex.ofReal_mul, cholR22, Real.mul_self_sqrt hs22pos.le, cholS22, Complex.ofReal_sub,
      Complex.ofReal_sub, ← herm_diag_eq_re hH.1 2, star_mul_self_eq_normSq,
      star_mul_self_eq_normSq]
  have h01 : H 0 1 = (cholR00 H : ℂ) * cholR01 H := by simp [cholR01, mul_div_cancel₀ _ hr00ne]
  have h02 : H 0 2 = (cholR00 H : ℂ) * cholR02 H := by simp [cholR02, mul_div_cancel₀ _ hr00ne]
  have h12 : H 1 2 = star (cholR01 H) * cholR02 H + (cholR11 H : ℂ) * cholR12 H := by
    simp [cholR12, mul_div_cancel₀ _ hr11ne]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cholRaw, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three]
  · exact hr00sq
  · exact h01.symm
  · exact h02.symm
  · rw [herm_off_diag hH.1 0 1, h01]
    simp [Complex.star_def, mul_comm]
  · rw [← Complex.star_def]
    linear_combination hr11sq
  · simpa [Complex.star_def] using h12.symm
  · rw [herm_off_diag hH.1 0 2, h02]
    simp [Complex.star_def, mul_comm]
  · rw [herm_off_diag hH.1 1 2, h12]
    simp [Complex.star_def, mul_comm]
  · rw [← Complex.star_def]
    linear_combination hr22sq

private lemma cholRaw_det (H : Matrix (Fin 3) (Fin 3) ℂ) :
    (cholRaw H).det = (cholDet H : ℂ) := by
  rw [Matrix.det_fin_three]
  simp [cholRaw, cholDet]

private lemma cholDet_pos {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : IsHermPosDef H) :
    0 < cholDet H := by
  have h0 := (herm_quad_pos_r00 hH).2
  have h1 := (herm_quad_pos_s11 hH).2
  have h2 := (herm_quad_pos_s22 hH).2
  exact mul_pos (mul_pos h0 h1) h2

private lemma cholNorm_det {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : IsHermPosDef H) :
    (cholNorm H).det = 1 := by
  have hd : 0 < cholDet H := cholDet_pos hH
  rw [cholNorm, Matrix.det_smul, Fintype.card_fin, cholRaw_det]
  have hreal : ((cholDet H) ^ (-(1 / 3 : ℝ))) ^ (3 : ℕ) * cholDet H = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]
    have hpow : -(1 / 3 : ℝ) * (3 : ℕ) = -1 := by norm_num
    rw [hpow, Real.rpow_neg_one, inv_mul_cancel₀ hd.ne']
  exact_mod_cast hreal

private lemma cholNorm_mul {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : IsHermPosDef H) :
    (cholNorm H).conjTranspose * cholNorm H =
      ((((cholDet H) ^ (-(1 / 3 : ℝ))) ^ 2 : ℝ) : ℂ) • H := by
  rw [cholNorm, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    cholRaw_mul hH]
  congr 1
  simp [Complex.star_def, sq]

private lemma cholDet_eq_of_sl3_congr {H1 H2 J : Matrix (Fin 3) (Fin 3) ℂ}
    (hH1 : IsHermPosDef H1) (hH2 : IsHermPosDef H2)
    (hJ : J.det = 1) (hcongr : H1 = J.conjTranspose * H2 * J) :
    cholDet H1 = cholDet H2 := by
  have hdet1 : H1.det = ((cholDet H1 ^ 2 : ℝ) : ℂ) := by
    have h := congrArg Matrix.det (cholRaw_mul hH1)
    rw [Matrix.det_mul, Matrix.det_conjTranspose, cholRaw_det] at h
    simpa [sq] using h.symm
  have hdet2 : H2.det = ((cholDet H2 ^ 2 : ℝ) : ℂ) := by
    have h := congrArg Matrix.det (cholRaw_mul hH2)
    rw [Matrix.det_mul, Matrix.det_conjTranspose, cholRaw_det] at h
    simpa [sq] using h.symm
  have heq : H1.det = H2.det := by
    rw [hcongr, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, hJ]
    simp
  rw [hdet1, hdet2] at heq
  have hsq : cholDet H1 ^ 2 = cholDet H2 ^ 2 := by exact_mod_cast heq
  nlinarith [cholDet_pos hH1, cholDet_pos hH2]

private lemma sl3_transition_unitary {H1 H2 J : Matrix (Fin 3) (Fin 3) ℂ}
    (hH1 : IsHermPosDef H1) (hH2 : IsHermPosDef H2)
    (hJ : J.det = 1) (hcongr : H1 = J.conjTranspose * H2 * J) :
    ∃ U : Matrix (Fin 3) (Fin 3) ℂ,
      U.det = 1 ∧
      U.conjTranspose * U = 1 ∧
      U * cholNorm H1 = cholNorm H2 * J := by
  have hR1det : (cholNorm H1).det = 1 := cholNorm_det hH1
  have hR2det : (cholNorm H2).det = 1 := cholNorm_det hH2
  have hR1inv : (cholNorm H1)⁻¹ * cholNorm H1 = 1 := by
    apply Matrix.nonsing_inv_mul
    rw [hR1det]
    exact isUnit_one
  have hR1mul : cholNorm H1 * (cholNorm H1)⁻¹ = 1 := by
    apply Matrix.mul_nonsing_inv
    rw [hR1det]
    exact isUnit_one
  let U : Matrix (Fin 3) (Fin 3) ℂ := cholNorm H2 * J * (cholNorm H1)⁻¹
  refine ⟨U, ?_, ?_, ?_⟩
  · simp [U, Matrix.det_mul, Matrix.det_nonsing_inv, hR1det, hR2det, hJ]
  · have hdeq : cholDet H1 = cholDet H2 := cholDet_eq_of_sl3_congr hH1 hH2 hJ hcongr
    have hmul : (cholNorm H1).conjTranspose * (U.conjTranspose * U) * cholNorm H1 =
        (cholNorm H1).conjTranspose * 1 * cholNorm H1 := by
      have hU1 : U * cholNorm H1 = cholNorm H2 * J := by
        simp [U, Matrix.mul_assoc, hR1inv]
      have hU1c : (cholNorm H1).conjTranspose * U.conjTranspose =
          J.conjTranspose * (cholNorm H2).conjTranspose := by
        have := congrArg Matrix.conjTranspose hU1
        simpa [Matrix.conjTranspose_mul] using this
      calc
        (cholNorm H1).conjTranspose * (U.conjTranspose * U) * cholNorm H1
            = ((cholNorm H1).conjTranspose * U.conjTranspose) * (U * cholNorm H1) := by
              simp [Matrix.mul_assoc]
        _ = (J.conjTranspose * (cholNorm H2).conjTranspose) * (cholNorm H2 * J) := by
              rw [hU1, hU1c]
        _ = J.conjTranspose * ((cholNorm H2).conjTranspose * cholNorm H2) * J := by
              simp [Matrix.mul_assoc]
        _ = J.conjTranspose * ((((cholDet H2) ^ (-(1 / 3 : ℝ))) ^ 2 : ℝ) : ℂ) • H2 * J := by
              rw [cholNorm_mul hH2]
        _ = ((((cholDet H1) ^ (-(1 / 3 : ℝ))) ^ 2 : ℝ) : ℂ) • (J.conjTranspose * H2 * J) := by
              rw [hdeq, Matrix.mul_smul, Matrix.smul_mul]
        _ = ((((cholDet H1) ^ (-(1 / 3 : ℝ))) ^ 2 : ℝ) : ℂ) • H1 := by
              rw [hcongr]
        _ = (cholNorm H1).conjTranspose * cholNorm H1 := (cholNorm_mul hH1).symm
        _ = (cholNorm H1).conjTranspose * 1 * cholNorm H1 := by simp
    have hR1cinv : ((cholNorm H1)⁻¹).conjTranspose * (cholNorm H1).conjTranspose = 1 := by
      have := congrArg Matrix.conjTranspose hR1mul
      simpa [Matrix.conjTranspose_mul] using this
    calc
      U.conjTranspose * U
          = (((cholNorm H1)⁻¹).conjTranspose * (cholNorm H1).conjTranspose) *
              (U.conjTranspose * U) * (cholNorm H1 * (cholNorm H1)⁻¹) := by
            rw [hR1cinv, hR1mul, Matrix.one_mul, Matrix.mul_one]
      _ = ((cholNorm H1)⁻¹).conjTranspose *
            ((cholNorm H1).conjTranspose * (U.conjTranspose * U) * cholNorm H1) *
            (cholNorm H1)⁻¹ := by
            simp [Matrix.mul_assoc]
      _ = ((cholNorm H1)⁻¹).conjTranspose *
            ((cholNorm H1).conjTranspose * 1 * cholNorm H1) * (cholNorm H1)⁻¹ := by
            rw [hmul]
      _ = (((cholNorm H1)⁻¹).conjTranspose * (cholNorm H1).conjTranspose) * 1 *
            (cholNorm H1 * (cholNorm H1)⁻¹) := by
            simp [Matrix.mul_assoc]
      _ = 1 := by rw [hR1cinv, hR1mul, Matrix.one_mul, Matrix.mul_one]
  · simp [U, Matrix.mul_assoc, hR1inv]

private lemma unitary_preserves_norm_sq {U : Matrix (Fin 3) (Fin 3) ℂ}
    (hU : U.conjTranspose * U = 1) (v : C3) :
    ∑ k : Fin 3, ‖U.mulVec v k‖ ^ 2 = ∑ k : Fin 3, ‖v k‖ ^ 2 := by
  have hC : (∑ k : Fin 3, ((‖U.mulVec v k‖ ^ 2 : ℝ) : ℂ)) =
      ∑ k : Fin 3, ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
      intro z
      rw [star_mul_self_eq_normSq, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm]
    have hL : (∑ k : Fin 3, star (U.mulVec v k) * U.mulVec v k) =
        ∑ i : Fin 3, ∑ j : Fin 3, star (v i) * (U.conjTranspose * U) i j * v j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_three, star_add, star_mul]
      ring
    rw [hL, hU]
    simp [Fin.sum_univ_three, Matrix.one_apply]
  exact_mod_cast hC

/-! Section 2: Smoothness of normalized Cholesky on open domains. -/

private lemma contDiffOn_complex_re {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → ℂ} {s : Set D} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun z => (f z).re) s :=
  Complex.reCLM.contDiff.comp_contDiffOn hf

private lemma contDiffOn_complex_im {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → ℂ} {s : Set D} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun z => (f z).im) s :=
  Complex.imCLM.contDiff.comp_contDiffOn hf

private lemma contDiffOn_complex_ofReal {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → ℝ} {s : Set D} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun z => (f z : ℂ)) s :=
  Complex.ofRealCLM.contDiff.comp_contDiffOn hf

private lemma contDiffOn_complex_star {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → ℂ} {s : Set D} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun z => star (f z)) s :=
  Complex.conjCLE.contDiff.comp_contDiffOn hf

private lemma contDiffOn_complex_normSq {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → ℂ} {s : Set D} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun z => Complex.normSq (f z)) s := by
  have h : (fun z => Complex.normSq (f z)) =
      fun z => (f z).re * (f z).re + (f z).im * (f z).im := by
    funext z
    simp [Complex.normSq_apply]
  rw [h]
  exact ((contDiffOn_complex_re hf).mul (contDiffOn_complex_re hf)).add
    ((contDiffOn_complex_im hf).mul (contDiffOn_complex_im hf))

private lemma contDiffOn_complex_div_real {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {f : D → ℂ} {g : D → ℝ} {s : Set D} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
    (hgne : ∀ z ∈ s, g z ≠ 0) :
    ContDiffOn ℝ ∞ (fun z => f z / (g z : ℂ)) s := by
  have h : (fun z => f z / (g z : ℂ)) = fun z => f z * (((g z)⁻¹ : ℝ) : ℂ) := by
    funext z
    simp [div_eq_mul_inv]
  rw [h]
  exact hf.mul (contDiffOn_complex_ofReal (hg.inv hgne))

private lemma contDiffOn_cholNorm {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {H : D → Matrix (Fin 3) (Fin 3) ℂ} {s : Set D}
    (hHsmooth : ∀ i j, ContDiffOn ℝ ∞ (fun z => H z i j) s)
    (hHpos : ∀ z ∈ s, IsHermPosDef (H z)) :
    ∀ i j, ContDiffOn ℝ ∞ (fun z => cholNorm (H z) i j) s := by
  have hr00 : ContDiffOn ℝ ∞ (fun z => cholR00 (H z)) s :=
    (contDiffOn_complex_re (hHsmooth 0 0)).sqrt (fun z hz => (herm_quad_pos_r00 (hHpos z hz)).1.ne')
  have hr00ne : ∀ z ∈ s, cholR00 (H z) ≠ 0 :=
    fun z hz => (herm_quad_pos_r00 (hHpos z hz)).2.ne'
  have hr01 : ContDiffOn ℝ ∞ (fun z => cholR01 (H z)) s :=
    contDiffOn_complex_div_real (hHsmooth 0 1) hr00 hr00ne
  have hr02 : ContDiffOn ℝ ∞ (fun z => cholR02 (H z)) s :=
    contDiffOn_complex_div_real (hHsmooth 0 2) hr00 hr00ne
  have hs11 : ContDiffOn ℝ ∞ (fun z => cholS11 (H z)) s :=
    (contDiffOn_complex_re (hHsmooth 1 1)).sub (contDiffOn_complex_normSq hr01)
  have hr11 : ContDiffOn ℝ ∞ (fun z => cholR11 (H z)) s :=
    hs11.sqrt (fun z hz => (herm_quad_pos_s11 (hHpos z hz)).1.ne')
  have hr11ne : ∀ z ∈ s, cholR11 (H z) ≠ 0 :=
    fun z hz => (herm_quad_pos_s11 (hHpos z hz)).2.ne'
  have hr12 : ContDiffOn ℝ ∞ (fun z => cholR12 (H z)) s :=
    contDiffOn_complex_div_real
      ((hHsmooth 1 2).sub ((contDiffOn_complex_star hr01).mul hr02)) hr11 hr11ne
  have hs22 : ContDiffOn ℝ ∞ (fun z => cholS22 (H z)) s :=
    ((contDiffOn_complex_re (hHsmooth 2 2)).sub (contDiffOn_complex_normSq hr02)).sub
      (contDiffOn_complex_normSq hr12)
  have hr22 : ContDiffOn ℝ ∞ (fun z => cholR22 (H z)) s :=
    hs22.sqrt (fun z hz => (herm_quad_pos_s22 (hHpos z hz)).1.ne')
  have hdet : ContDiffOn ℝ ∞ (fun z => cholDet (H z)) s :=
    (hr00.mul hr11).mul hr22
  have hscale : ContDiffOn ℝ ∞ (fun z => (((cholDet (H z)) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ)) s :=
    contDiffOn_complex_ofReal
      (hdet.rpow_const_of_ne (fun z hz => (cholDet_pos (hHpos z hz)).ne'))
  intro i j
  have hraw : ContDiffOn ℝ ∞ (fun z => cholRaw (H z) i j) s := by
    fin_cases i <;> fin_cases j
    · exact contDiffOn_complex_ofReal hr00
    · exact hr01
    · exact hr02
    · exact contDiffOn_const
    · exact contDiffOn_complex_ofReal hr11
    · exact hr12
    · exact contDiffOn_const
    · exact contDiffOn_const
    · exact contDiffOn_complex_ofReal hr22
  exact hscale.mul hraw

/-! Section 3: Smooth Hermitian metric on X from SL(3, C)-atlas and partition of unity. -/

private lemma chart_transition_analytic {X : ClosedComplexManifold.{0} 3}
    (e e' : ComplexChart X) :
    ContDiffOn ℂ ω (fun w => e'.val (e.val.symm w))
      (e.val.target ∩ e.val.symm ⁻¹' e'.val.source) := by
  have hc := X.analytic.compatible e.2 e'.2
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
  dsimp only at hc
  have h1 := hc.1
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
    Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id] at h1
  simpa [Function.comp_def, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_apply,
    OpenPartialHomeomorph.symm_source, Set.inter_comm] using h1

private lemma chart_transition_differentiableAt {X : ClosedComplexManifold.{0} 3}
    (e e' : ComplexChart X) {z : C3} (hz : z ∈ e.val.target) (hz' : e.val.symm z ∈ e'.val.source) :
    DifferentiableAt ℂ (fun w => e'.val (e.val.symm w)) z := by
  have hcd := chart_transition_analytic e e'
  have hopen : IsOpen (e.val.target ∩ e.val.symm ⁻¹' e'.val.source) :=
    e.val.continuousOn_symm.isOpen_inter_preimage e.val.open_target e'.val.open_source
  have hmem : z ∈ e.val.target ∩ e.val.symm ⁻¹' e'.val.source := ⟨hz, hz'⟩
  have hda : ContDiffAt ℂ ω (fun w => e'.val (e.val.symm w)) z :=
    hcd.contDiffAt (hopen.mem_nhds hmem)
  exact hda.differentiableAt (by simp)

private noncomputable def jacMat {X : ClosedComplexManifold.{0} 3}
    (e e' : ComplexChart X) (z : C3) : Matrix (Fin 3) (Fin 3) ℂ :=
  LinearMap.toMatrix' (fderiv ℂ (fun w => e'.val (e.val.symm w)) z).toLinearMap

private lemma jacMat_apply {X : ClosedComplexManifold.{0} 3}
    (e e' : ComplexChart X) (z : C3) (i j : Fin 3) :
    jacMat e e' z i j = (fderiv ℂ (fun w => e'.val (e.val.symm w)) z (Pi.single j 1)) i := by
  simp [jacMat, LinearMap.toMatrix'_apply]

private lemma jacMat_contDiffOn {X : ClosedComplexManifold.{0} 3}
    (e e' : ComplexChart X) (i j : Fin 3) :
    ContDiffOn ℝ ∞ (fun z => jacMat e e' z i j)
      (e.val.target ∩ e.val.symm ⁻¹' e'.val.source) := by
  have hopen : IsOpen (e.val.target ∩ e.val.symm ⁻¹' e'.val.source) :=
    e.val.continuousOn_symm.isOpen_inter_preimage e.val.open_target e'.val.open_source
  have hcdC : ContDiffOn ℂ ∞ (fun w => e'.val (e.val.symm w))
      (e.val.target ∩ e.val.symm ⁻¹' e'.val.source) :=
    (chart_transition_analytic e e').of_le le_top
  have hfderiv : ContDiffOn ℂ ∞ (fderiv ℂ (fun w => e'.val (e.val.symm w)))
      (e.val.target ∩ e.val.symm ⁻¹' e'.val.source) :=
    hcdC.fderiv_of_isOpen hopen (by simp)
  have happC : ContDiffOn ℂ ∞
      (fun z => fderiv ℂ (fun w => e'.val (e.val.symm w)) z (Pi.single j 1))
      (e.val.target ∩ e.val.symm ⁻¹' e'.val.source) :=
    hfderiv.clm_apply contDiffOn_const
  have happ : ContDiffOn ℝ ∞
      (fun z => fderiv ℂ (fun w => e'.val (e.val.symm w)) z (Pi.single j 1))
      (e.val.target ∩ e.val.symm ⁻¹' e'.val.source) :=
    happC.restrict_scalars ℝ
  have hcoord : ContDiffOn ℝ ∞
      (fun z => (fderiv ℂ (fun w => e'.val (e.val.symm w)) z (Pi.single j 1)) i)
      (e.val.target ∩ e.val.symm ⁻¹' e'.val.source) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) i).contDiff.comp_contDiffOn happ
  simpa [jacMat_apply] using hcoord

private lemma jacMat_comp {X : ClosedComplexManifold.{0} 3}
    (e₁ e₂ e₃ : ComplexChart X) {z : C3}
    (h1 : z ∈ e₁.val.target) (h2 : e₁.val.symm z ∈ e₂.val.source)
    (h3 : e₁.val.symm z ∈ e₃.val.source) :
    jacMat e₁ e₃ z = jacMat e₂ e₃ (e₂.val (e₁.val.symm z)) * jacMat e₁ e₂ z := by
  let T12 : C3 → C3 := fun w => e₂.val (e₁.val.symm w)
  let T23 : C3 → C3 := fun w => e₃.val (e₂.val.symm w)
  let T13 : C3 → C3 := fun w => e₃.val (e₁.val.symm w)
  have h12 : DifferentiableAt ℂ T12 z := chart_transition_differentiableAt e₁ e₂ h1 h2
  have h2t : T12 z ∈ e₂.val.target := e₂.val.map_source h2
  have h23 : DifferentiableAt ℂ T23 (T12 z) := by
    apply chart_transition_differentiableAt e₂ e₃ h2t
    simpa [T12, e₂.val.left_inv h2] using h3
  have hev : T13 =ᶠ[𝓝 z] T23 ∘ T12 := by
    have hopen : IsOpen (e₁.val.target ∩ e₁.val.symm ⁻¹' e₂.val.source) :=
      e₁.val.continuousOn_symm.isOpen_inter_preimage e₁.val.open_target e₂.val.open_source
    filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with w hw
    simp [T13, T23, T12, e₂.val.left_inv hw.2]
  have hcomp : fderiv ℂ T13 z = (fderiv ℂ T23 (T12 z)).comp (fderiv ℂ T12 z) := by
    rw [hev.fderiv_eq, fderiv_comp z h23 h12]
  rw [jacMat, jacMat, jacMat, hcomp]
  exact LinearMap.toMatrix'_comp _ _

private lemma exists_hermitian_metric (X : ClosedComplexManifold.{0} 3)
    (hSLX : ∀ (e e' : ComplexChart X) (z : C3),
      z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
      (fderiv ℂ (fun w => e'.val (e.val.symm w)) z).toLinearMap.det = 1) :
    ∃ H : ComplexChart X → C3 → Matrix (Fin 3) (Fin 3) ℂ,
      (∀ e i j, ContDiffOn ℝ ∞ (fun z => H e z i j) e.val.target) ∧
      (∀ e z, z ∈ e.val.target → IsHermPosDef (H e z)) ∧
      (∀ e e' z, z ∈ e.val.target → e.val.symm z ∈ e'.val.source →
        H e z = (jacMat e e' z).conjTranspose * H e' (e'.val (e.val.symm z)) * jacMat e e' z) := by
  classical
  have : IsManifold 𝓘(ℝ, C3) ∞ X.carrier := realManifold X
  have hcov0 : (Set.univ : Set X.carrier) ⊆ ⋃ x : X.carrier, (chartAt C3 x).source := by
    intro y _
    exact Set.mem_iUnion.mpr ⟨y, mem_chart_source C3 y⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X.carrier => (chartAt C3 x).source)
    (fun x => (chartAt C3 x).open_source) hcov0
  let ι := {x : X.carrier // x ∈ s}
  let ci : ι → ComplexChart X := fun i => ⟨chartAt C3 i.1, chart_mem_atlas C3 i.1⟩
  have hcov : (Set.univ : Set X.carrier) ⊆ ⋃ i : ι, (ci i).val.source := by
    intro y hy
    have hmem := hs hy
    simp only [Set.mem_iUnion] at hmem ⊢
    obtain ⟨x, hx, hyx⟩ := hmem
    exact ⟨⟨x, hx⟩, hyx⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, C3) isClosed_univ
    (fun i : ι => (ci i).val.source) (fun i => (ci i).val.open_source) hcov
  let term : ComplexChart X → ι → C3 → Matrix (Fin 3) (Fin 3) ℂ := fun e i z =>
    if e.val.symm z ∈ (ci i).val.source then
      ((ρ i (e.val.symm z) : ℝ) : ℂ) • ((jacMat e (ci i) z).conjTranspose * jacMat e (ci i) z)
    else 0
  let H : ComplexChart X → C3 → Matrix (Fin 3) (Fin 3) ℂ := fun e z => ∑ i : ι, term e i z
  refine ⟨H, ?_, ?_, ?_⟩
  · intro e r c
    have hsum : (fun z => H e z r c) = fun z => ∑ i : ι, term e i z r c := by
      funext z
      simp [H, Matrix.sum_apply]
    rw [hsum]
    refine ContDiffOn.sum fun i _ => ?_
    intro z₀ hz₀
    by_cases hmem : e.val.symm z₀ ∈ (ci i).val.source
    · let W := e.val.target ∩ e.val.symm ⁻¹' (ci i).val.source
      have hWopen : IsOpen W :=
        e.val.continuousOn_symm.isOpen_inter_preimage e.val.open_target (ci i).val.open_source
      have hWmem : z₀ ∈ W := ⟨hz₀, hmem⟩
      have hρsmooth : ContDiffOn ℝ ∞ (fun z => ρ i (e.val.symm z)) e.val.target := by
        have hcmd := (ρ i).contMDiff.contMDiffOn (s := e.val.source)
        have hcs : ContMDiffOn 𝓘(ℝ, C3) 𝓘(ℝ, C3) ∞ e.val.symm e.val.target :=
          contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓘(ℝ, C3))
            (StructureGroupoid.subset_maximalAtlas _ e.2)
        have hcomp := hcmd.comp hcs (fun z hz => e.val.map_target hz)
        rwa [contMDiffOn_iff_contDiffOn] at hcomp
      have hJmul : ContDiffOn ℝ ∞
          (fun z => ((jacMat e (ci i) z).conjTranspose * jacMat e (ci i) z) r c) W := by
        have hrew : (fun z => ((jacMat e (ci i) z).conjTranspose * jacMat e (ci i) z) r c) =
            fun z => ∑ k : Fin 3, star (jacMat e (ci i) z k r) * jacMat e (ci i) z k c := by
          funext z
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [hrew]
        refine ContDiffOn.sum fun k _ => ?_
        exact (contDiffOn_complex_star (jacMat_contDiffOn e (ci i) k r)).mul
          (jacMat_contDiffOn e (ci i) k c)
      have hprod : ContDiffOn ℝ ∞
          (fun z => ((ρ i (e.val.symm z) : ℝ) : ℂ) *
            ((jacMat e (ci i) z).conjTranspose * jacMat e (ci i) z) r c) W :=
        (contDiffOn_complex_ofReal (hρsmooth.mono Set.inter_subset_left)).mul hJmul
      have heq : (fun z => term e i z r c) =ᶠ[𝓝 z₀]
          (fun z => ((ρ i (e.val.symm z) : ℝ) : ℂ) *
            ((jacMat e (ci i) z).conjTranspose * jacMat e (ci i) z) r c) := by
        filter_upwards [hWopen.mem_nhds hWmem] with z hz
        have h2 : e.val.symm z ∈ (ci i).val.source := hz.2
        simp only [term, if_pos h2, Matrix.smul_apply, smul_eq_mul]
      exact ((hprod.contDiffAt (hWopen.mem_nhds hWmem)).congr_of_eventuallyEq heq).contDiffWithinAt
    · have hnot : e.val.symm z₀ ∉ tsupport (ρ i) := fun h => hmem (hρ i h)
      let W := e.val.target ∩ e.val.symm ⁻¹' (tsupport (ρ i))ᶜ
      have hWopen : IsOpen W :=
        e.val.continuousOn_symm.isOpen_inter_preimage e.val.open_target
          (isClosed_tsupport _).isOpen_compl
      have hWmem : z₀ ∈ W := ⟨hz₀, hnot⟩
      have heq : (fun z => term e i z r c) =ᶠ[𝓝 z₀] (fun _ => (0 : ℂ)) := by
        filter_upwards [hWopen.mem_nhds hWmem] with z hz
        have hzero : ρ i (e.val.symm z) = 0 := image_eq_zero_of_notMem_tsupport hz.2
        by_cases h' : e.val.symm z ∈ (ci i).val.source <;> simp [term, h', hzero]
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  · intro e z hz
    refine ⟨?_, ?_⟩
    · simp only [H, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hmem : e.val.symm z ∈ (ci i).val.source
      · simp [term, hmem, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Complex.star_def]
      · simp [term, hmem]
    · intro v hv
      have hsum_eq : (∑ r : Fin 3, ∑ c : Fin 3, star (v r) * H e z r c * v c).re =
          ∑ i : ι, if e.val.symm z ∈ (ci i).val.source then
            ρ i (e.val.symm z) * ∑ k : Fin 3, ‖(jacMat e (ci i) z).mulVec v k‖ ^ 2
          else 0 := by
        have h1 : (∑ r : Fin 3, ∑ c : Fin 3, star (v r) * H e z r c * v c) =
            ∑ i : ι, (∑ r : Fin 3, ∑ c : Fin 3, star (v r) * term e i z r c * v c) := by
          simp only [H, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
          trans ∑ r : Fin 3, ∑ i : ι, ∑ c : Fin 3, star (v r) * term e i z r c * v c
          · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
          · exact Finset.sum_comm
        rw [h1, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hmem : e.val.symm z ∈ (ci i).val.source
        · simp only [term, hmem, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
          have hnorm : ∀ w : C3,
              (∑ r : Fin 3, ∑ c : Fin 3,
                star (v r) * (((ρ i (e.val.symm z) : ℝ) : ℂ) *
                  ((jacMat e (ci i) z).conjTranspose * jacMat e (ci i) z) r c) * v c) =
              ((ρ i (e.val.symm z) : ℝ) : ℂ) *
                ∑ k : Fin 3, ((‖(jacMat e (ci i) z).mulVec v k‖ ^ 2 : ℝ) : ℂ) := by
            intro _
            have hsq : ∀ z' : ℂ, ((‖z'‖ ^ 2 : ℝ) : ℂ) = star z' * z' := by
              intro z'
              rw [star_mul_self_eq_normSq, Complex.normSq_eq_norm_sq]
            simp_rw [hsq]
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
              Fin.sum_univ_three, star_add, star_mul]
            ring
          rw [hnorm v, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
        · simp [term, hmem]
      rw [hsum_eq]
      have hsum1 : ∑ i : ι, ρ i (e.val.symm z) = 1 := by
        have := ρ.sum_eq_one (Set.mem_univ (e.val.symm z))
        simpa [finsum_eq_sum_of_fintype] using this
      have hex : ∃ i : ι, 0 < ρ i (e.val.symm z) := by
        by_contra hall
        push_neg at hall
        have hle : ∑ i : ι, ρ i (e.val.symm z) ≤ 0 :=
          Finset.sum_nonpos fun i _ => hall i
        linarith
      obtain ⟨i₀, hi₀⟩ := hex
      have hi₀mem : e.val.symm z ∈ (ci i₀).val.source :=
        hρ i₀ (subset_tsupport _ (Function.mem_support.mpr hi₀.ne'))
      have hJdet : (jacMat e (ci i₀) z).det = 1 := by
        rw [jacMat, LinearMap.det_toMatrix']
        exact hSLX e (ci i₀) z hz hi₀mem
      have hJvne : (jacMat e (ci i₀) z).mulVec v ≠ 0 := by
        intro hzero
        have hmul : (jacMat e (ci i₀) z)⁻¹.mulVec ((jacMat e (ci i₀) z).mulVec v) = 0 := by
          rw [hzero, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by rw [hJdet]; exact isUnit_one),
          Matrix.one_mulVec] at hmul
        exact hv hmul
      have hnormpos : 0 < ∑ k : Fin 3, ‖(jacMat e (ci i₀) z).mulVec v k‖ ^ 2 := by
        have hexk : ∃ k : Fin 3, (jacMat e (ci i₀) z).mulVec v k ≠ 0 := by
          by_contra h
          push_neg at h
          exact hJvne (funext h)
        obtain ⟨k₀, hk₀⟩ := hexk
        exact Finset.sum_pos' (fun k _ => sq_nonneg _)
          ⟨k₀, Finset.mem_univ k₀, sq_pos_of_pos (norm_pos_iff.mpr hk₀)⟩
      refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · by_cases hmem : e.val.symm z ∈ (ci i).val.source
        · simp only [hmem, ↓reduceIte]
          exact mul_nonneg (ρ.nonneg i (e.val.symm z))
            (Finset.sum_nonneg fun k _ => sq_nonneg _)
        · simp [hmem]
      · simp only [hi₀mem, ↓reduceIte]
        exact mul_pos hi₀ hnormpos
  · intro e e' z hz hz'
    simp only [H, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpt : e'.val.symm (e'.val (e.val.symm z)) = e.val.symm z := e'.val.left_inv hz'
    by_cases hmem : e.val.symm z ∈ (ci i).val.source
    · simp only [term, hpt, hmem, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      rw [jacMat_comp e e' (ci i) hz hz' hmem, Matrix.conjTranspose_mul]
      simp [Matrix.mul_assoc]
    · simp [term, hpt, hmem]

/-! Section 4: Transporting the normalized Cholesky frame from X to M via dX. -/

private lemma contDiffOn_chart_transfer {X : ClosedComplexManifold.{0} 3}
    {M : Type} [TopologicalSpace M] [ChartedSpace E6 M] [IsManifold (𝓡 6) ∞ M]
    (dX : X.carrier ≃ₘ⟮𝓘(ℝ, C3), 𝓡 6⟯ M) (p : M) :
    let eX : ComplexChart X := ⟨chartAt C3 (dX.symm p), chart_mem_atlas C3 (dX.symm p)⟩
    let U : Set E6 := (chartAt E6 p).target ∩ (chartAt E6 p).symm ⁻¹' (dX.symm ⁻¹' eX.val.source)
    ContDiffOn ℝ ∞ (fun z => eX.val (dX.symm ((chartAt E6 p).symm z))) U := by
  have : IsManifold 𝓘(ℝ, C3) ∞ X.carrier := realManifold X
  intro eX U
  have hcm := dX.symm.contMDiff
  rw [contMDiff_iff] at hcm
  have hcd := hcm.2 p (dX.symm p)
  simpa [extChartAt, eX, U, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.preimage_id, Set.inter_univ, Function.comp_def] using hcd

private lemma contDiffOn_chart_transfer_inv {X : ClosedComplexManifold.{0} 3}
    {M : Type} [TopologicalSpace M] [ChartedSpace E6 M] [IsManifold (𝓡 6) ∞ M]
    (dX : X.carrier ≃ₘ⟮𝓘(ℝ, C3), 𝓡 6⟯ M) (p : M) :
    let eX : ComplexChart X := ⟨chartAt C3 (dX.symm p), chart_mem_atlas C3 (dX.symm p)⟩
    let V : Set C3 := eX.val.target ∩ eX.val.symm ⁻¹' (dX ⁻¹' (chartAt E6 p).source)
    ContDiffOn ℝ ∞ (fun w => chartAt E6 p (dX (eX.val.symm w))) V := by
  have : IsManifold 𝓘(ℝ, C3) ∞ X.carrier := realManifold X
  intro eX V
  have hcm := dX.contMDiff
  rw [contMDiff_iff] at hcm
  have hcd := hcm.2 (dX.symm p) p
  simpa [extChartAt, eX, V, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Set.range_id, Set.preimage_id, Set.inter_univ, Function.comp_def] using hcd

private lemma fderiv_chart_transfer_bijective {X : ClosedComplexManifold.{0} 3}
    {M : Type} [TopologicalSpace M] [ChartedSpace E6 M] [IsManifold (𝓡 6) ∞ M]
    (dX : X.carrier ≃ₘ⟮𝓘(ℝ, C3), 𝓡 6⟯ M) (p : M) {z : E6}
    (hz : z ∈ (chartAt E6 p).target ∩
      (chartAt E6 p).symm ⁻¹' (dX.symm ⁻¹' (chartAt C3 (dX.symm p)).source)) :
    Function.Bijective
      (fderiv ℝ (fun u => chartAt C3 (dX.symm p) (dX.symm ((chartAt E6 p).symm u))) z) := by
  let eX : ComplexChart X := ⟨chartAt C3 (dX.symm p), chart_mem_atlas C3 (dX.symm p)⟩
  let U : Set E6 := (chartAt E6 p).target ∩ (chartAt E6 p).symm ⁻¹' (dX.symm ⁻¹' eX.val.source)
  let V : Set C3 := eX.val.target ∩ eX.val.symm ⁻¹' (dX ⁻¹' (chartAt E6 p).source)
  let ψ : E6 → C3 := fun u => eX.val (dX.symm ((chartAt E6 p).symm u))
  let φ : C3 → E6 := fun w => chartAt E6 p (dX (eX.val.symm w))
  have hUopen : IsOpen U :=
    (chartAt E6 p).continuousOn_symm.isOpen_inter_preimage
      (chartAt E6 p).open_target (eX.val.open_source.preimage dX.symm.continuous)
  have hVopen : IsOpen V :=
    eX.val.continuousOn_symm.isOpen_inter_preimage
      eX.val.open_target ((chartAt E6 p).open_source.preimage dX.continuous)
  have hzV : ψ z ∈ V := by
    refine ⟨eX.val.map_source hz.2, ?_⟩
    simp only [Set.mem_preimage, ψ, eX.val.left_inv hz.2, dX.apply_symm_apply]
    exact (chartAt E6 p).map_target hz.1
  have hψdiff : DifferentiableAt ℝ ψ z :=
    ((contDiffOn_chart_transfer dX p).contDiffAt (hUopen.mem_nhds hz)).differentiableAt (by simp)
  have hφdiff : DifferentiableAt ℝ φ (ψ z) :=
    ((contDiffOn_chart_transfer_inv dX p).contDiffAt (hVopen.mem_nhds hzV)).differentiableAt (by simp)
  have hleft : (φ ∘ ψ) =ᶠ[𝓝 z] id := by
    filter_upwards [hUopen.mem_nhds hz] with u hu
    simp [φ, ψ, eX.val.left_inv hu.2, dX.apply_symm_apply, (chartAt E6 p).right_inv hu.1]
  have hright : (ψ ∘ φ) =ᶠ[𝓝 (ψ z)] id := by
    filter_upwards [hVopen.mem_nhds hzV] with w hw
    simp [φ, ψ, (chartAt E6 p).left_inv hw.2, dX.symm_apply_apply, eX.val.right_inv hw.1]
  have hφψ : φ (ψ z) = z := by
    simp [φ, ψ, eX.val.left_inv hz.2, dX.apply_symm_apply, (chartAt E6 p).right_inv hz.1]
  have hcompL : (fderiv ℝ φ (ψ z)).comp (fderiv ℝ ψ z) = ContinuousLinearMap.id ℝ E6 := by
    rw [← fderiv_comp z hφdiff hψdiff, hleft.fderiv_eq, fderiv_id]
  have hcompR : (fderiv ℝ ψ z).comp (fderiv ℝ φ (ψ z)) = ContinuousLinearMap.id ℝ C3 := by
    have hψdiff' : DifferentiableAt ℝ ψ (φ (ψ z)) := hφψ.symm ▸ hψdiff
    have h := fderiv_comp (ψ z) hψdiff' hφdiff
    rw [hφψ, hright.fderiv_eq, fderiv_id] at h
    exact h.symm
  refine ⟨?_, ?_⟩
  · intro u₁ u₂ h
    have := congrArg (fderiv ℝ φ (ψ z)) h
    have h1 := DFunLike.congr_fun hcompL u₁
    have h2 := DFunLike.congr_fun hcompL u₂
    simpa [ContinuousLinearMap.comp_apply] using h1.symm.trans (this.trans h2)
  · intro w
    refine ⟨fderiv ℝ φ (ψ z) w, ?_⟩
    have := DFunLike.congr_fun hcompR w
    simpa [ContinuousLinearMap.comp_apply] using this

end OMA.P_mo_373281_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_373281_R1_H3_R1_H2_R1.H1 := by
  open scoped ContDiff Manifold Topology in
  open OMA.S_mo_373281 OMA.P_mo_373281_R1_H3_R1_H2_R1_H1 in
  intro X M _ _ _ _ _ _ _ ⟨dX⟩ hSLX
  obtain ⟨H, hHsmooth, hHpos, hHtrans⟩ := exists_hermitian_metric X hSLX
  let eX : M → ComplexChart X := fun p =>
    ⟨chartAt (ComplexCoordinates 3) (dX.symm p), chart_mem_atlas (ComplexCoordinates 3) (dX.symm p)⟩
  let U : M → Set (EuclideanSpace ℝ (Fin 6)) := fun p =>
    (chartAt (EuclideanSpace ℝ (Fin 6)) p).target ∩
      (chartAt (EuclideanSpace ℝ (Fin 6)) p).symm ⁻¹' (dX.symm ⁻¹' (eX p).val.source)
  let ψ : M → EuclideanSpace ℝ (Fin 6) → ComplexCoordinates 3 := fun p z =>
    (eX p).val (dX.symm ((chartAt (EuclideanSpace ℝ (Fin 6)) p).symm z))
  let Rmat : M → EuclideanSpace ℝ (Fin 6) → Matrix (Fin 3) (Fin 3) ℂ := fun p z =>
    cholNorm (H (eX p) (ψ p z))
  let F : M → EuclideanSpace ℝ (Fin 6) →
      (EuclideanSpace ℝ (Fin 6) →L[ℝ] ComplexCoordinates 3) := fun p z =>
    ((Matrix.toLin' (Rmat p z)).toContinuousLinearMap.restrictScalars ℝ).comp
      (fderiv ℝ (ψ p) z)
  have hUopen : ∀ p, IsOpen (U p) := fun p =>
    (chartAt (EuclideanSpace ℝ (Fin 6)) p).continuousOn_symm.isOpen_inter_preimage
      (chartAt (EuclideanSpace ℝ (Fin 6)) p).open_target
      ((eX p).val.open_source.preimage dX.symm.continuous)
  refine ⟨U, F, ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨hUopen p, ?_, Set.inter_subset_left⟩
    refine ⟨(chartAt _ p).map_source (mem_chart_source _ p), ?_⟩
    simp only [Set.mem_preimage, (chartAt _ p).left_inv (mem_chart_source _ p)]
    exact mem_chart_source _ (dX.symm p)
  · intro p
    rw [contDiffOn_clm_apply]
    intro w
    rw [contDiffOn_pi]
    intro i
    have hψcd : ContDiffOn ℝ ∞ (ψ p) (U p) := contDiffOn_chart_transfer dX p
    have hψmaps : Set.MapsTo (ψ p) (U p) (eX p).val.target := fun z hz =>
      (eX p).val.map_source hz.2
    have hRcd : ∀ r c, ContDiffOn ℝ ∞ (fun z => Rmat p z r c) (U p) :=
      contDiffOn_cholNorm
        (fun r c => (hHsmooth (eX p) r c).comp hψcd hψmaps)
        (fun z hz => hHpos (eX p) (ψ p z) (hψmaps hz))
    have hdf : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (ψ p) z w) (U p) :=
      (hψcd.fderiv_of_isOpen (hUopen p) (by simp)).clm_apply contDiffOn_const
    have hcoord : ∀ j : Fin 3, ContDiffOn ℝ ∞ (fun z => fderiv ℝ (ψ p) z w j) (U p) :=
      fun j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℂ) j).contDiff.comp_contDiffOn hdf
    have heq : (fun z => F p z w i) =
        fun z => ∑ j : Fin 3, Rmat p z i j * fderiv ℝ (ψ p) z w j := by
      funext z
      simp [F, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
    rw [heq]
    exact ContDiffOn.sum fun j _ => (hRcd i j).mul (hcoord j)
  · intro p z hz
    have hψmem : ψ p z ∈ (eX p).val.target := (eX p).val.map_source hz.2
    have hdet : (Rmat p z).det = 1 := cholNorm_det (hHpos (eX p) (ψ p z) hψmem)
    have hRbij : Function.Bijective (Matrix.toLin' (Rmat p z)) := by
      refine ⟨?_, ?_⟩
      · intro v₁ v₂ h
        have h' : (Rmat p z).mulVec v₁ = (Rmat p z).mulVec v₂ := by
          simpa [Matrix.toLin'_apply] using h
        have hinv := congrArg (Rmat p z)⁻¹.mulVec h'
        simpa [Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ (by rw [hdet]; exact isUnit_one)] using hinv
      · intro v
        refine ⟨(Rmat p z)⁻¹.mulVec v, ?_⟩
        simp [Matrix.toLin'_apply, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ (by rw [hdet]; exact isUnit_one)]
    have hψbij : Function.Bijective (fderiv ℝ (ψ p) z) := fderiv_chart_transfer_bijective dX p hz
    exact hRbij.comp hψbij
  · intro p q z hzp hsrc hzq
    let z' := chartAt (EuclideanSpace ℝ (Fin 6)) q ((chartAt (EuclideanSpace ℝ (Fin 6)) p).symm z)
    have hzpt : ψ p z ∈ (eX p).val.target := (eX p).val.map_source hzp.2
    have hzqt : ψ q z' ∈ (eX q).val.target := (eX q).val.map_source hzq.2
    have hsymm_eq : (eX p).val.symm (ψ p z) = dX.symm ((chartAt _ p).symm z) :=
      (eX p).val.left_inv hzp.2
    have hsymm_mem : (eX p).val.symm (ψ p z) ∈ (eX q).val.source := by
      rw [hsymm_eq]
      have hq2 := hzq.2
      simp only [Set.mem_preimage, (chartAt _ q).left_inv hsrc] at hq2
      exact hq2
    have hT_eq : (eX q).val ((eX p).val.symm (ψ p z)) = ψ q z' := by
      simp [ψ, z', hsymm_eq, (chartAt _ q).left_inv hsrc]
    have hJdet : (jacMat (eX p) (eX q) (ψ p z)).det = 1 := by
      rw [jacMat, LinearMap.det_toMatrix']
      exact hSLX (eX p) (eX q) (ψ p z) hzpt hsymm_mem
    have hcongr : H (eX p) (ψ p z) =
        (jacMat (eX p) (eX q) (ψ p z)).conjTranspose * H (eX q) (ψ q z') *
          jacMat (eX p) (eX q) (ψ p z) := by
      rw [← hT_eq]
      exact hHtrans (eX p) (eX q) (ψ p z) hzpt hsymm_mem
    obtain ⟨Umat, hUdet, hUunit, hUrel⟩ := sl3_transition_unitary
      (hHpos (eX p) (ψ p z) hzpt) (hHpos (eX q) (ψ q z') hzqt) hJdet hcongr
    let L : ComplexCoordinates 3 →ₗ[ℂ] ComplexCoordinates 3 := Matrix.toLin' Umat
    refine ⟨L, ?_, ?_, ?_⟩
    · rw [LinearMap.det_toLin']
      exact hUdet
    · intro v
      simpa [L, Matrix.toLin'_apply] using unitary_preserves_norm_sq hUunit v
    · intro w
      let T_M : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
        fun u => chartAt _ q ((chartAt _ p).symm u)
      let T_X : ComplexCoordinates 3 → ComplexCoordinates 3 :=
        fun u => (eX q).val ((eX p).val.symm u)
      have hψp_diff : DifferentiableAt ℝ (ψ p) z :=
        ((contDiffOn_chart_transfer dX p).contDiffAt ((hUopen p).mem_nhds hzp)).differentiableAt
          (by simp)
      have hψq_diff : DifferentiableAt ℝ (ψ q) z' :=
        ((contDiffOn_chart_transfer dX q).contDiffAt ((hUopen q).mem_nhds hzq)).differentiableAt
          (by simp)
      have hTM_diff : DifferentiableAt ℝ T_M z := by
        have hc := (inferInstance : IsManifold (𝓡 6) ∞ M).compatible
          (chart_mem_atlas (EuclideanSpace ℝ (Fin 6)) p)
          (chart_mem_atlas (EuclideanSpace ℝ (Fin 6)) q)
        rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] at hc
        dsimp only at hc
        have h1 := hc.1
        simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Set.range_id,
          Set.preimage_id, Set.inter_univ, Function.id_comp, Function.comp_id] at h1
        have hopen : IsOpen ((chartAt (EuclideanSpace ℝ (Fin 6)) p).target ∩
            (chartAt (EuclideanSpace ℝ (Fin 6)) p).symm ⁻¹'
              (chartAt (EuclideanSpace ℝ (Fin 6)) q).source) :=
          (chartAt (EuclideanSpace ℝ (Fin 6)) p).continuousOn_symm.isOpen_inter_preimage
            (chartAt (EuclideanSpace ℝ (Fin 6)) p).open_target
            (chartAt (EuclideanSpace ℝ (Fin 6)) q).open_source
        have hcd : ContDiffOn ℝ ∞ T_M
            ((chartAt (EuclideanSpace ℝ (Fin 6)) p).target ∩
              (chartAt (EuclideanSpace ℝ (Fin 6)) p).symm ⁻¹'
                (chartAt (EuclideanSpace ℝ (Fin 6)) q).source) := by
          simpa [T_M, Function.comp_def, OpenPartialHomeomorph.trans_source,
            OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.symm_source,
            Set.inter_comm] using h1
        exact (hcd.contDiffAt (hopen.mem_nhds ⟨hzp.1, hsrc⟩)).differentiableAt (by simp)
      have hTX_diffC : DifferentiableAt ℂ T_X (ψ p z) :=
        chart_transition_differentiableAt (eX p) (eX q) hzpt hsymm_mem
      have hTX_diffR : DifferentiableAt ℝ T_X (ψ p z) := hTX_diffC.restrictScalars ℝ
      have hev : (ψ q ∘ T_M) =ᶠ[𝓝 z] (T_X ∘ ψ p) := by
        have hopen : IsOpen (U p ∩ (chartAt (EuclideanSpace ℝ (Fin 6)) p).symm ⁻¹'
            (chartAt (EuclideanSpace ℝ (Fin 6)) q).source) :=
          ((chartAt (EuclideanSpace ℝ (Fin 6)) p).continuousOn_symm.mono
            Set.inter_subset_left).isOpen_inter_preimage
            (hUopen p) (chartAt (EuclideanSpace ℝ (Fin 6)) q).open_source
        filter_upwards [hopen.mem_nhds ⟨hzp, hsrc⟩] with u hu
        simp [ψ, T_M, T_X, (chartAt (EuclideanSpace ℝ (Fin 6)) q).left_inv hu.2,
          (eX p).val.left_inv hu.1.2]
      have hchain : (fderiv ℝ (ψ q) z').comp (fderiv ℝ T_M z) =
          (fderiv ℝ T_X (ψ p z)).comp (fderiv ℝ (ψ p) z) := by
        have h1 := fderiv_comp z hψq_diff hTM_diff
        have h2 := fderiv_comp z hTX_diffR hψp_diff
        exact h1.symm.trans (hev.fderiv_eq.trans h2)
      have hTX_fderiv : fderiv ℝ T_X (ψ p z) = (fderiv ℂ T_X (ψ p z)).restrictScalars ℝ :=
        hTX_diffC.fderiv_restrictScalars ℝ
      have hstep : fderiv ℝ (ψ q) z' (fderiv ℝ T_M z w) =
          (jacMat (eX p) (eX q) (ψ p z)).mulVec (fderiv ℝ (ψ p) z w) := by
        have hc := DFunLike.congr_fun hchain w
        simp only [ContinuousLinearMap.comp_apply, hTX_fderiv,
          ContinuousLinearMap.coe_restrictScalars'] at hc
        rw [hc]
        have htoLin : Matrix.toLin' (jacMat (eX p) (eX q) (ψ p z)) =
            (fderiv ℂ T_X (ψ p z)).toLinearMap := by
          simp [jacMat, T_X, Matrix.toLin'_toMatrix']
        have := DFunLike.congr_fun htoLin (fderiv ℝ (ψ p) z w)
        simpa [Matrix.toLin'_apply] using this.symm
      change (Matrix.toLin' Umat) (F p z w) = F q z' (fderiv ℝ T_M z w)
      simp only [F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Rmat, hstep]
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hUrel]
