import OMAStatements.S_mo_95119
import Mathlib

namespace OMA.P_mo_95119

open OMA.S_mo_95119

lemma hInner_mulVec_left {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :
    hInner (U.mulVec u) (U.mulVec v) = hInner u ((U.conjTranspose * U).mulVec v) := by
  calc hInner (U.mulVec u) (U.mulVec v)
      = ∑ i, ∑ k, ∑ j, (star (U i j) * star (u j)) * (U i k * v k) := by
          simp only [hInner, Matrix.mulVec, dotProduct, star_sum, star_mul',
            Finset.sum_mul, Finset.mul_sum]
    _ = ∑ k, ∑ i, ∑ j, (star (U i j) * star (u j)) * (U i k * v k) := Finset.sum_comm
    _ = ∑ k, ∑ j, ∑ i, (star (U i j) * star (u j)) * (U i k * v k) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, (star (U i j) * star (u j)) * (U i k * v k) := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, star (u j) * (star (U i j) * U i k * v k) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
    _ = hInner u ((U.conjTranspose * U).mulVec v) := by
          simp only [hInner, Matrix.mulVec, dotProduct, Matrix.mul_apply,
            Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]

lemma normSq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma mobius_im (τ : ℂ) (a b p q : ℝ) (hdet : a * q - b * p = 1) (hd : (p : ℂ) * τ + q ≠ 0) :
    (((a : ℂ) * τ + b) / ((p : ℂ) * τ + q)).im = τ.im / ‖(p : ℂ) * τ + q‖ ^ 2 := by
  have hns : 0 < Complex.normSq ((p : ℂ) * τ + q) := Complex.normSq_pos.mpr hd
  rw [Complex.div_im, ← Complex.normSq_eq_norm_sq]
  have hre_num : ((a : ℂ) * τ + b).re = a * τ.re + b := by simp
  have him_num : ((a : ℂ) * τ + b).im = a * τ.im := by simp
  have hre_den : ((p : ℂ) * τ + q).re = p * τ.re + q := by simp
  have him_den : ((p : ℂ) * τ + q).im = p * τ.im := by simp
  rw [hre_num, him_num, hre_den, him_den]
  field_simp [ne_of_gt hns]
  linear_combination τ.im * hdet

end OMA.P_mo_95119

open OMA.P_mo_95119 OMA.S_mo_95119 in
theorem OMA.solution : type_of% @OMA.S_mo_95119.main := by
  intro n U V c τ₁ τ₂ a b p q
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      ext i j
      have hev := h (Pi.single i 1) (Pi.single j 1)
      rw [hInner_mulVec_left] at hev
      simp only [hInner, Pi.single_apply, Matrix.mulVec, dotProduct, Matrix.one_apply] at hev
      by_cases hij : i = j
      · subst hij; simpa [Matrix.one_apply] using hev
      · simpa [Matrix.one_apply, hij, eq_comm] using hev
    · intro h u v
      rw [hInner_mulVec_left, h, Matrix.one_mulVec]
  · intro hn hU
    have hsmul : (c • U).conjTranspose * (c • U) = (star c * c) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hU]
    rw [hsmul]
    let i0 : Fin n := ⟨0, hn⟩
    constructor
    · intro h
      have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i0 i0) h
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      have hre : ‖c‖ ^ 2 = 1 := by
        have := congrArg Complex.re h00
        rw [normSq_eq_re_im]
        simpa [Complex.mul_re, sq] using this
      nlinarith [norm_nonneg c]
    · intro hnorm
      have hcc : star c * c = 1 := by
        apply Complex.ext
        · have : ‖c‖ ^ 2 = 1 := by rw [hnorm]; norm_num
          rw [normSq_eq_re_im] at this
          simpa [Complex.mul_re, sq] using this
        · simp [Complex.mul_im]; ring
      rw [hcc, one_smul]
  · intro hn hU hV heq
    subst heq
    have hsmul : (c • V).conjTranspose * (c • V) = (star c * c) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hV]
    rw [hsmul] at hU
    let i0 : Fin n := ⟨0, hn⟩
    have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i0 i0) hU
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    have hre : ‖c‖ ^ 2 = 1 := by
      have := congrArg Complex.re h00
      rw [normSq_eq_re_im]
      simpa [Complex.mul_re, sq] using this
    nlinarith [norm_nonneg c]
  · intro hy1 hy2
    have hden_pos : 0 < 4 * τ₁.im * τ₂.im := by positivity
    have hid : bksNormSq τ₁ τ₂ = 1 + ‖τ₂ - τ₁‖ ^ 2 / (4 * τ₁.im * τ₂.im) := by
      unfold bksNormSq
      rw [normSq_eq_re_im, normSq_eq_re_im]
      simp only [Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      field_simp [ne_of_gt hden_pos]
      ring
    refine ⟨hid, ?_, ?_⟩
    · rw [hid]; have : 0 ≤ ‖τ₂ - τ₁‖ ^ 2 / (4 * τ₁.im * τ₂.im) := by positivity
      linarith
    · rw [hid]
      constructor
      · intro h
        have h0 : ‖τ₂ - τ₁‖ ^ 2 / (4 * τ₁.im * τ₂.im) = 0 := by linarith
        have hns : ‖τ₂ - τ₁‖ ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right (ne_of_gt hden_pos)
        have hnorm0 : ‖τ₂ - τ₁‖ = 0 := by nlinarith [norm_nonneg (τ₂ - τ₁)]
        exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
      · intro heq; subst heq; simp
  · unfold bksNormSq
    rw [normSq_eq_re_im]
    simp; norm_num
  · intro hy1 hy2 hdet
    have hden_ne : ∀ τ : ℂ, 0 < τ.im → (p : ℂ) * τ + q ≠ 0 := fun τ hτ h0 => by
      have him := congrArg Complex.im h0
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at him
      have hp0 : p = 0 := (mul_eq_zero.mp him).resolve_right (ne_of_gt hτ)
      subst hp0
      have hre := congrArg Complex.re h0
      simp only [Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_re, Complex.zero_re] at hre
      subst hre; norm_num at hdet
    have hd1 : (p : ℂ) * τ₁ + q ≠ 0 := hden_ne τ₁ hy1
    have hd2 : (p : ℂ) * τ₂ + q ≠ 0 := hden_ne τ₂ hy2
    have hst : star (((a : ℂ) * τ₁ + b) / ((p : ℂ) * τ₁ + q)) =
        ((a : ℂ) * star τ₁ + b) / ((p : ℂ) * star τ₁ + q) := by
      simp [Complex.star_def, map_div₀, map_add, map_mul]
    have hds1 : (p : ℂ) * star τ₁ + q ≠ 0 := by
      have : star ((p : ℂ) * τ₁ + q) ≠ 0 := star_ne_zero.mpr hd1
      simpa [Complex.star_def, map_add, map_mul] using this
    have hdiff : ((a : ℂ) * τ₂ + b) / ((p : ℂ) * τ₂ + q) -
        star (((a : ℂ) * τ₁ + b) / ((p : ℂ) * τ₁ + q)) =
        (τ₂ - star τ₁) / (((p : ℂ) * τ₂ + q) * ((p : ℂ) * star τ₁ + q)) := by
      rw [hst, div_sub_div _ _ hd2 hds1]
      congr 1
      have hdetc : (a : ℂ) * (q : ℂ) - (b : ℂ) * (p : ℂ) = 1 := by exact_mod_cast hdet
      linear_combination (τ₂ - star τ₁) * hdetc
    unfold bksNormSq
    rw [hdiff, mobius_im τ₁ a b p q hdet hd1, mobius_im τ₂ a b p q hdet hd2]
    have hnst : ‖(p : ℂ) * star τ₁ + q‖ = ‖(p : ℂ) * τ₁ + q‖ := by
      have : (p : ℂ) * star τ₁ + q = star ((p : ℂ) * τ₁ + q) := by
        simp [Complex.star_def, map_add, map_mul]
      rw [this, Complex.star_def, Complex.norm_conj]
    rw [norm_div, norm_mul, hnst]
    have hn1 : ‖(p : ℂ) * τ₁ + q‖ ≠ 0 := norm_ne_zero_iff.mpr hd1
    have hn2 : ‖(p : ℂ) * τ₂ + q‖ ≠ 0 := norm_ne_zero_iff.mpr hd2
    field_simp [hn1, hn2, ne_of_gt hy1, ne_of_gt hy2]
    have hn2' : ‖τ₂ * (p : ℂ) + q‖ ≠ 0 := by rwa [mul_comm τ₂]
    exact mul_div_cancel_right₀ _ hn2'
