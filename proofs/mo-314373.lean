import OMAStatements.S_mo_314373
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_314373

lemma hd (k : ℤ) (t : ℝ) : HasDerivAt (u1Loop k) (u1Loop k t * ((k : ℂ) * Complex.I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => (k : ℝ) * s) (k : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul (k : ℝ)
  have h2 := (h1.ofReal_comp.mul_const Complex.I).cexp
  rw [Complex.ofReal_intCast] at h2
  exact h2

lemma ne0 (k : ℤ) (t : ℝ) : u1Loop k t ≠ 0 := Complex.exp_ne_zero _

lemma nrm (k : ℤ) (t : ℝ) : ‖u1Loop k t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma bps {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (J : E →ₗ[ℝ] E)
    (h : ∀ u v : E, inner ℝ (J u) (J v) = inner ℝ u v) (hJ : ∀ u : E, J (J u) = -u) (x y : E) :
    |inner ℝ x (J y)| ≤ (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 ∧
    (inner ℝ x (J y) = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 ↔ y = -J x) ∧
    (inner ℝ x (J y) = -((‖x‖ ^ 2 + ‖y‖ ^ 2) / 2) ↔ y = J x) := by
  have hn : ‖J y‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h]
  have h1 := norm_sub_sq_real x (J y)
  have h2 := norm_add_sq_real x (J y)
  rw [hn] at h1 h2
  have p1 := sq_nonneg ‖x - J y‖
  have p2 := sq_nonneg ‖x + J y‖
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ⟨fun e => ?_, fun e => ?_⟩,
    ⟨fun e => ?_, fun e => ?_⟩⟩
  · have h0 : ‖x - J y‖ ^ 2 = 0 := by linarith
    have h3 : x = J y := sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0))
    rw [h3, hJ, neg_neg]
  · have h3 : x - J y = 0 := by rw [e, map_neg, hJ]; simp
    rw [h3, norm_zero] at h1
    linarith
  · have h0 : ‖x + J y‖ ^ 2 = 0 := by linarith
    have h3 : x = -J y :=
      eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0))
    rw [h3, map_neg, hJ, neg_neg]
  · have h3 : x + J y = 0 := by rw [e, hJ]; simp
    rw [h3, norm_zero] at h2
    linarith

end OMA_Helpers

open OMA_Helpers OMA.S_mo_314373 in
theorem OMA.solution : type_of% @OMA.S_mo_314373.main := by
  refine ⟨fun E _ _ J h hJ x y => bps J h hJ x y, fun k m t => ⟨?_, ?_, ?_, ?_⟩, fun n hn => ?_⟩
  · unfold u1Loop
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨k, by push_cast; ring⟩
  · unfold u1Loop
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have e : ∀ s : ℝ, ‖deriv (u1Loop k) s‖ ^ 2 = (k : ℝ) ^ 2 := by
      intro s
      rw [(hd k s).deriv, norm_mul, nrm, norm_mul, Complex.norm_I, Complex.norm_intCast]
      simp
    simp only [e, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  · have e : ∀ s : ℝ, deriv (u1Loop k) s / u1Loop k s = (k : ℂ) * Complex.I := by
      intro s
      rw [(hd k s).deriv, mul_div_cancel_left₀ _ (ne0 k s)]
    simp only [e, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    ring
  · have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn
    exact ⟨by omega, by norm_num, by norm_num, by ring⟩
