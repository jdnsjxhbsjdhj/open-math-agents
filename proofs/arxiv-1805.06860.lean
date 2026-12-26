import OMAStatements.S_arxiv_1805_06860
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_1805_06860 MeasureTheory Complex
open scoped FourierTransform Real ContDiff

lemma sumdec (F : SchwartzMap ℝ ℂ) (k : ℕ) (α : ℝ) :
    Summable (fun m : ℤ => |(m:ℝ)+α|^k * ‖F ((m:ℝ)+α)‖) := by
  refine .of_norm_bounded_eventually (((Real.summable_one_div_int_add_rpow α 2).2 one_lt_two).mul_left
    (SchwartzMap.seminorm ℂ (k+2) 0 F)) ?_
  filter_upwards [Filter.eventually_cofinite_ne ⌊-α⌋] with m hm
  have h := SchwartzMap.norm_pow_mul_le_seminorm ℂ F (k+2) ((m:ℝ)+α)
  have : 0 < |(m:ℝ)+α| := abs_pos.2 fun e => hm (by rw [← eq_neg_of_add_eq_zero_left e, Int.floor_intCast])
  rw [Real.norm_of_nonneg (by positivity), mul_one_div, Real.rpow_two, le_div_iff₀ (by positivity)]
  rw [Real.norm_eq_abs, pow_add] at h
  linarith

lemma ne1 (t : ℝ) : ‖eChar t‖ = 1 := by simp [eChar, norm_exp]

lemma eadd (a b : ℝ) : eChar (a+b) = eChar a * eChar b := by
  unfold eChar; rw [← exp_add]; push_cast; ring_nf

lemma econj (a : ℝ) : star (eChar a) = eChar (-a) := by simp [eChar, ← exp_conj, map_ofNat]

lemma quasi (α : ℝ) (f : SchwartzMap ℝ ℂ) : Quasiperiodic α (blochProj α f) := fun x k => by
  unfold blochProj
  rw [← (Equiv.subRight k).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [Equiv.subRight_apply, ← mul_assoc, ← eadd]
  push_cast; ring_nf

lemma fint (g : ℝ → ℂ) (y : ℝ) : 𝓕 g y = ∫ x : ℝ, eChar (-(x*y)) * g x := by
  simp [Real.fourier_real_eq_integral_exp_smul, eChar]; congr 1 with v : 1; ring_nf

lemma sF (α : ℝ) (f : SchwartzMap ℝ ℂ) : Summable (fun m : ℤ => ‖𝓕 (f : ℝ → ℂ) (m + α)‖) := by
  simpa [SchwartzMap.fourier_coe] using sumdec (𝓕 f) 0 α

lemma poisson (α : ℝ) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    blochProj α f x = ∑' m : ℤ, 𝓕 (f : ℝ → ℂ) (m + α) * eChar ((m + α) * x) := by
  have hg : ∀ y, 𝓕 (fun y => eChar (α*(x-y)) * f y) y = eChar (α*x) * 𝓕 (f : ℝ → ℂ) (y+α) := fun y => by
    simp only [fint, ← integral_const_mul, ← mul_assoc, ← eadd]; congr 1 with v : 1; ring_nf
  unfold blochProj
  refine (tsum_congr fun n => ?_).trans ((Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (by unfold eChar; fun_prop) one_lt_two ((Asymptotics.isBigO_of_le _ fun y => by simp [ne1]).trans
    (f.isBigO_cocompact_rpow (-2))) (((sF α f).of_norm.mul_left _).congr fun n => (hg n).symm) x).trans
    (tsum_congr fun n => ?_))
  · ring_nf
  · rw [hg, fourier_coe_apply, add_mul, eadd]; unfold eChar; push_cast; ring_nf

lemma smooth (α : ℝ) (f : SchwartzMap ℝ ℂ) : ContDiff ℝ ∞ (blochProj α f) := by
  have d : ∀ (c a : ℂ) (n : ℕ), iteratedDeriv n (fun x : ℝ => a * cexp (c * x)) =
      fun x : ℝ => a * c^n * cexp (c * x) := fun c a n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iteratedDeriv_succ, ih]; funext y
      rw [(((hasDerivAt_id' y).ofReal_comp.const_mul c).cexp.const_mul _).deriv]; push_cast; ring
  have e : blochProj α f = fun x : ℝ => ∑' m : ℤ, 𝓕 (f : ℝ → ℂ) (m + α) * cexp (2 * π * I * ((m + α : ℝ) : ℂ) * x) := by
    funext x; rw [poisson]; congr 1 with m : 1; rw [eChar]; push_cast; ring_nf
  rw [e]
  refine contDiff_tsum (v := fun k (m : ℤ) => |2*π|^k * (|(m:ℝ)+α|^k * ‖𝓕 (f : ℝ → ℂ) (m + α)‖))
    (fun m => contDiff_const.mul (contDiff_const.mul ofRealCLM.contDiff).cexp)
    (fun k _ => (sumdec (𝓕 f) k α).mul_left _) fun k m x _ => ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, d]
  simp [norm_exp, abs_mul, mul_pow, -ofReal_add]; linarith

lemma bdd (α : ℝ) (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    ‖blochProj α f x‖ ≤ ∑' m : ℤ, ‖𝓕 (f : ℝ → ℂ) (m + α)‖ := by
  rw [poisson]; exact (norm_tsum_le_tsum_norm (by simpa [ne1] using sF α f)).trans_eq (by simp [ne1])

lemma recover (f : SchwartzMap ℝ ℂ) (x : ℝ) :
    ∫ β in Set.Ico (0 : ℝ) 1, blochProj β f x = f x := by
  unfold blochProj
  rw [← integral_tsum_of_summable_integral_norm (fun m => (Continuous.integrableOn_Icc
    (by unfold eChar; fun_prop)).mono_set Set.Ico_subset_Icc_self)
    (by simpa [ne1, add_comm] using sumdec f 0 x), tsum_eq_single 0]
  · simp [eChar]
  intro m hm
  have : ∀ β : ℝ, eChar (-(m:ℝ) * β) = cexp (((-m:ℤ):ℂ) * (2 * π * I) * β) := fun β => by
    unfold eChar; push_cast; ring_nf
  rw [integral_mul_const, integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  simp only [this]
  rw [integral_exp_mul_complex (by simp [hm, Real.pi_ne_zero]), ofReal_one, mul_one, exp_int_mul_two_pi_mul_I]
  simp

lemma unfold1 (α : ℝ) (f g : SchwartzMap ℝ ℂ) :
    innerR (blochProj α f) g = innerAlpha (blochProj α f) (blochProj α g) := by
  have hi : Integrable (fun x => blochProj α f x * star (g x)) :=
    (conjCLE.toContinuousLinearMap.integrable_comp g.integrable).bdd_mul
      (smooth α f).continuous.aestronglyMeasurable (.of_forall (bdd α f))
  have A := hi.hasSum_intervalIntegral_comp_add_int
  have B := hi.norm.hasSum_intervalIntegral_comp_add_int
  simp only [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc] at A B
  rw [innerR, ← A.tsum_eq, integral_tsum_of_summable_integral_norm
    (fun n : ℤ => (hi.comp_add_right (n:ℝ)).integrableOn) B.summable]
  refine integral_congr_ae (.of_forall fun x => ?_)
  have e : ∀ n : ℤ, blochProj α f (x+n) * star (g (x+n)) =
      blochProj α f x * star (eChar (-(n:ℝ)*α) * g (x+n)) := fun n => by
    rw [quasi, star_mul', econj]; ring_nf
  simp only [e, tsum_mul_left, ← tsum_star]
  rfl

lemma cj (a b : ℝ → ℂ) : innerR a b = star (innerR b a) := by
  rw [innerR, innerR, star_def, ← integral_conj]; congr 1 with x : 1; simp [mul_comm]

lemma pr (α : ℝ) (f g : SchwartzMap ℝ ℂ) :
    innerR f (blochProj α g) = ∑' m : ℤ, 𝓕 (f : ℝ → ℂ) (m + α) * star (𝓕 (g : ℝ → ℂ) (m + α)) := by
  simp only [innerR, poisson α g, tsum_star, star_mul', econj, ← tsum_mul_left]
  rw [← integral_tsum_of_summable_integral_norm]
  · congr 1 with m : 1
    rw [fint f, ← integral_mul_const]
    congr 1 with x : 1
    ring_nf
  · exact fun m => f.integrable.mul_bdd (c := ‖𝓕 (g : ℝ → ℂ) (m + α)‖)
      (Continuous.aestronglyMeasurable (by unfold eChar; fun_prop)) (.of_forall fun x => by simp [ne1])
  · simpa [ne1, integral_mul_const] using (sF α g).mul_left (∫ x, ‖f x‖)

lemma parse (α : ℝ) (f g : SchwartzMap ℝ ℂ) :
    innerR (blochProj α f) g = ∑' m : ℤ, 𝓕 (f : ℝ → ℂ) (m + α) * star (𝓕 (g : ℝ → ℂ) (m + α)) := by
  rw [cj, pr, tsum_star]; congr 1 with m : 1; simp [mul_comm]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_1805_06860.main := by
  intro α f g
  exact ⟨OMA_H_S.quasi α f, OMA_H_S.smooth α f,
    ((OMA_H_S.smooth α f).continuous.norm.pow 2).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self,
    OMA_H_S.poisson α f, OMA_H_S.recover f, (OMA_H_S.parse α f g).trans (OMA_H_S.pr α f g).symm,
    OMA_H_S.unfold1 α f g, OMA_H_S.parse α f g⟩
