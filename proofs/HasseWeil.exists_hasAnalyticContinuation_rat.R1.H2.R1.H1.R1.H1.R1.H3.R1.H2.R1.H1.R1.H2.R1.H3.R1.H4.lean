import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @drdedge

/-!
# The holomorphic ideal series and its Fourier expansion

Use the asymptotic count of ideals to obtain a summable majorant
on every half-plane of positive height. This gives holomorphy by
locally uniform convergence. Group the terms by their absolute
norms to identify the Fourier series.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8267da04f4b74732b465dac9e7501dce0d7566bb/proofs/HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R1.H1.R1.H1.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.lean

namespace RealHecke

open Filter NumberField UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup MeasureTheory
open scoped Classical Topology ModularForm MatrixGroups UpperHalfPlane nonZeroDivisors Manifold
noncomputable section

def rtSeries {F : Subfield ℂ} [NumberField F] (χ : Ideal (𝓞 F) → ℂ) (τ : ℍ) : ℂ :=
  ∑' J : Ideal (𝓞 F), χ J * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) *
    (Ideal.absNorm J : ℂ))

private lemma rt_pseries (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    Summable (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)) := by
  let C := fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)
  have hC (n : ℕ) : 0 ≤ C n := Nat.cast_nonneg _
  have hlim : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, C k) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [C, Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hL : LSeriesSummable (fun n => (C n : ℂ)) (s : ℂ) := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_ hC zero_le_one hs
    exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
      (a := dedekindZeta_residue K) (by simpa using hlim)
  unfold LSeriesSummable at hL
  let F := fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)
  have hF : Summable F := by
    refine (summable_partition (f := F)
      (s := fun n : ℕ => {I : Ideal (𝓞 K) | Ideal.absNorm I = n})
      (fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun I => ⟨Ideal.absNorm I, rfl, fun _ hn => Eq.symm hn⟩)).2 ⟨?_, ?_⟩
    · intro n
      letI : Finite {I : Ideal (𝓞 K) | Ideal.absNorm I = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      exact Summable.of_finite
    · refine hL.norm.congr fun n => ?_
      letI : Finite {I : Ideal (𝓞 K) | Ideal.absNorm I = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      trans (∑' _ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, (n : ℝ) ^ (-s))
      · rw [LSeries.norm_term_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hC n),
          Complex.ofReal_re, tsum_const, nsmul_eq_mul, Real.rpow_neg (Nat.cast_nonneg n)]
        by_cases hn : n = 0
        · simp [hn, Real.zero_rpow (show s ≠ 0 from (zero_lt_one.trans hs).ne')]
        · simp only [if_neg hn, div_eq_mul_inv, C]
      · refine tsum_congr fun I => ?_
        change (n : ℝ) ^ (-s) = (Ideal.absNorm I.1 : ℝ) ^ (-s)
        rw [I.2]
  exact hF

section IdealSeries

variable {F : Subfield ℂ} [NumberField F] (χ : Ideal (𝓞 F) → ℂ)

private lemma rt_majorant (h0 : χ ⊥ = 0) (hb : ∀ J, ‖χ J‖ ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    ∃ D : Ideal (𝓞 F) → ℝ, Summable D ∧ ∀ (J : Ideal (𝓞 F)) (z : ℂ), t ≤ z.im →
      ‖χ J * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z *
        (Ideal.absNorm J : ℂ))‖ ≤ D J := by
  let u := Real.pi * t
  have hu : 0 < u := mul_pos Real.pi_pos ht
  refine ⟨_, (rt_pseries F 2 (by norm_num)).mul_left ((u^2)⁻¹), ?_⟩
  intro J z hz
  change _ ≤ (u^2)⁻¹ * (Ideal.absNorm J : ℝ) ^ (-(2 : ℝ))
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_two]
  by_cases hJ : J = ⊥
  · rw [hJ, h0, zero_mul, norm_zero]
    positivity
  let x := (Ideal.absNorm J : ℝ)
  have hx : 0 < x := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ))
  have he : (2 * (Real.pi : ℂ) * Complex.I * z * (Ideal.absNorm J : ℂ)).re =
      -(2 * Real.pi * z.im * x) := by
    simp [x, Complex.mul_re, Complex.mul_im] <;> ring
  rw [norm_mul, Complex.norm_exp, he]
  calc
    _ ≤ 1 * Real.exp (-(2 * Real.pi * z.im * x)) :=
      mul_le_mul_of_nonneg_right (hb J) (Real.exp_pos _).le
    _ ≤ Real.exp (-(u*x + u*x)) := by
      rw [one_mul, Real.exp_le_exp, neg_le_neg_iff]
      rw [show u*x + u*x = 2 * Real.pi * t * x by unfold u; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity)) hx.le
    _ ≤ _ := by
      rw [Real.exp_neg, Real.exp_add, ← mul_inv, ← mul_pow]
      have ha : u*x ≤ Real.exp (u*x) := by linarith [Real.add_one_le_exp (u*x)]
      apply inv_anti₀ (by positivity)
      rw [sq]
      exact mul_self_le_mul_self (mul_pos hu hx).le ha

lemma rt_summable (h0 : χ ⊥ = 0) (hb : ∀ J, ‖χ J‖ ≤ 1) (τ : ℍ) :
    Summable (fun J : Ideal (𝓞 F) => χ J * Complex.exp
      (2 * (Real.pi : ℂ) * Complex.I * (τ : ℂ) * (Ideal.absNorm J : ℂ))) := by
  obtain ⟨D,hD,hb'⟩ := rt_majorant χ h0 hb τ.im_pos
  exact hD.of_norm_bounded fun J => hb' J τ le_rfl

open scoped Manifold in
private lemma rt_holo (h0 : χ ⊥ = 0) (hb : ∀ J, ‖χ J‖ ≤ 1) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (rtSeries χ) := by
  intro τ
  let t := (τ : ℂ).im / 2
  have ht : 0 < t := half_pos τ.im_pos
  obtain ⟨D,hD,hd⟩ := rt_majorant χ h0 hb ht
  let U := {z : ℂ | t < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hτ : (τ : ℂ) ∈ U := half_lt_self τ.im_pos
  let f (J : Ideal (𝓞 F)) (z : ℂ) :=
    χ J * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * z * (Ideal.absNorm J : ℂ))
  have hdiff : DifferentiableOn ℂ (fun z => ∑' J, f J z) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm (F := f) hD ?_ hU ?_
    · intro J
      unfold f
      apply Differentiable.differentiableOn
      fun_prop
    · intro J z hz
      exact hd J z (le_of_lt hz)
  exact (hdiff.differentiableAt (hU.mem_nhds hτ)).mdifferentiableAt.comp τ
    (UpperHalfPlane.mdifferentiable_coe τ)

open scoped Manifold in
lemma rt_analytic (h0 : χ ⊥ = 0) (hb : ∀ J, ‖χ J‖ ≤ 1) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (rtSeries χ) ∧
      ∀ τ : ℍ, HasSum (fun n : ℕ =>
        (∑' J : {J : Ideal (𝓞 F) // Ideal.absNorm J = n}, χ J.1) *
          Function.Periodic.qParam 1 τ ^ n) (rtSeries χ τ) := by
  refine ⟨rt_holo χ h0 hb,fun τ => ?_⟩
  have hs := (rt_summable χ h0 hb τ).hasSum
  refine (hs.tsum_fiberwise (fun J => Ideal.absNorm J)).congr_fun fun n => ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun J => ?_
  have hJ : Ideal.absNorm J.1 = n := J.2
  rw [hJ, Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  apply congrArg (fun z : ℂ => χ J.1 * Complex.exp z)
  ring

end IdealSeries

end

end RealHecke

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 :=
  fun _ _ χ => RealHecke.rt_analytic χ
