import OMAStatements.S_mo_510832
import Mathlib

open OMA.S_mo_510832
open MeasureTheory Filter Complex
open scoped Topology ComplexConjugate

namespace OMA.P_mo_510832

lemma changeExp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : ContinuousOn f (Set.uIcc a b)) :
    (∫ u in Real.log a..Real.log b, f (Real.exp u)) =
      ∫ x in a..b, x⁻¹ • f x := by
  have hp (x : ℝ) (hx : x ∈ Set.uIcc a b) : 0 < x :=
    (lt_min ha hb).trans_le hx.1
  have hc : ContinuousOn (fun x => x⁻¹ • f x) (Set.uIcc a b) :=
    (continuousOn_id.inv₀ fun x hx => (hp x hx).ne').smul hf
  have hm := Real.exp_monotone.mapsTo_uIcc (a := Real.log a) (b := Real.log b)
  rw [Real.exp_log ha, Real.exp_log hb] at hm
  have h := intervalIntegral.integral_deriv_smul_comp'
    (fun x (_ : x ∈ Set.uIcc (Real.log a) (Real.log b)) => Real.hasDerivAt_exp x)
    Real.continuous_exp.continuousOn (hc.mono hm.image_subset)
  simpa [Function.comp_def, Real.exp_log ha, Real.exp_log hb, smul_smul,
    mul_inv_cancel₀ (Real.exp_pos _).ne'] using h

lemma sqrtExp {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x : ℂ) = Complex.exp ((Real.log x : ℂ) * (1 / 2)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, Complex.ofReal_exp]
  push_cast
  rfl

lemma mellinFactor {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (x : ℂ) ^ (-(1 / 2 : ℂ) - I * (t : ℂ)) =
      (Real.sqrt x : ℂ)⁻¹ * Complex.exp (-I * (t : ℂ) * (Real.log x : ℂ)) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le,
    sqrtExp hx, ← Complex.exp_neg, ← Complex.exp_add]
  congr 1
  ring

noncomputable def wave (d u : ℝ) : ℂ := Complex.exp (I * (d : ℂ) * (u : ℂ))

noncomputable def denom (d : ℝ) : ℂ := 1 / 2 + I * (d : ℂ)

noncomputable def kernel (d T : ℝ) : ℂ :=
  ((2 * T : ℝ) : ℂ)⁻¹ * ∫ u in (-T)..T, wave d u

lemma waveNorm (d u : ℝ) : ‖wave d u‖ = 1 := by
  rw [wave, mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]

lemma kernelLimit (d : ℝ) :
    Tendsto (kernel d) atTop (𝓝 (if d = 0 then 1 else 0)) := by
  by_cases hd : d = 0
  · subst d
    simp only [if_pos rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have hne : ((2 * T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show 2 * T ≠ 0 by positivity)
    simp only [kernel, wave, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, sub_neg_eq_add, ← two_mul,
      inv_mul_cancel₀ hne, if_true]
  · rw [if_neg hd]
    let c : ℂ := I * (d : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hd)
    have hi (T : ℝ) : (∫ u in (-T)..T, wave d u) = wave d T / c - wave d (-T) / c := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro u hu
        have h := (((hasDerivAt_id u).ofReal_comp.const_mul c).cexp.div_const c)
        simpa only [id_eq, ofReal_one, mul_one, mul_div_cancel_right₀ _ hc, c, wave] using h
      · exact (by unfold wave; fun_prop : Continuous (wave d)).intervalIntegrable _ _
    have hz : Tendsto (fun T : ℝ => (2 * T)⁻¹ * (2 / ‖c‖)) atTop (𝓝 0) := by
      simpa [mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        (tendsto_inv_atTop_zero : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0)).mul_const
          ((2 : ℝ)⁻¹ * (2 / ‖c‖))
    apply squeeze_zero_norm' _ hz
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [kernel, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hi]
    gcongr
    calc
      ‖wave d T / c - wave d (-T) / c‖ ≤ ‖wave d T / c‖ + ‖wave d (-T) / c‖ := norm_sub_le _ _
      _ = 2 / ‖c‖ := by rw [norm_div, norm_div, waveNorm, waveNorm, ← add_div]; norm_num

lemma correlation (S : Finset ℝ) (τ : ℝ) :
    Tendsto (fun T : ℝ => autocorr (explicitSum S) T τ) atTop
      (𝓝 (∑ i ∈ S, wave i τ / ((1 / 4 : ℂ) + (i : ℂ) ^ 2))) := by
  classical
  let C (i j : ℝ) := wave i τ / (denom i * conj (denom j))
  have he (i j u : ℝ) :
      wave i (u + τ) / denom i * conj (wave j u / denom j) =
        C i j * wave (i - j) u := by
    rw [map_div₀, div_mul_div_comm]
    unfold C wave
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_add,
      Complex.ofReal_sub]
    rw [show I * (↑i : ℂ) * (↑u + ↑τ) + -I * (↑j : ℂ) * ↑u =
      I * (↑i : ℂ) * ↑τ + I * (↑i - ↑j : ℂ) * ↑u by ring, Complex.exp_add]
    ring
  have hs (T : ℝ) : autocorr (explicitSum S) T τ =
      ∑ i ∈ S, ∑ j ∈ S, C i j * kernel (i - j) T := by
    have H (i j : ℝ) : Continuous (fun u => C i j * wave (i - j) u) := by
      unfold wave
      fun_prop
    simp only [autocorr, explicitSum, map_sum, Finset.sum_mul]
    simp only [Finset.mul_sum]
    change _ * (∫ u in (-T)..T, ∑ i ∈ S, ∑ j ∈ S,
      wave i (u + τ) / denom i * conj (wave j u / denom j)) = _
    simp only [he]
    rw [intervalIntegral.integral_finsetSum
      (fun i _ => (continuous_finsetSum _ (fun j _ => H i j)).intervalIntegrable _ _),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [intervalIntegral.integral_finsetSum (fun j _ => (H i j).intervalIntegrable _ _),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [intervalIntegral.integral_const_mul]
    unfold kernel
    ring
  have h := tendsto_finsetSum S (fun i _ => tendsto_finsetSum S
    (fun j _ => (kernelLimit (i - j)).const_mul (C i j)))
  have hl (i : ℝ) (hi : i ∈ S) :
      (∑ j ∈ S, C i j * (if i - j = 0 then 1 else 0)) =
        wave i τ / ((1 / 4 : ℂ) + (i : ℂ) ^ 2) := by
    rw [Finset.sum_eq_single i]
    · simp only [sub_self, if_pos, mul_one]
      unfold C denom
      congr 1
      simp only [map_add, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I, Complex.conj_ofReal]
      linear_combination -(i : ℂ)^2 * Complex.I_sq
    · intro j _ hji
      simp [sub_eq_zero, Ne.symm hji]
    · exact fun hn => (hn hi).elim
  rw [Finset.sum_congr rfl hl] at h
  exact h.congr fun T => (hs T).symm

end OMA.P_mo_510832

open OMA.P_mo_510832

theorem OMA.solution : type_of% @OMA.S_mo_510832.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, correlation⟩
  · intro x γ hx
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le, sqrtExp hx,
      show (Real.log x : ℂ) * (1 / 2 + I * (γ : ℂ)) =
        (Real.log x : ℂ) * (1 / 2) + I * (γ : ℂ) * (Real.log x : ℂ) by ring,
      Complex.exp_add, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  · intro α γ
    have hn (u : ℝ) : ‖critMode α γ u‖ = Real.exp ((1 / 2 - α) * u) := by
      simp [critMode, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro h
      have hh := Real.exp_injective ((hn 1).symm.trans ((h 1).trans Real.exp_zero.symm))
      linarith
    · intro h u
      rw [hn, h, sub_self, zero_mul, Real.exp_zero]
    · rintro ⟨M, hM⟩
      by_contra h
      have hne : 1 / 2 - α ≠ 0 := by intro hh; apply h; linarith
      have hle := hM (Real.log (max M 0 + 1) / (1 / 2 - α))
      rw [hn, mul_div_cancel₀ _ hne, Real.exp_log (by positivity)] at hle
      linarith [le_max_left M 0]
    · intro h
      exact ⟨1, fun u => by rw [hn, h, sub_self, zero_mul, Real.exp_zero]⟩
  · intro f a b ha hb hf
    simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using changeExp ha hb hf
  · intro g t a b ha hb hg
    let f (x : ℝ) := g x * (x : ℂ) ^ (-(1 / 2 : ℂ) - I * (t : ℂ))
    have hf : ContinuousOn f (Set.uIcc a b) :=
      hg.mul (fun x hx => (Complex.continuousAt_ofReal_cpow_const x _
        (Or.inr ((lt_min ha hb).trans_le hx.1).ne')).continuousWithinAt)
    refine Eq.trans (intervalIntegral.integral_congr fun u _ => ?_) (changeExp ha hb hf |>.trans ?_)
    · dsimp only [f]
      rw [mellinFactor (Real.exp_pos u), Real.log_exp, div_eq_mul_inv, mul_assoc]
    · apply intervalIntegral.integral_congr
      intro x hx
      change x⁻¹ • f x = f x / (x : ℂ)
      rw [Complex.real_smul, ofReal_inv, div_eq_mul_inv, mul_comm]
  · intro x γ hx
    simpa [Complex.ofReal_inv, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      (((Real.hasDerivAt_log hx.ne').ofReal_comp.const_mul (I * (γ : ℂ))).cexp)
