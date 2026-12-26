import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H4

open OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1
open MeasureTheory Set Filter Complex
open scoped Topology Interval ArithmeticFunction

noncomputable section

def zetaOn (σ t : ℝ) : ℂ := riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)

def tail (t : ℝ) : ℝ :=
  ∫ σ in Ioi (2 : ℝ), Real.log ‖zetaOn σ t‖

private lemma sum_inverse_square :
    (∑' n : ℕ, ((n : ℝ) + 2) ^ (-(2 : ℝ))) ≤ 2 / 3 := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hsum : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ (2 : ℕ)) := by
    have h' := (Complex.summable_one_div_nat_cpow.mpr hs).comp_injective
      (f := fun n : ℕ => 1 / (n : ℂ) ^ (2 : ℂ)) Nat.succ_injective
    simpa [Function.comp_def, Nat.cast_succ, Complex.cpow_two] using h'
  have h : (Real.pi : ℂ) ^ (2 : ℕ) / 6 =
      ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ (2 : ℕ) := by
    simpa only [riemannZeta_two, Complex.cpow_two] using zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hshift := (summable_nat_add_iff 1).mpr hsum
  rw [hsum.tsum_eq_zero_add] at h
  have hreal := congrArg Complex.re h
  rw [Complex.add_re, Complex.re_tsum hshift] at hreal
  have hn (n : ℕ) :
      (1 / (↑(n + 1) + 1 : ℂ) ^ (2 : ℕ)).re = ((n : ℝ) + 2) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    push_cast
    rw [add_assoc]
    have hc : (n : ℂ) + (1 + 1) = (((n : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re,
      one_div]
  simp_rw [hn] at hreal
  norm_num [← Complex.ofReal_pow, ← Complex.ofReal_div] at hreal
  have heq : (∑' n : ℕ, ((n : ℝ) + 2) ^ (-(2 : ℝ))) = Real.pi ^ 2 / 6 - 1 := by
    have hterm (n : ℕ) : ((n : ℝ) + 2) ^ (-(2 : ℝ)) = (((n : ℝ) + 2)^2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), Real.rpow_two]
    simp_rw [hterm]
    linarith only [hreal]
  rw [heq]
  nlinarith [Real.pi_pos, Real.pi_lt_d2,
    mul_nonneg Real.pi_pos.le (sub_nonneg.mpr Real.pi_lt_d2.le)]

private lemma log_zeta_abs {s : ℂ} (hs : 2 ≤ s.re) :
    |Real.log ‖riemannZeta s‖| ≤ (2 / 3) * Real.exp ((2 - s.re) * Real.log 2) := by
  have h1 : 1 < s.re := by linarith
  rw [← riemannZeta_eq_exp_LSeries h1, Complex.norm_exp, Real.log_exp]
  rw [LSeries_def₀ (by simp)]
  let f (n : ℕ) : ℂ := (Λ (n + 2) / Real.log (n + 2) : ℂ) / ((n : ℂ) + 2) ^ s
  let g (n : ℕ) : ℝ := ((n : ℝ) + 2) ^ (-(2 : ℝ))
  let c : ℝ := Real.exp ((2 - s.re) * Real.log 2)
  have hg : Summable g := by
    have hh := (Real.summable_nat_rpow.mpr (by norm_num : -(2 : ℝ) < -1)).comp_injective
      (f := fun n : ℕ => (n : ℝ) ^ (-(2 : ℝ))) (show Function.Injective (fun n : ℕ => n + 2) from fun _ _ h => Nat.add_right_cancel h)
    simpa [g, Function.comp_def, Nat.cast_add] using hh
  have hb (n : ℕ) : ‖f n‖ ≤ c * g n := by
    let x : ℝ := (n : ℝ) + 2
    have hx : 2 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hxp : 0 < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    have hvm : Λ (n + 2) ≤ Real.log x := by
      simpa [x, Nat.cast_add] using (ArithmeticFunction.vonMangoldt_le_log (n := n + 2))
    have hg0 : 0 ≤ g n := by dsimp [g]; positivity
    have hpow : x ^ (2 - s.re) ≤ c := by
      dsimp [c]
      rw [Real.rpow_def_of_pos hxp, Real.exp_le_exp]
      simpa only [mul_comm (Real.log 2)] using
        mul_le_mul_of_nonpos_right (Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx) (by linarith : 2 - s.re ≤ 0)
    have hm : ‖(Λ (n + 2) / Real.log (n + 2) : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
      exact (div_le_one hlog).mpr hvm
    have hden : ‖((n : ℂ) + 2) ^ s‖ = x ^ s.re := by
      rw [show (n : ℂ) + 2 = (x : ℂ) by simp [x],
        Complex.norm_cpow_eq_rpow_re_of_nonneg hxp.le (by linarith)]
    calc
      ‖f n‖ ≤ 1 / x ^ s.re := by
        dsimp [f]
        rw [norm_div, hden]
        exact div_le_div_of_nonneg_right hm (by positivity)
      _ = x ^ (2 - s.re) * g n := by
        change 1 / x ^ s.re = x ^ (2 - s.re) * x ^ (-(2 : ℝ))
        rw [← Real.rpow_add hxp, show 2 - s.re + -(2 : ℝ) = -s.re by ring,
          Real.rpow_neg hxp.le, one_div]
      _ ≤ c * g n := mul_le_mul_of_nonneg_right hpow hg0
  have hcg : Summable (fun n => c * g n) := hg.mul_left c
  have hfnorm : Summable (fun n => ‖f n‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) hb hcg
  have hf := hfnorm.of_norm
  have hfull : Summable (fun n : ℕ => (Λ n / Real.log n : ℂ) / (n : ℂ) ^ s) := by
    apply (summable_nat_add_iff 2).mp
    simpa [f, Nat.cast_add] using hf
  rw [hfull.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hfull).tsum_eq_zero_add]
  have hz : (Λ 0 : ℝ) = 0 := by simp
  have ho : (Λ 1 : ℝ) = 0 := by simp
  simp only [hz, ho, Complex.ofReal_zero, zero_div, zero_add]
  simp only [show ∀ n : ℕ, n + 1 + 1 = n + 2 by omega, Nat.cast_add, Nat.cast_ofNat]
  change |(∑' n, f n).re| ≤ (2 / 3) * c
  calc
    |(∑' n, f n).re| ≤ ‖∑' n, f n‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' n, ‖f n‖ := norm_tsum_le_tsum_norm hfnorm
    _ ≤ ∑' n, c * g n := hfnorm.tsum_le_tsum hb hcg
    _ = c * ∑' n, g n := tsum_mul_left
    _ ≤ (2 / 3) * c := by
      rw [mul_comm (2 / 3 : ℝ) c]
      exact mul_le_mul_of_nonneg_left sum_inverse_square (Real.exp_pos _).le

private lemma tail_bound (T : ℝ) :
    IntegrableOn (fun σ => Real.log ‖zetaOn σ T‖) (Ioi 2) ∧ |tail T| ≤ 1 := by
  let f (σ : ℝ) := Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖
  let g (σ : ℝ) := (2 / 3 : ℝ) * Real.exp ((2 - σ) * Real.log 2)
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he4 : Real.exp (2 * Real.log 2) = 4 := by
    rw [← show Real.log ((2 : ℝ) ^ (2 : ℕ)) = 2 * Real.log 2 by simp [Real.log_pow],
      Real.exp_log (by positivity)]
    norm_num
  have hg_exp (x : ℝ) : g x = (8 / 3 : ℝ) * Real.exp (-(Real.log 2) * x) := by
    dsimp [g]
    rw [show (2 - x) * Real.log 2 = 2 * Real.log 2 + -(Real.log 2) * x by ring,
      Real.exp_add, he4]
    ring
  have hg : IntegrableOn g (Ioi 2) := by
    rw [show g = fun x => (8 / 3 : ℝ) * Real.exp (-(Real.log 2) * x) from funext hg_exp]
    exact (integrableOn_exp_mul_Ioi (neg_neg_of_pos hlog) 2).const_mul _
  have hb (x : ℝ) (hx : x ∈ Ioi 2) : |f x| ≤ g x := by
    have h := hx
    change 2 < x at h
    simpa [f, g] using
      (log_zeta_abs (s := (x : ℂ) + (T : ℂ) * Complex.I) (by simpa using h.le))
  have hm : ContinuousOn f (Ioi 2) := by
    intro x hx
    have hx' : 2 < x := hx
    have hζ : ContinuousAt (fun x : ℝ => riemannZeta ((x : ℂ) + (T : ℂ) * Complex.I)) x := by
      apply (differentiableAt_riemannZeta ?_).continuousAt.comp
      · fun_prop
      · intro h
        have h' := congrArg Complex.re h
        simp at h'
        linarith
    apply ContinuousAt.continuousWithinAt
    exact hζ.norm.log (norm_ne_zero_iff.mpr
      (riemannZeta_ne_zero_of_one_le_re (by simpa using (show (1 : ℝ) ≤ x by linarith))))
  have hae := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (2 : ℝ)))
  have hf : IntegrableOn f (Ioi 2) :=
    hg.mono' (hm.aestronglyMeasurable measurableSet_Ioi) (hae.mono fun x hx => by simpa using hb x hx)
  refine ⟨hf, ?_⟩
  change |∫ x in Ioi 2, f x| ≤ 1
  calc
    |∫ x in Ioi 2, f x| ≤ ∫ x in Ioi 2, |f x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in Ioi 2, g x := integral_mono_ae hf.abs hg (hae.mono hb)
    _ = (2 / 3 : ℝ) / Real.log 2 := by
      simp_rw [hg_exp]
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hlog)]
      have he : Real.exp (-(Real.log 2) * 2) = 4⁻¹ := by
        rw [neg_mul, mul_comm (Real.log 2), Real.exp_neg, he4]
      rw [he]
      ring
    _ ≤ 1 := (div_le_one hlog).mpr (by linarith [Real.log_two_gt_d9])

end

end OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H4

open OMA.P_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1_H4 in
theorem OMA.solution : OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H1_R1.H4 := by
  exact tail_bound
