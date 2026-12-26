import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2.H1`:
`∀ t : ℝ, 100 ≤ t → t ≤ Real.exp 40 → |Chebyshev.psi t - t| ≤ Real.sqrt t`.

We apply a 16-fold iterated symmetric boxcar average in log-scale to `Chebyshev.psi`.
Monotonicity of `Chebyshev.psi` sandwiches `psi t` between the smoothed values at
`t * exp (-b)` and `t * exp a` with `a = 1 / (50 * √t)` and `b = 1 / (49 * √t)`.
The 16-fold boxcar kernel has Laplace multiplier `(sinh(δ s / 16) / (δ s / 16)) ^ 16`,
which decays like `|Im s| ^ (-16)`. This reduces the target to four decoupled leaves:
- `H1`: Finite small-range bound `|ψ(t) - t| ≤ √t` on `100 ≤ t ≤ 10000`.
- `H2`: Smoothed explicit formula for the 16-fold boxcar average of `ψ`.
- `H3`: Classical explicit zero-counting upper bound `N_±(u) ≤ u * log u` for `u ≥ 3 * 10^12`.
- `H4`: Finite-height oscillatory zero-sum bound up to `3 * 10^12` on `9990 ≤ x ≤ exp 40 * exp (1/1000)`.

Inside this reduction, `H3` implies the absolute tail bound for `|Im ρ| > 3 * 10^12` via dyadic
summation, and combining with `H1`, `H2`, and `H4` closes the entire interval `100 ≤ t ≤ exp 40`.
-/

namespace OMA.FiroozbakhtPsiR1Helpers

open Real MeasureTheory Set

lemma boxAvg_monotoneOn {a c : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Ici c)) :
    MonotoneOn (fun u => (1 / (2 * a)) * ∫ v in (-a)..a, f (u + v)) (Ici (c + a)) := by
  intro u₁ hu₁ u₂ hu₂ h12
  simp only [mem_Ici] at hu₁ hu₂
  have hneg : -a ≤ a := by linarith
  have hf1 : IntervalIntegrable (fun v => f (u₁ + v)) volume (-a) a := by
    apply MonotoneOn.intervalIntegrable
    intro x hx y hy hxy
    rw [uIcc_of_le hneg] at hx hy
    exact hf (by simp only [mem_Ici]; linarith [hx.1]) (by simp only [mem_Ici]; linarith [hy.1]) (by linarith)
  have hf2 : IntervalIntegrable (fun v => f (u₂ + v)) volume (-a) a := by
    apply MonotoneOn.intervalIntegrable
    intro x hx y hy hxy
    rw [uIcc_of_le hneg] at hx hy
    exact hf (by simp only [mem_Ici]; linarith [hx.1]) (by simp only [mem_Ici]; linarith [hy.1]) (by linarith)
  have hint : (∫ v in (-a)..a, f (u₁ + v)) ≤ ∫ v in (-a)..a, f (u₂ + v) := by
    refine intervalIntegral.integral_mono_on hneg hf1 hf2 fun v hv => ?_
    exact hf (by simp only [mem_Ici]; linarith [hv.1]) (by simp only [mem_Ici]; linarith [hv.1]) (by linarith)
  exact mul_le_mul_of_nonneg_left hint (by positivity)

lemma boxAvg_bounds {a c u : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Ici c)) (hu : c + a ≤ u) :
    f (u - a) ≤ (1 / (2 * a)) * (∫ v in (-a)..a, f (u + v)) ∧
    (1 / (2 * a)) * (∫ v in (-a)..a, f (u + v)) ≤ f (u + a) := by
  have hneg : -a ≤ a := by linarith
  have hfInt : IntervalIntegrable (fun v => f (u + v)) volume (-a) a := by
    apply MonotoneOn.intervalIntegrable
    intro x hx y hy hxy
    rw [uIcc_of_le hneg] at hx hy
    exact hf (by simp only [mem_Ici]; linarith [hx.1]) (by simp only [mem_Ici]; linarith [hy.1]) (by linarith)
  have hlo : (∫ _ in (-a)..a, f (u - a)) ≤ ∫ v in (-a)..a, f (u + v) := by
    refine intervalIntegral.integral_mono_on hneg intervalIntegrable_const hfInt fun v hv => ?_
    exact hf (by simp only [mem_Ici]; linarith) (by simp only [mem_Ici]; linarith [hv.1]) (by linarith [hv.1])
  have hhi : (∫ v in (-a)..a, f (u + v)) ≤ ∫ _ in (-a)..a, f (u + a) := by
    refine intervalIntegral.integral_mono_on hneg hfInt intervalIntegrable_const fun v hv => ?_
    exact hf (by simp only [mem_Ici]; linarith [hv.1]) (by simp only [mem_Ici]; linarith) (by linarith [hv.2])
  have hc_lo : (∫ _ in (-a)..a, f (u - a)) = (2 * a) * f (u - a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hc_hi : (∫ _ in (-a)..a, f (u + a)) = (2 * a) * f (u + a) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hc_lo] at hlo
  rw [hc_hi] at hhi
  have h2a : 0 < 2 * a := by positivity
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlo (one_div_nonneg.mpr h2a.le)
    rw [one_div, inv_mul_cancel_left₀ h2a.ne', ← one_div] at h1
    exact h1
  · have h2 := mul_le_mul_of_nonneg_left hhi (one_div_nonneg.mpr h2a.le)
    rw [one_div, inv_mul_cancel_left₀ h2a.ne', ← one_div] at h2
    exact h2

lemma iterAvg_monotoneOn_and_bounds (k : ℕ) {a c : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : MonotoneOn f (Ici c)) :
    let box : (ℝ → ℝ) → (ℝ → ℝ) := fun g u => (1 / (2 * a)) * ∫ v in (-a)..a, g (u + v)
    MonotoneOn (box^[k] f) (Ici (c + (k : ℝ) * a)) ∧
    ∀ u, c + (k : ℝ) * a ≤ u →
      f (u - (k : ℝ) * a) ≤ box^[k] f u ∧ box^[k] f u ≤ f (u + (k : ℝ) * a) := by
  intro box
  induction k with
  | zero =>
    refine ⟨by simpa using hf, fun u _ => ?_⟩
    simp
  | succ k ih =>
    obtain ⟨hmono_k, hbd_k⟩ := ih
    have hstep : box^[k + 1] f = box (box^[k] f) := by
      funext u
      simp [Function.iterate_succ_apply']
    have hshift : c + ((k + 1 : ℕ) : ℝ) * a = c + (k : ℝ) * a + a := by
      push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [hstep, hshift]
      exact boxAvg_monotoneOn ha hmono_k
    · intro u hu
      rw [hstep]
      have hu' : c + (k : ℝ) * a + a ≤ u := by linarith
      obtain ⟨hlo1, hhi1⟩ := boxAvg_bounds ha hmono_k hu'
      have hlo2 := (hbd_k (u - a) (by linarith)).1
      have hhi2 := (hbd_k (u + a) (by linarith)).2
      have hsub : u - a - (k : ℝ) * a = u - ((k + 1 : ℕ) : ℝ) * a := by push_cast; ring
      have hadd : u + a + (k : ℝ) * a = u + ((k + 1 : ℕ) : ℝ) * a := by push_cast; ring
      rw [hsub] at hlo2
      rw [hadd] at hhi2
      exact ⟨hlo2.trans hlo1, hhi1.trans hhi2⟩

lemma psiSmooth_bounds {δ x : ℝ} (hδ : 0 < δ) (hx : 0 < x) :
    let box : (ℝ → ℝ) → (ℝ → ℝ) :=
      fun g u => (1 / (2 * (δ / 16))) * ∫ v in (-(δ / 16))..(δ / 16), g (u + v)
    Chebyshev.psi (x * Real.exp (-δ)) ≤ box^[16] (fun u => Chebyshev.psi (Real.exp u)) (Real.log x) ∧
    box^[16] (fun u => Chebyshev.psi (Real.exp u)) (Real.log x) ≤ Chebyshev.psi (x * Real.exp δ) := by
  intro box
  have hmono : MonotoneOn (fun u => Chebyshev.psi (Real.exp u)) (Ici (Real.log x - δ)) := by
    intro u₁ _ u₂ _ h12
    exact Chebyshev.psi_mono (Real.exp_le_exp.mpr h12)
  have hres := (iterAvg_monotoneOn_and_bounds 16 (by positivity : 0 < δ / 16) hmono).2
    (Real.log x) (by linarith)
  have h16 : ((16 : ℕ) : ℝ) * (δ / 16) = δ := by push_cast; ring
  rw [h16] at hres
  have hexp_sub : Real.exp (Real.log x - δ) = x * Real.exp (-δ) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hx]
  have hexp_add : Real.exp (Real.log x + δ) = x * Real.exp δ := by
    rw [Real.exp_add, Real.exp_log hx]
  rw [hexp_sub, hexp_add] at hres
  exact hres

lemma trivSmooth_bounds {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hx : 9990 ≤ x) :
    let box : (ℝ → ℝ) → (ℝ → ℝ) :=
      fun g u => (1 / (2 * (δ / 16))) * ∫ v in (-(δ / 16))..(δ / 16), g (u + v)
    Real.log (1 - (x * Real.exp (-δ)) ^ (-2 : ℤ)) ≤
      box^[16] (fun u => Real.log (1 - Real.exp (-2 * u))) (Real.log x) ∧
    box^[16] (fun u => Real.log (1 - Real.exp (-2 * u))) (Real.log x) ≤ 0 := by
  intro box
  have hx_pos : 0 < x := by linarith
  have hlogx : 2 ≤ Real.log x := by
    have he2 : Real.exp 2 ≤ x := by
      have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      rw [show Real.exp 2 = (Real.exp 1) ^ 2 by simp [← Real.exp_nat_mul]]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1.le 2).trans (by norm_num; linarith)
    exact (Real.le_log_iff_exp_le hx_pos).2 he2
  have hmono : MonotoneOn (fun u => Real.log (1 - Real.exp (-2 * u))) (Ici (1 : ℝ)) := by
    intro u₁ hu₁ u₂ hu₂ h12
    simp only [mem_Ici] at hu₁ hu₂
    have hpos1 : 0 < 1 - Real.exp (-2 * u₁) := by
      have : Real.exp (-2 * u₁) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_zero] at this
      linarith
    have hle : 1 - Real.exp (-2 * u₁) ≤ 1 - Real.exp (-2 * u₂) := by
      have : Real.exp (-2 * u₂) ≤ Real.exp (-2 * u₁) := Real.exp_le_exp.mpr (by linarith)
      linarith
    exact Real.log_le_log hpos1 hle
  have hres := (iterAvg_monotoneOn_and_bounds 16 (by positivity : 0 < δ / 16) hmono).2
    (Real.log x) (by linarith)
  have h16 : ((16 : ℕ) : ℝ) * (δ / 16) = δ := by push_cast; ring
  rw [h16] at hres
  have hexp_eq : Real.exp (-2 * (Real.log x - δ)) = (x * Real.exp (-δ)) ^ (-2 : ℤ) := by
    have hxe : x * Real.exp (-δ) = Real.exp (Real.log x - δ) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hx_pos]
    rw [hxe, zpow_neg, zpow_two, ← Real.exp_add, ← Real.exp_neg]
    congr 1; ring
  have hhi0 : Real.log (1 - Real.exp (-2 * (Real.log x + δ))) ≤ 0 := by
    apply Real.log_nonpos
    · have : Real.exp (-2 * (Real.log x + δ)) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
      rw [Real.exp_zero] at this
      linarith
    · linarith [Real.exp_pos (-2 * (Real.log x + δ))]
  rw [hexp_eq] at hres
  exact ⟨hres.1, hres.2.trans hhi0⟩

lemma exp_le_one_add_add_sq {u : ℝ} (_hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + u + 2 * u ^ 2 := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hpos : 0 < 1 - u := by linarith
  have hinv : Real.exp u ≤ 1 / (1 - u) := by
    rw [le_div_iff₀ hpos]
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    linarith
  have halg : 1 / (1 - u) ≤ 1 + u + 2 * u ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg u]
  exact hinv.trans halg

lemma exp_neg_le {u : ℝ} (hu0 : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 := by
  have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have hpos : 0 < 1 + u := by linarith
  have hinv : Real.exp (-u) ≤ 1 / (1 + u) := by
    rw [le_div_iff₀ hpos]
    have hm := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-u)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    linarith
  have halg : 1 / (1 + u) ≤ 1 - u + u ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg u]
  exact hinv.trans halg

lemma cosh_le_one_add_three_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.cosh u ≤ 1 + 3 * u ^ 2 := by
  rw [Real.cosh_eq]
  have h1 := exp_le_one_add_add_sq hu0 hu1
  have h2 := exp_neg_le hu0
  nlinarith [sq_nonneg u]

lemma sinh_ge_self {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have hmono : MonotoneOn (fun v => Real.sinh v - v) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact (Real.differentiable_sinh.sub differentiable_id).differentiableOn
    · intro x _
      have hd : HasDerivAt (fun v => Real.sinh v - v) (Real.cosh x - 1) x :=
        (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
      rw [hd.deriv]
      linarith [Real.one_le_cosh x]
  have h := hmono (by simp : (0 : ℝ) ∈ Ici 0) hu hu
  simp only [Real.sinh_zero, sub_zero] at h
  linarith

lemma sinh_le_self_add_cube {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.sinh u ≤ u + u ^ 3 := by
  have hmono : MonotoneOn (fun v => v + v ^ 3 - Real.sinh v) (Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact ((continuous_id.add (continuous_pow 3)).sub Real.continuous_sinh).continuousOn
    · exact ((differentiable_id.add (differentiable_pow 3)).sub Real.differentiable_sinh).differentiableOn
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt (fun v => v + v ^ 3 - Real.sinh v) (1 + 3 * x ^ 2 - Real.cosh x) x := by
        have h3 : HasDerivAt (fun v : ℝ => v ^ 3) (3 * x ^ 2) x := by
          simpa using hasDerivAt_pow 3 x
        exact ((hasDerivAt_id x).add h3).sub (Real.hasDerivAt_sinh x)
      rw [hd.deriv]
      linarith [cosh_le_one_add_three_sq hx.1.le hx.2.le]
  have h := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  simp only [Real.sinh_zero, zero_pow (by decide : 3 ≠ 0), add_zero, sub_zero] at h
  linarith

lemma kernelFactorReal_ge_one {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ (Real.sinh (δ / 16) / (δ / 16)) ^ 16 := by
  have hu : 0 < δ / 16 := by positivity
  have h1 : 1 ≤ Real.sinh (δ / 16) / (δ / 16) := by
    rw [one_le_div hu]
    exact sinh_ge_self hu.le
  exact one_le_pow₀ h1

lemma kernelFactorReal_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 100) :
    (Real.sinh (δ / 16) / (δ / 16)) ^ 16 ≤ 1 + δ ^ 2 := by
  have hu : 0 < δ / 16 := by positivity
  have hu1 : δ / 16 ≤ 1 / 2 := by linarith
  have hratio : Real.sinh (δ / 16) / (δ / 16) ≤ 1 + (δ / 16) ^ 2 := by
    rw [div_le_iff₀ hu]
    have h := sinh_le_self_add_cube hu.le hu1
    nlinarith
  have hbase_nn : 0 ≤ Real.sinh (δ / 16) / (δ / 16) := by
    exact div_nonneg (le_trans hu.le (sinh_ge_self hu.le)) hu.le
  have hpow : (Real.sinh (δ / 16) / (δ / 16)) ^ 16 ≤ (1 + (δ / 16) ^ 2) ^ 16 :=
    pow_le_pow_left₀ hbase_nn hratio 16
  have h16 : (1 + (δ / 16) ^ 2) ^ 16 ≤ 1 + δ ^ 2 := by
    have hstep1 : 1 + (δ / 16) ^ 2 ≤ Real.exp ((δ / 16) ^ 2) := by
      linarith [Real.add_one_le_exp ((δ / 16) ^ 2)]
    have hstep2 : (1 + (δ / 16) ^ 2) ^ 16 ≤ Real.exp (16 * (δ / 16) ^ 2) := by
      rw [show (16 : ℝ) * (δ / 16) ^ 2 = ((16 : ℕ) : ℝ) * (δ / 16) ^ 2 by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) hstep1 16
    have harg : 16 * (δ / 16) ^ 2 ≤ 1 / 2 := by nlinarith
    have hstep3 := exp_le_one_add_add_sq (by positivity : 0 ≤ 16 * (δ / 16) ^ 2) harg
    nlinarith
  exact hpow.trans h16

lemma norm_complex_sinh_le_cosh_re (z : ℂ) : ‖Complex.sinh z‖ ≤ Real.cosh z.re := by
  change ‖(Complex.exp z - Complex.exp (-z)) / 2‖ ≤ Real.cosh z.re
  rw [Real.cosh_eq]
  have htri := norm_sub_le (Complex.exp z) (Complex.exp (-z))
  have he1 : ‖Complex.exp z‖ = Real.exp z.re := Complex.norm_exp z
  have he2 : ‖Complex.exp (-z)‖ = Real.exp (-z.re) := by
    simpa [Complex.neg_re] using Complex.norm_exp (-z)
  rw [norm_div, Complex.norm_ofNat]
  linarith

lemma norm_zeroTerm_le {δ x : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hx : 1 ≤ x) (ρ : ℂ)
    (him : 0 < |ρ.im|) :
    let m : ℝ := if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
      ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0
    ‖(m : ℂ) * (((x : ℂ) ^ ρ) / ρ) *
      (Complex.sinh (((δ / 16 : ℝ) : ℂ) * ρ) / (((δ / 16 : ℝ) : ℂ) * ρ)) ^ 16‖ ≤
      m * x * (16 * (101 / 100 : ℝ) / δ) ^ 16 / |ρ.im| ^ 17 := by
  intro m
  by_cases hzero : riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1
  · have hx_pos : 0 < x := by linarith
    have hρ_im_le : |ρ.im| ≤ ‖ρ‖ := Complex.abs_im_le_norm ρ
    have hρ_pos : 0 < ‖ρ‖ := lt_of_lt_of_le him hρ_im_le
    have hmult_nn : 0 ≤ m := by
      dsimp [m]; rw [if_pos hzero]; positivity
    have hcpow : ‖(x : ℂ) ^ ρ‖ ≤ x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      calc
        x ^ ρ.re ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hzero.2.2.le
        _ = x := Real.rpow_one x
    have hdiv_ρ : ‖((x : ℂ) ^ ρ) / ρ‖ ≤ x / |ρ.im| := by
      rw [norm_div]
      calc
        ‖(x : ℂ) ^ ρ‖ / ‖ρ‖ ≤ x / ‖ρ‖ := div_le_div_of_nonneg_right hcpow hρ_pos.le
        _ ≤ x / |ρ.im| := div_le_div_of_nonneg_left hx_pos.le him hρ_im_le
    have ha_pos : 0 < δ / 16 := by positivity
    have hz_re_nn : 0 ≤ (((δ / 16 : ℝ) : ℂ) * ρ).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg ha_pos.le hzero.2.1.le
    have hz_re_le : (((δ / 16 : ℝ) : ℂ) * ρ).re ≤ 1 / 32 := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      nlinarith [hzero.2.2]
    have hcosh : Real.cosh ((((δ / 16 : ℝ) : ℂ) * ρ).re) ≤ (101 / 100 : ℝ) := by
      have h1 := cosh_le_one_add_three_sq hz_re_nn (by linarith)
      have hu2 : ((((δ / 16 : ℝ) : ℂ) * ρ).re) ^ 2 ≤ (1 / 32 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hz_re_nn hz_re_le 2
      linarith
    have hsinh : ‖Complex.sinh (((δ / 16 : ℝ) : ℂ) * ρ)‖ ≤ (101 / 100 : ℝ) :=
      (norm_complex_sinh_le_cosh_re _).trans hcosh
    have hden_ge : (δ / 16) * |ρ.im| ≤ ‖((δ / 16 : ℝ) : ℂ) * ρ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
      exact mul_le_mul_of_nonneg_left hρ_im_le ha_pos.le
    have hden_pos : 0 < (δ / 16) * |ρ.im| := mul_pos ha_pos him
    have hfac1 : ‖Complex.sinh (((δ / 16 : ℝ) : ℂ) * ρ) / (((δ / 16 : ℝ) : ℂ) * ρ)‖ ≤
        (16 * (101 / 100 : ℝ) / δ) / |ρ.im| := by
      rw [norm_div]
      calc
        ‖Complex.sinh (((δ / 16 : ℝ) : ℂ) * ρ)‖ / ‖((δ / 16 : ℝ) : ℂ) * ρ‖
          ≤ (101 / 100 : ℝ) / ‖((δ / 16 : ℝ) : ℂ) * ρ‖ :=
            div_le_div_of_nonneg_right hsinh (lt_of_lt_of_le hden_pos hden_ge).le
        _ ≤ (101 / 100 : ℝ) / ((δ / 16) * |ρ.im|) :=
            div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ge
        _ = (16 * (101 / 100 : ℝ) / δ) / |ρ.im| := by field_simp
    have hkf : ‖(Complex.sinh (((δ / 16 : ℝ) : ℂ) * ρ) / (((δ / 16 : ℝ) : ℂ) * ρ)) ^ 16‖ ≤
        ((16 * (101 / 100 : ℝ) / δ) / |ρ.im|) ^ 16 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hfac1 16
    have hnorm : ‖(m : ℂ) * (((x : ℂ) ^ ρ) / ρ) *
        (Complex.sinh (((δ / 16 : ℝ) : ℂ) * ρ) / (((δ / 16 : ℝ) : ℂ) * ρ)) ^ 16‖ =
        m * ‖((x : ℂ) ^ ρ) / ρ‖ *
        ‖(Complex.sinh (((δ / 16 : ℝ) : ℂ) * ρ) / (((δ / 16 : ℝ) : ℂ) * ρ)) ^ 16‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hmult_nn]
    rw [hnorm]
    calc
      m * ‖((x : ℂ) ^ ρ) / ρ‖ *
          ‖(Complex.sinh (((δ / 16 : ℝ) : ℂ) * ρ) / (((δ / 16 : ℝ) : ℂ) * ρ)) ^ 16‖
        ≤ m * (x / |ρ.im|) * ((16 * (101 / 100 : ℝ) / δ) / |ρ.im|) ^ 16 := by
          gcongr
      _ = m * x * (16 * (101 / 100 : ℝ) / δ) ^ 16 / |ρ.im| ^ 17 := by
          rw [div_pow]
          field_simp [him.ne']
  · have hz : m = 0 := by
      dsimp [m]; rw [if_neg hzero]
    simp [hz]

lemma dyadic_linear_sum_le (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n + 2 : ℝ) / ((2 : ℝ) ^ 16) ^ n) ≤ 3 := by
  have haux : ∀ m : ℕ, ∑ n ∈ Finset.range m, ((n + 2 : ℝ) / ((2 : ℝ) ^ 16) ^ n) ≤
      3 - (1 / (2 : ℝ) ^ m) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ]
      cases m with
      | zero => norm_num
      | succ k =>
        have hpow_ge : ((k + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2) ≤ ((2 : ℝ) ^ 16) ^ (k + 1) := by
          have h1 : k + 3 ≤ 2 ^ (k + 2) := by
            clear ih
            induction k with
            | zero => decide
            | succ j ihj =>
              calc
                j + 1 + 3 = (j + 3) + 1 := by omega
                _ ≤ 2 ^ (j + 2) + 2 ^ (j + 2) := Nat.add_le_add ihj Nat.one_le_two_pow
                _ = 2 ^ (j + 3) := by ring
          have h1r : ((k + 3 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by exact_mod_cast h1
          have h2 : (2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) ≤ ((2 : ℝ) ^ 16) ^ (k + 1) := by
            rw [← pow_add, ← pow_mul]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          calc
            ((k + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (k + 2)
              ≤ (2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) := by gcongr
            _ ≤ ((2 : ℝ) ^ 16) ^ (k + 1) := h2
        have hterm : (((k + 1 : ℕ) : ℝ) + 2) / ((2 : ℝ) ^ 16) ^ (k + 1) ≤
            1 / (2 : ℝ) ^ (k + 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hcast : ((k + 1 : ℕ) : ℝ) + 2 = ((k + 3 : ℕ) : ℝ) := by push_cast; ring
          rw [hcast, one_mul]
          exact hpow_ge
        have hhalf : 1 / (2 : ℝ) ^ (k + 1) - 1 / (2 : ℝ) ^ (k + 2) = 1 / (2 : ℝ) ^ (k + 2) := by
          rw [pow_succ]
          field_simp
          ring
        linarith
  have h := haux N
  have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ N := by positivity
  linarith

lemma tail_norm_sum_le
    (h3 : ∀ u : ℝ, (3 * 10 ^ 12 : ℝ) ≤ u →
      Summable (fun ρ : ℂ => if |ρ.im| ≤ u then
        (if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) else 0) ∧
      (∑' ρ : ℂ, if |ρ.im| ≤ u then
        (if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) else 0) ≤ u * Real.log u)
    {x : ℝ} (hx_lo : 9990 ≤ x) (hx_hi : x ≤ Real.exp 40 * Real.exp (1 / 1000)) :
    let δ : ℝ := 1 / (50 * Real.sqrt x)
    let m : ℂ → ℝ := fun ρ => if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
      ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0
    let zterm : ℂ → ℂ := fun ρ => (m ρ : ℂ) * (((x : ℂ) ^ ρ) / ρ) *
      (Complex.sinh (((δ / 16 : ℝ) : ℂ) * ρ) / (((δ / 16 : ℝ) : ℂ) * ρ)) ^ 16
    (∑' ρ : ℂ, if (3 * 10 ^ 12 : ℝ) < |ρ.im| then ‖zterm ρ‖ else 0) ≤
      (1 / 1000 : ℝ) * Real.sqrt x := by
  intro δ m zterm
  let T0 : ℝ := 3 * 10 ^ 12
  have hT0 : 0 < T0 := by positivity
  have hx_pos : 0 < x := by linarith
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h1 : (1 : ℝ) ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith
    linarith
  have hlogT0_le : Real.log T0 ≤ 30 := by
    rw [Real.log_le_iff_le_exp hT0]
    have he2 : (27 / 10 : ℝ) ≤ Real.exp 1 :=
      le_of_lt ((by norm_num : (27 / 10 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
    have hpow : (27 / 10 : ℝ) ^ 30 ≤ Real.exp 30 := by
      rw [show Real.exp 30 = (Real.exp 1) ^ 30 by simp [← Real.exp_nat_mul]]
      exact pow_le_pow_left₀ (by norm_num) he2 30
    have hnum : T0 ≤ (27 / 10 : ℝ) ^ 30 := by dsimp [T0]; norm_num
    exact hnum.trans hpow
  have hlog2_le_logT0 : Real.log 2 ≤ Real.log T0 :=
    Real.log_le_log (by norm_num) (by dsimp [T0]; norm_num)
  let C : ℝ := x * (16 * (101 / 100 : ℝ) / δ) ^ 16
  have hC_nn : 0 ≤ C := by positivity
  have htsum_bound :
      (∑' ρ : ℂ, if T0 < |ρ.im| then ‖zterm ρ‖ else 0) ≤
        C * (6 * Real.log T0 / T0 ^ 16) := by
    refine Real.tsum_le_of_sum_le (fun ρ => by split_ifs <;> positivity) (fun s => ?_)
    have hexN : ∃ N : ℕ, ∀ ρ ∈ s, |ρ.im| ≤ (2 : ℝ) ^ N * T0 := by
      by_cases hs : s.Nonempty
      · let M := (s.image (fun ρ => |ρ.im|)).max' (hs.image _)
        obtain ⟨N, hN⟩ := exists_nat_gt (M / T0)
        refine ⟨N, fun ρ hρ => ?_⟩
        have hρM : |ρ.im| ≤ M :=
          Finset.le_max' (s.image (fun ρ : ℂ => |ρ.im|)) |ρ.im|
            (Finset.mem_image_of_mem (fun ρ : ℂ => |ρ.im|) hρ)
        have h2N : (N : ℝ) ≤ (2 : ℝ) ^ N := by
          exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
        have hM : M < (N : ℝ) * T0 := (div_lt_iff₀ hT0).mp hN
        have hNT : (N : ℝ) * T0 ≤ (2 : ℝ) ^ N * T0 :=
          mul_le_mul_of_nonneg_right h2N hT0.le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        exact ⟨0, by simp [hs]⟩
    obtain ⟨N, hN⟩ := hexN
    have hpart :
        ∑ ρ ∈ s, (if T0 < |ρ.im| then ‖zterm ρ‖ else 0) ≤
          ∑ n ∈ Finset.range N,
            ∑ ρ ∈ s, (if (2 : ℝ) ^ n * T0 < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ) ^ (n + 1) * T0
              then ‖zterm ρ‖ else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun ρ hρ => ?_
      by_cases hgt : T0 < |ρ.im|
      · rw [if_pos hgt]
        have hleN : |ρ.im| ≤ (2 : ℝ) ^ N * T0 := hN ρ hρ
        have hexk : ∀ M : ℕ, |ρ.im| ≤ (2 : ℝ) ^ M * T0 →
            ∃ k < M, (2 : ℝ) ^ k * T0 < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ) ^ (k + 1) * T0 := by
          intro M
          induction M with
          | zero =>
            intro h0
            simp at h0
            linarith
          | succ m ihm =>
            intro hsm
            by_cases hmid : (2 : ℝ) ^ m * T0 < |ρ.im|
            · exact ⟨m, Nat.lt_succ_self m, hmid, hsm⟩
            · push Not at hmid
              obtain ⟨k, hk, h1, h2⟩ := ihm hmid
              exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
        obtain ⟨k, hkN, hk1, hk2⟩ := hexk N hleN
        have hmem : k ∈ Finset.range N := Finset.mem_range.mpr hkN
        calc
          ‖zterm ρ‖
            = if (2 : ℝ) ^ k * T0 < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ) ^ (k + 1) * T0
                then ‖zterm ρ‖ else 0 := (if_pos ⟨hk1, hk2⟩).symm
          _ ≤ ∑ n ∈ Finset.range N,
                if (2 : ℝ) ^ n * T0 < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ) ^ (n + 1) * T0
                then ‖zterm ρ‖ else 0 :=
              Finset.single_le_sum
                (f := fun n => if (2 : ℝ) ^ n * T0 < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ) ^ (n + 1) * T0
                  then ‖zterm ρ‖ else 0)
                (fun _ _ => by split_ifs <;> positivity) hmem
      · rw [if_neg hgt]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    have hshell : ∀ n ∈ Finset.range N,
        (∑ ρ ∈ s, if (2 : ℝ) ^ n * T0 < |ρ.im| ∧ |ρ.im| ≤ (2 : ℝ) ^ (n + 1) * T0
          then ‖zterm ρ‖ else 0) ≤
        C * (2 * Real.log T0 / T0 ^ 16) * (((n : ℝ) + 2) / ((2 : ℝ) ^ 16) ^ n) := by
      intro n _
      let u : ℝ := (2 : ℝ) ^ (n + 1) * T0
      have hu_ge : T0 ≤ u := by
        dsimp [u]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
        nlinarith
      obtain ⟨hsum_u, hcnt_u⟩ := h3 u hu_ge
      have hterm_le : ∀ ρ ∈ s,
          (if (2 : ℝ) ^ n * T0 < |ρ.im| ∧ |ρ.im| ≤ u then ‖zterm ρ‖ else 0) ≤
          (C / ((2 : ℝ) ^ n * T0) ^ 17) * (if |ρ.im| ≤ u then m ρ else 0) := by
        intro ρ _
        by_cases hcond : (2 : ℝ) ^ n * T0 < |ρ.im| ∧ |ρ.im| ≤ u
        · rw [if_pos hcond, if_pos hcond.2]
          have hpos_lo : 0 < (2 : ℝ) ^ n * T0 := by positivity
          have him : 0 < |ρ.im| := lt_trans hpos_lo hcond.1
          have hbd := norm_zeroTerm_le (x := x) hδ_pos hδ_le (by linarith) ρ him
          have hpow_le : ((2 : ℝ) ^ n * T0) ^ 17 ≤ |ρ.im| ^ 17 :=
            pow_le_pow_left₀ hpos_lo.le hcond.1.le 17
          have hmult_nn : 0 ≤ m ρ := by
            dsimp [m]; split_ifs <;> positivity
          calc
            ‖zterm ρ‖ ≤ m ρ * x * (16 * (101 / 100 : ℝ) / δ) ^ 16 / |ρ.im| ^ 17 := hbd
            _ = (C * m ρ) / |ρ.im| ^ 17 := by dsimp [C]; ring
            _ ≤ (C * m ρ) / ((2 : ℝ) ^ n * T0) ^ 17 :=
              div_le_div_of_nonneg_left (mul_nonneg hC_nn hmult_nn) (by positivity) hpow_le
            _ = (C / ((2 : ℝ) ^ n * T0) ^ 17) * m ρ := by ring
        · rw [if_neg hcond]
          have hmult_nn : 0 ≤ (if |ρ.im| ≤ u then m ρ else 0) := by
            dsimp [m]; split_ifs <;> positivity
          exact mul_nonneg (by positivity) hmult_nn
      have hsum1 :
          (∑ ρ ∈ s, if (2 : ℝ) ^ n * T0 < |ρ.im| ∧ |ρ.im| ≤ u then ‖zterm ρ‖ else 0) ≤
            (C / ((2 : ℝ) ^ n * T0) ^ 17) * ∑ ρ ∈ s, (if |ρ.im| ≤ u then m ρ else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm_le
      have hsum2 :
          (∑ ρ ∈ s, if |ρ.im| ≤ u then m ρ else 0) ≤ u * Real.log u := by
        have hle := hsum_u.sum_le_tsum s (fun ρ _ => by split_ifs <;> positivity)
        exact hle.trans hcnt_u
      have hlogu : Real.log u ≤ ((n : ℝ) + 2) * Real.log T0 := by
        dsimp [u]
        rw [Real.log_mul (by positivity) hT0.ne', Real.log_pow]
        push_cast
        nlinarith [hlog2_le_logT0]
      have hprod : u * Real.log u ≤ (2 : ℝ) ^ (n + 1) * T0 * (((n : ℝ) + 2) * Real.log T0) := by
        exact mul_le_mul_of_nonneg_left hlogu (by positivity)
      calc
        (∑ ρ ∈ s, if (2 : ℝ) ^ n * T0 < |ρ.im| ∧ |ρ.im| ≤ u then ‖zterm ρ‖ else 0)
          ≤ (C / ((2 : ℝ) ^ n * T0) ^ 17) * (u * Real.log u) :=
            hsum1.trans (mul_le_mul_of_nonneg_left hsum2 (by positivity))
        _ ≤ (C / ((2 : ℝ) ^ n * T0) ^ 17) * ((2 : ℝ) ^ (n + 1) * T0 * (((n : ℝ) + 2) * Real.log T0)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = C * (2 * Real.log T0 / T0 ^ 16) * (((n : ℝ) + 2) / ((2 : ℝ) ^ 16) ^ n) := by
            have h16n : (2 : ℝ) ^ (16 * n) * (2 : ℝ) ^ n = (2 : ℝ) ^ (17 * n) := by
              rw [← pow_add]; congr 1; ring
            have h2p : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := pow_succ (2 : ℝ) n
            have h17 : ((2 : ℝ) ^ n * T0) ^ 17 = (2 : ℝ) ^ (17 * n) * T0 ^ 17 := by
              rw [mul_pow, ← pow_mul, mul_comm n 17]
            have h16 : ((2 : ℝ) ^ 16) ^ n = (2 : ℝ) ^ (16 * n) := by rw [← pow_mul]
            rw [h17, h16, h2p]
            field_simp [hT0.ne']
            rw [← h16n]
            ring
    calc
      ∑ ρ ∈ s, (if T0 < |ρ.im| then ‖zterm ρ‖ else 0)
        ≤ ∑ n ∈ Finset.range N,
            C * (2 * Real.log T0 / T0 ^ 16) * (((n : ℝ) + 2) / ((2 : ℝ) ^ 16) ^ n) :=
          hpart.trans (Finset.sum_le_sum hshell)
      _ = C * (2 * Real.log T0 / T0 ^ 16) *
            ∑ n ∈ Finset.range N, (((n : ℝ) + 2) / ((2 : ℝ) ^ 16) ^ n) := by
          rw [← Finset.mul_sum]
      _ ≤ C * (2 * Real.log T0 / T0 ^ 16) * 3 := by
          exact mul_le_mul_of_nonneg_left (dyadic_linear_sum_le N) (by positivity)
      _ = C * (6 * Real.log T0 / T0 ^ 16) := by ring
  have hC_eq : C = (808 : ℝ) ^ 16 * x ^ 9 := by
    dsimp [C, δ]
    have hsq2 : (Real.sqrt x) ^ 16 = x ^ 8 := by
      have : (Real.sqrt x) ^ 16 = ((Real.sqrt x) ^ 2) ^ 8 := by ring
      rw [this, Real.sq_sqrt hx_pos.le]
    have h808 : 16 * (101 / 100 : ℝ) / (1 / (50 * Real.sqrt x)) = 808 * Real.sqrt x := by
      field_simp; ring
    rw [h808, mul_pow, hsq2]
    ring
  have hsq17 : (Real.sqrt x) ^ 17 ≤ Real.exp 340 * (101 / 100 : ℝ) := by
    have hsq_le : Real.sqrt x ≤ Real.exp 20 * Real.exp (1 / 2000) := by
      rw [Real.sqrt_le_left (by positivity)]
      calc
        x ≤ Real.exp 40 * Real.exp (1 / 1000) := hx_hi
        _ = (Real.exp 20 * Real.exp (1 / 2000)) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
    have hpow17 : (Real.sqrt x) ^ 17 ≤ (Real.exp 20 * Real.exp (1 / 2000)) ^ 17 :=
      pow_le_pow_left₀ hsq_pos.le hsq_le 17
    have hexp_sm : (Real.exp (1 / 2000)) ^ 17 ≤ (101 / 100 : ℝ) := by
      rw [← Real.exp_nat_mul]
      have h1 := exp_le_one_add_add_sq (by norm_num : (0 : ℝ) ≤ (17 : ℕ) * (1 / 2000)) (by norm_num)
      linarith
    calc
      (Real.sqrt x) ^ 17 ≤ (Real.exp 20) ^ 17 * (Real.exp (1 / 2000)) ^ 17 := by
        simpa [mul_pow] using hpow17
      _ = Real.exp 340 * (Real.exp (1 / 2000)) ^ 17 := by
        rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp 340 * (101 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_sm (Real.exp_pos 340).le
  have hexp340 : Real.exp 340 ≤ (24505000 : ℝ) ^ 20 := by
    have he1 : Real.exp 1 ≤ (68 / 25 : ℝ) :=
      le_of_lt (Real.exp_one_lt_d9.trans (by norm_num))
    have he17 : Real.exp 17 ≤ (24505000 : ℝ) := by
      rw [show Real.exp 17 = (Real.exp 1) ^ 17 by simp [← Real.exp_nat_mul]]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le he1 17).trans (by norm_num)
    rw [show Real.exp 340 = (Real.exp 17) ^ 20 by rw [← Real.exp_nat_mul]; norm_num]
    exact pow_le_pow_left₀ (Real.exp_pos 17).le he17 20
  have hC_div : C * (6 * Real.log T0 / T0 ^ 16) ≤ (1 / 1000 : ℝ) * Real.sqrt x := by
    have h9 : x ^ 9 = Real.sqrt x * (Real.sqrt x) ^ 17 := by
      have : (Real.sqrt x) ^ 18 = x ^ 9 := by
        have h18 : (Real.sqrt x) ^ 18 = ((Real.sqrt x) ^ 2) ^ 9 := by ring
        rw [h18, Real.sq_sqrt hx_pos.le]
      rw [← this, pow_succ']
    rw [hC_eq, h9]
    have hnum : (808 : ℝ) ^ 16 * ((24505000 : ℝ) ^ 20 * (101 / 100 : ℝ)) * (6 * 30 / T0 ^ 16) ≤
        (1 / 1000 : ℝ) := by
      dsimp [T0]
      norm_num
    have hmid : (Real.sqrt x) ^ 17 ≤ (24505000 : ℝ) ^ 20 * (101 / 100 : ℝ) :=
      hsq17.trans (mul_le_mul_of_nonneg_right hexp340 (by norm_num))
    have hlog_fac : 6 * Real.log T0 / T0 ^ 16 ≤ 6 * 30 / T0 ^ 16 := by
      gcongr
    have hcomb : (808 : ℝ) ^ 16 * (Real.sqrt x) ^ 17 * (6 * Real.log T0 / T0 ^ 16) ≤
        (1 / 1000 : ℝ) := by
      calc
        (808 : ℝ) ^ 16 * (Real.sqrt x) ^ 17 * (6 * Real.log T0 / T0 ^ 16)
          ≤ (808 : ℝ) ^ 16 * ((24505000 : ℝ) ^ 20 * (101 / 100 : ℝ)) * (6 * 30 / T0 ^ 16) := by
            gcongr
        _ ≤ 1 / 1000 := hnum
    have hmul := mul_le_mul_of_nonneg_right hcomb hsq_pos.le
    linarith
  exact htsum_bound.trans hC_div

lemma zero_sum_abs_re_le
    {x : ℝ} {f : ℂ → ℂ} (hsum_norm : Summable (fun ρ : ℂ => ‖f ρ‖))
    (hlo_bd : |(∑' ρ : ℂ, if |ρ.im| ≤ (3 * 10 ^ 12 : ℝ) then f ρ else 0).re| ≤
      (19 / 20 : ℝ) * Real.sqrt x)
    (hhi_norm : (∑' ρ : ℂ, if (3 * 10 ^ 12 : ℝ) < |ρ.im| then ‖f ρ‖ else 0) ≤
      (1 / 1000 : ℝ) * Real.sqrt x) :
    |(∑' ρ : ℂ, f ρ).re| ≤ (951 / 1000 : ℝ) * Real.sqrt x := by
  let fLo : ℂ → ℂ := fun ρ => if |ρ.im| ≤ (3 * 10 ^ 12 : ℝ) then f ρ else 0
  let fHi : ℂ → ℂ := fun ρ => if (3 * 10 ^ 12 : ℝ) < |ρ.im| then f ρ else 0
  have hsum_lo : Summable fLo := by
    refine Summable.of_norm_bounded hsum_norm (fun ρ => ?_)
    dsimp [fLo]
    split_ifs <;> simp
  have hsum_hi_norm : Summable (fun ρ : ℂ => ‖fHi ρ‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ρ => ?_) hsum_norm
    dsimp [fHi]
    split_ifs <;> simp
  have hsum_hi : Summable fHi := hsum_hi_norm.of_norm
  have hsplit_fn : (fun ρ => fLo ρ + fHi ρ) = f := by
    funext ρ
    dsimp [fLo, fHi]
    by_cases hle : |ρ.im| ≤ (3 * 10 ^ 12 : ℝ)
    · rw [if_pos hle, if_neg (not_lt.mpr hle), add_zero]
    · rw [if_neg hle, if_pos (lt_of_not_ge hle), zero_add]
  have hsplit : (∑' ρ : ℂ, f ρ) = (∑' ρ : ℂ, fLo ρ) + (∑' ρ : ℂ, fHi ρ) := by
    rw [← hsplit_fn, hsum_lo.tsum_add hsum_hi]
  have hlo_bd' : |(∑' ρ : ℂ, fLo ρ).re| ≤ (19 / 20 : ℝ) * Real.sqrt x := hlo_bd
  have hhi_bd : |(∑' ρ : ℂ, fHi ρ).re| ≤ (1 / 1000 : ℝ) * Real.sqrt x := by
    calc
      |(∑' ρ : ℂ, fHi ρ).re| ≤ ‖∑' ρ : ℂ, fHi ρ‖ := Complex.abs_re_le_norm _
      _ ≤ ∑' ρ : ℂ, ‖fHi ρ‖ := norm_tsum_le_tsum_norm hsum_hi_norm
      _ = ∑' ρ : ℂ, (if (3 * 10 ^ 12 : ℝ) < |ρ.im| then ‖f ρ‖ else 0) := by
          congr 1; funext ρ; dsimp [fHi]; split_ifs <;> simp
      _ ≤ (1 / 1000 : ℝ) * Real.sqrt x := hhi_norm
  rw [hsplit, Complex.add_re]
  have htri := abs_add_le (∑' ρ : ℂ, fLo ρ).re (∑' ρ : ℂ, fHi ρ).re
  linarith only [htri, hlo_bd', hhi_bd]

lemma log_two_pi_le : Real.log (2 * Real.pi) ≤ (19 / 10 : ℝ) := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have h2pi : 2 * Real.pi ≤ (63 / 10 : ℝ) := by linarith
  have he : (63 / 10 : ℝ) ≤ Real.exp (19 / 10 : ℝ) := by
    have he1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 :=
      le_of_lt ((by norm_num : (2718 / 1000 : ℝ) < 2.7182818283).trans Real.exp_one_gt_d9)
    have hpow19 : (2718 / 1000 : ℝ) ^ 19 ≤ Real.exp 19 := by
      rw [show Real.exp 19 = (Real.exp 1) ^ 19 by simp [← Real.exp_nat_mul]]
      exact pow_le_pow_left₀ (by norm_num) he1 19
    have h10 : (63 / 10 : ℝ) ^ 10 ≤ (Real.exp (19 / 10 : ℝ)) ^ 10 := by
      rw [← Real.exp_nat_mul, show ((10 : ℕ) : ℝ) * (19 / 10 : ℝ) = 19 by norm_num]
      exact (by norm_num : (63 / 10 : ℝ) ^ 10 ≤ (2718 / 1000 : ℝ) ^ 19).trans hpow19
    by_contra hlt
    push Not at hlt
    have hbad : (Real.exp (19 / 10 : ℝ)) ^ 10 < (63 / 10 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ hlt (Real.exp_pos _).le (by decide)
    linarith
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact h2pi.trans he

end OMA.FiroozbakhtPsiR1Helpers

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1

open Real OMA.FiroozbakhtPsiR1Helpers

/-- Finite-range Chebyshev psi bound on `100 ≤ t ≤ 10000`. -/
def H1 : Prop :=
  ∀ t : ℝ, 100 ≤ t → t ≤ 10000 → |Chebyshev.psi t - t| ≤ Real.sqrt t

/-- 16-fold boxcar-smoothed explicit formula for `Chebyshev.psi` on `9990 ≤ x ≤ exp 40 * exp (1/1000)`. -/
def H2 : Prop :=
  ∀ x : ℝ, 9990 ≤ x → x ≤ Real.exp 40 * Real.exp (1 / 1000) →
    let δ : ℝ := 1 / (50 * Real.sqrt x)
    let box : (ℝ → ℝ) → (ℝ → ℝ) :=
      fun g u => (1 / (2 * (δ / 16))) * ∫ v in (-(δ / 16))..(δ / 16), g (u + v)
    let zterm : ℂ → ℂ := fun ρ =>
      ((if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0 : ℝ) : ℂ) *
        (((x : ℂ) ^ ρ) / ρ) *
        (Complex.sinh (((δ / 16 : ℝ) : ℂ) * ρ) / (((δ / 16 : ℝ) : ℂ) * ρ)) ^ 16
    Summable (fun ρ : ℂ => ‖zterm ρ‖) ∧
    box^[16] (fun u => Chebyshev.psi (Real.exp u)) (Real.log x) =
      x * (Real.sinh (δ / 16) / (δ / 16)) ^ 16
        - (∑' ρ : ℂ, zterm ρ).re
        - Real.log (2 * Real.pi)
        - (1 / 2 : ℝ) * box^[16] (fun u => Real.log (1 - Real.exp (-2 * u))) (Real.log x)

/-- Classical explicit Riemann-von Mangoldt zero-counting upper bound for `u ≥ 3 * 10^12`:
the total multiplicity of nontrivial zeros with `|Im ρ| ≤ u` is summable and at most `u * log u`. -/
def H3 : Prop :=
  ∀ u : ℝ, (3 * 10 ^ 12 : ℝ) ≤ u →
    Summable (fun ρ : ℂ => if |ρ.im| ≤ u then
      (if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) else 0) ∧
    (∑' ρ : ℂ, if |ρ.im| ≤ u then
      (if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
        ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0) else 0) ≤ u * Real.log u

/-- Finite-height oscillatory zero-sum bound up to height `3 * 10^12` (Büthe 2018). -/
def H4 : Prop :=
  ∀ x : ℝ, 9990 ≤ x → x ≤ Real.exp 40 * Real.exp (1 / 1000) →
    let δ : ℝ := 1 / (50 * Real.sqrt x)
    let zterm : ℂ → ℂ := fun ρ =>
      ((if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
          ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0 : ℝ) : ℂ) *
        (((x : ℂ) ^ ρ) / ρ) *
        (Complex.sinh (((δ / 16 : ℝ) : ℂ) * ρ) / (((δ / 16 : ℝ) : ℂ) * ρ)) ^ 16
    |(∑' ρ : ℂ, if |ρ.im| ≤ (3 * 10 ^ 12 : ℝ) then zterm ρ else 0).re| ≤
      (19 / 20 : ℝ) * Real.sqrt x

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2.H1 := by
  intro h1 h2 h3 h4 t ht_lo ht_hi
  by_cases hsmall : t ≤ 10000
  · exact h1 t ht_lo hsmall
  · push Not at hsmall
    have ht_pos : 0 < t := by linarith
    have hsq_ge : (100 : ℝ) ≤ Real.sqrt t := by
      rw [Real.le_sqrt (by norm_num) ht_pos.le]; norm_num; linarith
    have hsq_pos : 0 < Real.sqrt t := by linarith
    rw [abs_le]
    constructor
    · -- Lower bound: -√t ≤ ψ(t) - t
      let b : ℝ := 1 / (49 * Real.sqrt t)
      let xm : ℝ := t * Real.exp (-b)
      let δm : ℝ := 1 / (50 * Real.sqrt xm)
      have hb_pos : 0 < b := by dsimp [b]; positivity
      have hb_le : b ≤ 1 / 4900 := by
        dsimp [b]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hxm_pos : 0 < xm := by dsimp [xm]; positivity
      have hxm_lo : 9990 ≤ xm := by
        dsimp [xm]
        have hexp_ge : 1 - b ≤ Real.exp (-b) := by linarith [Real.add_one_le_exp (-b)]
        have h1' : (999 / 1000 : ℝ) ≤ Real.exp (-b) := by linarith
        nlinarith
      have hxm_le_t : xm ≤ t := by
        dsimp [xm]
        have : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith
      have hxm_hi : xm ≤ Real.exp 40 * Real.exp (1 / 1000) := by
        have h1' : (1 : ℝ) ≤ Real.exp (1 / 1000) := Real.one_le_exp (by norm_num)
        nlinarith [Real.exp_pos 40]
      have hsq_xm_le : Real.sqrt xm ≤ Real.sqrt t := Real.sqrt_le_sqrt hxm_le_t
      have hsq_xm_ge : (49 / 50 : ℝ) * Real.sqrt t ≤ Real.sqrt xm := by
        rw [Real.le_sqrt (by positivity) hxm_pos.le]
        dsimp [xm]
        have hexp_ge : (49 / 50 : ℝ) ^ 2 ≤ Real.exp (-b) := by
          have : 1 - b ≤ Real.exp (-b) := by linarith [Real.add_one_le_exp (-b)]
          linarith
        rw [mul_pow, Real.sq_sqrt ht_pos.le]
        nlinarith
      have hδm_le_b : δm ≤ b := by
        dsimp [δm, b]
        have hsq_xm_pos : 0 < Real.sqrt xm := Real.sqrt_pos.mpr hxm_pos
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      have hδm_pos : 0 < δm := by
        dsimp [δm]; exact one_div_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr hxm_pos))
      have hδm_le1 : δm ≤ 1 := by linarith
      obtain ⟨hsum_m, hexp_form⟩ := h2 xm hxm_lo hxm_hi
      have hlo_m := h4 xm hxm_lo hxm_hi
      have htail_m := tail_norm_sum_le h3 hxm_lo hxm_hi
      have hzero_bd := zero_sum_abs_re_le hsum_m hlo_m htail_m
      have hzero_hi := (abs_le.mp hzero_bd).2
      have hpsi_ge := (psiSmooth_bounds hδm_pos hxm_pos).2
      have hpsi_mono : Chebyshev.psi (xm * Real.exp δm) ≤ Chebyshev.psi t := by
        apply Chebyshev.psi_mono
        dsimp [xm]
        rw [mul_assoc, ← Real.exp_add]
        have hle1 : Real.exp (-b + δm) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hδm_le_b])
        nlinarith only [ht_pos, hle1]
      have hkf_ge : 1 ≤ (Real.sinh (δm / 16) / (δm / 16)) ^ 16 := kernelFactorReal_ge_one hδm_pos
      have htriv_le0 := (trivSmooth_bounds hδm_pos hδm_le1 hxm_lo).2
      have hdrift : t - xm * (Real.sinh (δm / 16) / (δm / 16)) ^ 16 ≤ (21 / 1000 : ℝ) * Real.sqrt t := by
        have h1' : xm ≤ xm * (Real.sinh (δm / 16) / (δm / 16)) ^ 16 :=
          le_mul_of_one_le_right hxm_pos.le hkf_ge
        have h2' : 1 - b ≤ Real.exp (-b) := by linarith only [Real.add_one_le_exp (-b)]
        have h3' : t - xm ≤ t * b := by
          have hxmeq : xm = t * Real.exp (-b) := rfl
          nlinarith only [hxmeq, h2', ht_pos]
        have htb : t * b = (1 / 49 : ℝ) * Real.sqrt t := by
          have hbeq : b = 1 / (49 * Real.sqrt t) := rfl
          have hsq2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
          rw [hbeq]
          field_simp [hsq_pos.ne']
          linarith only [hsq2]
        linarith only [h1', h3', htb, hsq_pos]
      have hlog_bd : Real.log (2 * Real.pi) ≤ (19 / 1000 : ℝ) * Real.sqrt t := by
        linarith only [log_two_pi_le, hsq_ge]
      have hzero_t : (∑' ρ : ℂ,
          ((if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
              ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0 : ℝ) : ℂ) *
            (((xm : ℂ) ^ ρ) / ρ) *
            (Complex.sinh (((δm / 16 : ℝ) : ℂ) * ρ) / (((δm / 16 : ℝ) : ℂ) * ρ)) ^ 16).re ≤
          (951 / 1000 : ℝ) * Real.sqrt t := by
        exact hzero_hi.trans (mul_le_mul_of_nonneg_left hsq_xm_le (by norm_num))
      have hpsi_t :
          ((fun g u => (1 / (2 * ((1 / (50 * Real.sqrt xm)) / 16))) *
              ∫ v in (-((1 / (50 * Real.sqrt xm)) / 16))..((1 / (50 * Real.sqrt xm)) / 16), g (u + v))^[16]
            (fun u => Chebyshev.psi (Real.exp u)) (Real.log xm)) ≤ Chebyshev.psi t :=
        hpsi_ge.trans hpsi_mono
      rw [hexp_form] at hpsi_t
      have htriv_le0' :
          ((fun g u => (1 / (2 * ((1 / (50 * Real.sqrt xm)) / 16))) *
              ∫ v in (-((1 / (50 * Real.sqrt xm)) / 16))..((1 / (50 * Real.sqrt xm)) / 16), g (u + v))^[16]
            (fun u => Real.log (1 - Real.exp (-2 * u))) (Real.log xm)) ≤ 0 := htriv_le0
      generalize ((fun g u => (1 / (2 * ((1 / (50 * Real.sqrt xm)) / 16))) *
          ∫ v in (-((1 / (50 * Real.sqrt xm)) / 16))..((1 / (50 * Real.sqrt xm)) / 16), g (u + v))^[16]
        (fun u => Real.log (1 - Real.exp (-2 * u))) (Real.log xm)) = trivM at hpsi_t htriv_le0'
      dsimp only [δm] at hdrift hzero_t
      dsimp only at hpsi_t
      linarith only [hpsi_t, htriv_le0', hdrift, hlog_bd, hzero_t, hsq_pos]
    · -- Upper bound: ψ(t) - t ≤ √t
      let a : ℝ := 1 / (50 * Real.sqrt t)
      let xp : ℝ := t * Real.exp a
      let δp : ℝ := 1 / (50 * Real.sqrt xp)
      have ha_pos : 0 < a := by dsimp [a]; positivity
      have ha_le : a ≤ 1 / 5000 := by
        dsimp [a]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith only [hsq_ge]
      have hxp_pos : 0 < xp := by dsimp [xp]; positivity
      have ht_le_xp : t ≤ xp := by
        dsimp [xp]
        have h1' : 1 ≤ Real.exp a := Real.one_le_exp ha_pos.le
        nlinarith only [ht_pos, h1']
      have hxp_lo : 9990 ≤ xp := by linarith only [hsmall, ht_le_xp]
      have hxp_hi : xp ≤ Real.exp 40 * Real.exp (1 / 1000) := by
        dsimp [xp]
        have h1' : Real.exp a ≤ Real.exp (1 / 1000) := Real.exp_le_exp.mpr (by linarith only [ha_le])
        exact mul_le_mul ht_hi h1' (Real.exp_pos a).le (Real.exp_pos 40).le
      have hsq_xp_ge : Real.sqrt t ≤ Real.sqrt xp := Real.sqrt_le_sqrt ht_le_xp
      have hsq_xp_le : Real.sqrt xp ≤ (1001 / 1000 : ℝ) * Real.sqrt t := by
        rw [Real.sqrt_le_left (by positivity)]
        dsimp [xp]
        have hexp_le : Real.exp a ≤ (1001 / 1000 : ℝ) ^ 2 := by
          have h1' := exp_le_one_add_add_sq ha_pos.le (by linarith only [ha_le])
          nlinarith only [h1', ha_pos, ha_le]
        rw [mul_pow, Real.sq_sqrt ht_pos.le]
        nlinarith only [hexp_le, ht_pos]
      have hδp_pos : 0 < δp := by
        dsimp [δp]; exact one_div_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr hxp_pos))
      have hδp_le_a : δp ≤ a := by
        dsimp [δp, a]
        have hsq_xp_pos : 0 < Real.sqrt xp := Real.sqrt_pos.mpr hxp_pos
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hsq_xp_ge]
      have hδp_le100 : δp ≤ 1 / 100 := by linarith only [hδp_le_a, ha_le]
      have hdrift : xp * (Real.sinh (δp / 16) / (δp / 16)) ^ 16 - t ≤ (21 / 1000 : ℝ) * Real.sqrt t := by
        have hkf_le : (Real.sinh (δp / 16) / (δp / 16)) ^ 16 ≤ 1 + δp ^ 2 :=
          kernelFactorReal_le hδp_pos hδp_le100
        have hexp_a : Real.exp a ≤ 1 + a + 2 * a ^ 2 :=
          exp_le_one_add_add_sq ha_pos.le (by linarith only [ha_le])
        have hkf_a : (Real.sinh (δp / 16) / (δp / 16)) ^ 16 ≤ 1 + a ^ 2 := by
          have hsq : δp ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hδp_pos.le hδp_le_a 2
          linarith only [hkf_le, hsq]
        have hkf_nn : 0 ≤ (Real.sinh (δp / 16) / (δp / 16)) ^ 16 :=
          le_trans (by norm_num) (kernelFactorReal_ge_one hδp_pos)
        have hprod : Real.exp a * (Real.sinh (δp / 16) / (δp / 16)) ^ 16 ≤ 1 + a + 4 * a ^ 2 := by
          have hmul := mul_le_mul hexp_a hkf_a hkf_nn (by positivity)
          have ha3 : a ^ 3 ≤ (1 / 4 : ℝ) * a ^ 2 := by nlinarith only [ha_pos, ha_le, sq_nonneg a]
          have ha4 : 2 * a ^ 4 ≤ (1 / 4 : ℝ) * a ^ 2 := by nlinarith only [ha_pos, ha_le, ha3, sq_nonneg a]
          linarith only [hmul, ha3, ha4, sq_nonneg a, show (1 + a + 2 * a ^ 2) * (1 + a ^ 2) = 1 + a + 3 * a ^ 2 + a ^ 3 + 2 * a ^ 4 by ring]
        have hdiff : xp * (Real.sinh (δp / 16) / (δp / 16)) ^ 16 - t ≤ t * (a + 4 * a ^ 2) := by
          have hxpeq : xp = t * Real.exp a := rfl
          nlinarith only [hxpeq, hprod, ht_pos]
        have hta : t * a = (1 / 50 : ℝ) * Real.sqrt t := by
          have haeq : a = 1 / (50 * Real.sqrt t) := rfl
          have hsq2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
          rw [haeq]
          field_simp [hsq_pos.ne']
          linarith only [hsq2]
        have hta2 : t * (4 * a ^ 2) ≤ (1 / 1000 : ℝ) * Real.sqrt t := by
          have h1' : t * (4 * a ^ 2) = 4 * (t * a) * a := by ring
          rw [h1', hta]
          nlinarith only [ha_le, hsq_pos]
        linarith only [hdiff, hta, hta2]
      have hlog_pos : 0 ≤ Real.log (2 * Real.pi) :=
        Real.log_nonneg (by linarith only [Real.pi_gt_three])
      have htriv_lo : -(1 / 500 : ℝ) * Real.sqrt t ≤
          ((fun g u => (1 / (2 * (δp / 16))) * ∫ v in (-(δp / 16))..(δp / 16), g (u + v))^[16]
            (fun u => Real.log (1 - Real.exp (-2 * u))) (Real.log xp)) := by
        have h1' := (trivSmooth_bounds hδp_pos (by linarith only [hδp_le100]) hxp_lo).1
        have hbase_ge : 100 ≤ xp * Real.exp (-δp) := by
          have h2' : 1 - δp ≤ Real.exp (-δp) := by linarith only [Real.add_one_le_exp (-δp)]
          nlinarith only [h2', hxp_lo, hδp_le100]
        have hinv_le : (xp * Real.exp (-δp)) ^ (-2 : ℤ) ≤ 1 / 10000 := by
          rw [zpow_neg, zpow_two, inv_eq_one_div]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hbase_ge]
        have harg_ge : (9999 / 10000 : ℝ) ≤ 1 - (xp * Real.exp (-δp)) ^ (-2 : ℤ) := by
          linarith only [hinv_le]
        have hlog_ge : -(1 / 1000 : ℝ) ≤ Real.log (1 - (xp * Real.exp (-δp)) ^ (-2 : ℤ)) := by
          have hexp_le : Real.exp (-(1 / 1000 : ℝ)) ≤ (9999 / 10000 : ℝ) := by
            have h2' := exp_neg_le (by norm_num : (0 : ℝ) ≤ 1 / 1000)
            linarith only [h2']
          exact (Real.le_log_iff_exp_le (by linarith only [harg_ge])).2 (hexp_le.trans harg_ge)
        have hstep : -(1 / 500 : ℝ) * Real.sqrt t ≤ -(1 / 1000 : ℝ) := by
          linarith only [hsq_ge]
        exact (hstep.trans hlog_ge).trans h1'
      obtain ⟨hsum_p, hexp_form⟩ := h2 xp hxp_lo hxp_hi
      have hlo_p := h4 xp hxp_lo hxp_hi
      have htail_p := tail_norm_sum_le h3 hxp_lo hxp_hi
      have hzero_bd := zero_sum_abs_re_le hsum_p hlo_p htail_p
      have hzero_lo := (abs_le.mp hzero_bd).1
      have hzero_t : -((952 / 1000 : ℝ) * Real.sqrt t) ≤
          (∑' ρ : ℂ,
            ((if riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 then
                ((analyticOrderAt riemannZeta ρ).toNat : ℝ) else 0 : ℝ) : ℂ) *
              (((xp : ℂ) ^ ρ) / ρ) *
              (Complex.sinh (((δp / 16 : ℝ) : ℂ) * ρ) / (((δp / 16 : ℝ) : ℂ) * ρ)) ^ 16).re := by
        have hmul : (951 / 1000 : ℝ) * Real.sqrt xp ≤ (952 / 1000 : ℝ) * Real.sqrt t := by
          nlinarith only [hsq_xp_le, hsq_pos]
        linarith only [hzero_lo, hmul]
      have hpsi_le := (psiSmooth_bounds hδp_pos hxp_pos).1
      have hpsi_mono : Chebyshev.psi t ≤ Chebyshev.psi (xp * Real.exp (-δp)) := by
        apply Chebyshev.psi_mono
        dsimp [xp]
        rw [mul_assoc, ← Real.exp_add]
        have h1' : 1 ≤ Real.exp (a + -δp) := Real.one_le_exp (by linarith only [hδp_le_a])
        nlinarith only [ht_pos, h1']
      have hpsi_t : Chebyshev.psi t ≤
          ((fun g u => (1 / (2 * ((1 / (50 * Real.sqrt xp)) / 16))) *
              ∫ v in (-((1 / (50 * Real.sqrt xp)) / 16))..((1 / (50 * Real.sqrt xp)) / 16), g (u + v))^[16]
            (fun u => Chebyshev.psi (Real.exp u)) (Real.log xp)) :=
        hpsi_mono.trans hpsi_le
      rw [hexp_form] at hpsi_t
      have htriv_lo' : -(1 / 500 : ℝ) * Real.sqrt t ≤
          ((fun g u => (1 / (2 * ((1 / (50 * Real.sqrt xp)) / 16))) *
              ∫ v in (-((1 / (50 * Real.sqrt xp)) / 16))..((1 / (50 * Real.sqrt xp)) / 16), g (u + v))^[16]
            (fun u => Real.log (1 - Real.exp (-2 * u))) (Real.log xp)) := htriv_lo
      generalize ((fun g u => (1 / (2 * ((1 / (50 * Real.sqrt xp)) / 16))) *
          ∫ v in (-((1 / (50 * Real.sqrt xp)) / 16))..((1 / (50 * Real.sqrt xp)) / 16), g (u + v))^[16]
        (fun u => Real.log (1 - Real.exp (-2 * u))) (Real.log xp)) = trivP at hpsi_t htriv_lo'
      dsimp only [δp] at hdrift hzero_t
      dsimp only at hpsi_t
      linarith only [hpsi_t, htriv_lo', hdrift, hlog_pos, hzero_t, hsq_pos]

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R2_H1_R1
