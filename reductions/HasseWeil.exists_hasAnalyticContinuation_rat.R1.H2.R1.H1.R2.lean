import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries

-- Credit: @bigdegenenergy

/-!
Real-axis theta decay reduction for Hasse-Weil analytic continuation over Q.

Reduces `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1.H1` (existence of an entire
completed L-function matching `(2 * pi)^(-x) * Gamma(x) * E.LSeries x` for real `x > 2`) to:

1. `H1`: Absolute convergence of `E.LSeries` on the real ray `x > 2`.
2. `H2`: Rapid decay as `u -> atTop` of the real-axis exponential series
   `t |-> tsum_n E.LFunction n * exp (-2 * pi * n * t)` evaluated at `t = 1 / u`.

Unconditionally in `main`, we prove from `H1` that `E.LFunction` has cubic growth, so the
real-axis exponential series converges uniformly on `[a, infty)` for every `a > 0`, is continuous
on `(0, infty)`, decays exponentially as `t -> atTop`, and has Mellin transform
`(2 * pi)^(-x) * Gamma(x) * E.LSeries x` for `x > 2`. Combining with `H2` yields a strong
FE-pair whose Mellin transform is entire by `IsStrongFEPair.differentiable_Λ`.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2

open Filter MeasureTheory Set Asymptotics Complex Real

/-- Absolute convergence of `E.LSeries` on the real ray `x > 2`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (x : ℝ), 2 < x →
    LSeriesSummable ((↑) ∘ E.LFunction) (x : ℂ)

/-- Rapid decay of the real-axis exponential series attached to `E.LFunction` at `0+`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (r : ℝ),
    (fun u : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
      ((Real.exp (-2 * Real.pi * (n : ℝ) * (1 / u)) : ℝ) : ℂ)) =O[Filter.atTop]
      (fun u : ℝ => u ^ r)

lemma coeff_cubic_bound (E : WeierstrassCurve ℚ)
    (h3 : LSeriesSummable ((↑) ∘ E.LFunction) (3 : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ 3 := by
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term ((↑) ∘ E.LFunction) (3 : ℂ) n‖) := h3.norm
  refine ⟨∑' n : ℕ, ‖LSeries.term ((↑) ∘ E.LFunction) (3 : ℂ) n‖,
    tsum_nonneg (fun _ => norm_nonneg _), fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hle : ‖LSeries.term ((↑) ∘ E.LFunction) (3 : ℂ) n‖ ≤
        ∑' k : ℕ, ‖LSeries.term ((↑) ∘ E.LFunction) (3 : ℂ) k‖ :=
      hnorm.le_tsum n (fun _ _ => norm_nonneg _)
    rw [LSeries.term_of_ne_zero hn.ne', Function.comp_apply, norm_div] at hle
    have hpow : ‖(n : ℂ) ^ (3 : ℂ)‖ = (n : ℝ) ^ 3 := by
      have h1 : (3 : ℂ) = ((3 : ℕ) : ℂ) := by norm_num
      rw [h1, Complex.cpow_natCast, norm_pow, Complex.norm_natCast]
    rw [hpow] at hle
    have hpos : (0 : ℝ) < (n : ℝ) ^ 3 := by positivity
    exact (div_le_iff₀ hpos).mp hle

lemma exp_neg_mul_le_inv_pow_five {y : ℝ} (hy : 0 ≤ y) :
    y ^ 5 * Real.exp (-y) ≤ 3125 := by
  have h1 : y / 5 ≤ Real.exp (y / 5) := by linarith [Real.add_one_le_exp (y / 5)]
  have h2 : (y / 5) ^ 5 ≤ (Real.exp (y / 5)) ^ 5 :=
    pow_le_pow_left₀ (by positivity) h1 5
  rw [← Real.exp_nat_mul] at h2
  have h3 : (5 : ℕ) * (y / 5) = y := by push_cast; ring
  rw [h3] at h2
  have h4 : y ^ 5 ≤ 3125 * Real.exp y := by
    have : (y / 5) ^ 5 = y ^ 5 / 3125 := by ring
    rw [this] at h2
    linarith
  calc y ^ 5 * Real.exp (-y)
      ≤ (3125 * Real.exp y) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
    _ = 3125 * (Real.exp y * Real.exp (-y)) := by ring
    _ = 3125 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

lemma summable_pow_three_mul_exp {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) :
    Summable (fun n : ℕ => C * (n : ℝ) ^ 3 * Real.exp (-c * (n : ℝ))) := by
  have hinv : Summable (fun n : ℕ => (C * 3125 / c ^ 5) * ((n : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hinv
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h5 := exp_neg_mul_le_inv_pow_five (y := c * (n : ℝ)) (by positivity)
    have hcn5 : (c * (n : ℝ)) ^ 5 = c ^ 5 * (n : ℝ) ^ 5 := mul_pow c (n : ℝ) 5
    have hneg : -(c * (n : ℝ)) = -c * (n : ℝ) := by ring
    rw [hneg] at h5
    have hstep : (n : ℝ) ^ 3 * Real.exp (-c * (n : ℝ)) ≤ (3125 / c ^ 5) * ((n : ℝ) ^ 2)⁻¹ := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℝ) < c ^ 5)]
      have hmul : (n : ℝ) ^ 3 * Real.exp (-c * (n : ℝ)) * c ^ 5 * (n : ℝ) ^ 2 =
          (c * (n : ℝ)) ^ 5 * Real.exp (-c * (n : ℝ)) := by
        rw [hcn5]; ring
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)]
      rw [hmul]
      exact h5
    calc C * (n : ℝ) ^ 3 * Real.exp (-c * (n : ℝ))
        = C * ((n : ℝ) ^ 3 * Real.exp (-c * (n : ℝ))) := by ring
      _ ≤ C * ((3125 / c ^ 5) * ((n : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hstep hC
      _ = C * 3125 / c ^ 5 * ((n : ℝ) ^ 2)⁻¹ := by ring

lemma summable_theta_term {E : WeierstrassCurve ℚ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ 3) {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ =>
      (E.LFunction n : ℂ) * ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)) := by
  refine Summable.of_norm_bounded
    (g := fun n : ℕ => C * (n : ℝ) ^ 3 * Real.exp (-(2 * Real.pi * t) * (n : ℝ)))
    (summable_pow_three_mul_exp hC (by positivity)) fun n => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hexp : -2 * Real.pi * (n : ℝ) * t = -(2 * Real.pi * t) * (n : ℝ) := by ring
  rw [hexp]
  exact mul_le_mul_of_nonneg_right (hb n) (Real.exp_pos _).le

lemma continuousOn_theta {E : WeierstrassCurve ℚ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ 3) :
    ContinuousOn
      (fun t : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
        ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ))
      (Set.Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  have ha_pos : 0 < t₀ / 2 := half_pos ht₀_pos
  have hcont_Ici : ContinuousOn
      (fun t : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
        ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ))
      (Set.Ici (t₀ / 2)) := by
    refine continuousOn_tsum (u := fun n : ℕ =>
      C * (n : ℝ) ^ 3 * Real.exp (-(2 * Real.pi * (t₀ / 2)) * (n : ℝ)))
      (fun n => ?_) (summable_pow_three_mul_exp hC (by positivity)) (fun n t ht => ?_)
    · exact (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).continuousOn
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hle_exp : Real.exp (-2 * Real.pi * (n : ℝ) * t) ≤
          Real.exp (-(2 * Real.pi * (t₀ / 2)) * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hpi : 0 ≤ 2 * Real.pi * (n : ℝ) := by positivity
        have ht_ge : t₀ / 2 ≤ t := ht
        nlinarith
      exact (mul_le_mul_of_nonneg_right (hb n) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hle_exp (by positivity))
  have hmem : Set.Ici (t₀ / 2) ∈ nhds t₀ := Ici_mem_nhds (by linarith)
  exact (hcont_Ici.continuousAt hmem).continuousWithinAt

lemma theta_isBigO_atTop {E : WeierstrassCurve ℚ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ 3) (r : ℝ) :
    (fun t : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
      ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)) =O[Filter.atTop]
      (fun t : ℝ => t ^ r) := by
  have hsum_pi : Summable (fun n : ℕ => C * (n : ℝ) ^ 3 * Real.exp (-Real.pi * (n : ℝ))) :=
    summable_pow_three_mul_exp hC Real.pi_pos
  set M : ℝ := ∑' n : ℕ, C * (n : ℝ) ^ 3 * Real.exp (-Real.pi * (n : ℝ))
  have hexp_O :
      (fun t : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
        ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)) =O[Filter.atTop]
        (fun t : ℝ => Real.exp (-Real.pi * t)) := by
    refine IsBigO.of_bound M ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := by linarith
    have hnorm_sum : Summable (fun n : ℕ =>
        ‖(E.LFunction n : ℂ) * ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)‖) :=
      (summable_theta_term hC hb ht_pos).norm
    have hterm_le : ∀ n : ℕ,
        ‖(E.LFunction n : ℂ) * ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)‖ ≤
          Real.exp (-Real.pi * t) * (C * (n : ℝ) ^ 3 * Real.exp (-Real.pi * (n : ℝ))) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hexp_le : Real.exp (-2 * Real.pi * (n : ℝ) * t) ≤
            Real.exp (-Real.pi * t) * Real.exp (-Real.pi * (n : ℝ)) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hpi : 0 < Real.pi := Real.pi_pos
          have hpi_t : 0 < Real.pi * t := mul_pos hpi ht_pos
          have hpi_n : 0 < Real.pi * (n : ℝ) := mul_pos hpi (by linarith)
          have h1 : Real.pi * t ≤ Real.pi * (n : ℝ) * t := by
            have := mul_le_mul_of_nonneg_left hn1 hpi_t.le
            linarith
          have h2 : Real.pi * (n : ℝ) ≤ Real.pi * (n : ℝ) * t := by
            have := mul_le_mul_of_nonneg_left ht hpi_n.le
            linarith
          linarith
        calc ‖(E.LFunction n : ℂ)‖ * Real.exp (-2 * Real.pi * (n : ℝ) * t)
            ≤ (C * (n : ℝ) ^ 3) * (Real.exp (-Real.pi * t) * Real.exp (-Real.pi * (n : ℝ))) :=
              mul_le_mul (hb n) hexp_le (Real.exp_pos _).le (by positivity)
          _ = Real.exp (-Real.pi * t) * (C * (n : ℝ) ^ 3 * Real.exp (-Real.pi * (n : ℝ))) := by
              ring
    have hbound : ‖∑' n : ℕ, (E.LFunction n : ℂ) *
        ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)‖ ≤
        Real.exp (-Real.pi * t) * M := by
      calc ‖∑' n : ℕ, (E.LFunction n : ℂ) *
            ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)‖
          ≤ ∑' n : ℕ, ‖(E.LFunction n : ℂ) *
              ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)‖ :=
            norm_tsum_le_tsum_norm hnorm_sum
        _ ≤ ∑' n : ℕ, Real.exp (-Real.pi * t) *
              (C * (n : ℝ) ^ 3 * Real.exp (-Real.pi * (n : ℝ))) :=
            hnorm_sum.tsum_le_tsum hterm_le (hsum_pi.mul_left _)
        _ = Real.exp (-Real.pi * t) * M := tsum_mul_left
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    linarith
  exact hexp_O.trans (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos r).isBigO

lemma mellin_theta_eq {E : WeierstrassCurve ℚ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n : ℕ, ‖(E.LFunction n : ℂ)‖ ≤ C * (n : ℝ) ^ 3)
    {x : ℝ} (hx : 2 < x) (hsumm : LSeriesSummable ((↑) ∘ E.LFunction) (x : ℂ)) :
    mellin
      (fun t : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
        ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ))
      (x : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(x : ℂ)) * Complex.Gamma (x : ℂ) * E.LSeries (x : ℂ) := by
  have hx_pos : 0 < (x : ℂ).re := by simp; linarith
  have hq : ∀ n : ℕ, (E.LFunction n : ℂ) = 0 ∨ 0 < 2 * (n : ℝ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Or.inl (by simp)
    · exact Or.inr (by positivity)
  have hF : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasSum (fun n : ℕ => (E.LFunction n : ℂ) *
        ((Real.exp (-Real.pi * (2 * (n : ℝ)) * t) : ℝ) : ℂ))
        (∑' n : ℕ, (E.LFunction n : ℂ) *
          ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)) := by
    intro t ht
    have hs := (summable_theta_term hC hb ht).hasSum
    refine hs.congr_fun fun n => ?_
    congr 2
    ring
  have h_sum : Summable (fun n : ℕ => ‖(E.LFunction n : ℂ)‖ / (2 * (n : ℝ)) ^ (x : ℂ).re) := by
    have hnorm := hsumm.norm.mul_left ((2 : ℝ) ^ (-x))
    refine hnorm.congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn.ne', Function.comp_apply, norm_div,
        Complex.norm_natCast_cpow_of_pos hn, Complex.ofReal_re,
        Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) (Nat.cast_nonneg n),
        Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2)]
      field_simp
  have hm := hasSum_mellin_pi_mul hq hx_pos hF h_sum
  have hterm_eq : ∀ n : ℕ,
      (Real.pi : ℂ) ^ (-(x : ℂ)) * Complex.Gamma (x : ℂ) * (E.LFunction n : ℂ) /
        ((2 * (n : ℝ) : ℝ) : ℂ) ^ (x : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(x : ℂ)) * Complex.Gamma (x : ℂ) *
        LSeries.term ((↑) ∘ E.LFunction) (x : ℂ) n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn.ne', Function.comp_apply]
      have h2n : ((2 * (n : ℝ) : ℝ) : ℂ) ^ (x : ℂ) =
          ((2 : ℝ) : ℂ) ^ (x : ℂ) * ((n : ℝ) : ℂ) ^ (x : ℂ) := by
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) (Nat.cast_nonneg n)]
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ^ (-(x : ℂ)) =
          ((2 : ℝ) : ℂ) ^ (-(x : ℂ)) * (Real.pi : ℂ) ^ (-(x : ℂ)) := by
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) Real.pi_pos.le]
      rw [h2n, h2pi, Complex.cpow_neg, Complex.cpow_neg]
      simp only [Complex.ofReal_natCast, Complex.ofReal_ofNat, div_eq_mul_inv, mul_inv]
      ring
  have hm' : HasSum (fun n : ℕ =>
      ((2 * Real.pi : ℝ) : ℂ) ^ (-(x : ℂ)) * Complex.Gamma (x : ℂ) *
        LSeries.term ((↑) ∘ E.LFunction) (x : ℂ) n)
      (mellin
        (fun t : ℝ => ∑' n : ℕ, (E.LFunction n : ℂ) *
          ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ))
        (x : ℂ)) :=
    hm.congr_fun (fun n => (hterm_eq n).symm)
  rw [← hm'.tsum_eq, tsum_mul_left]
  rfl

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1.H1 := by
  intro h1 h2 E hE
  obtain ⟨C, hC, hb⟩ := coeff_cubic_bound E (h1 E 3 (by norm_num))
  let F : ℝ → ℂ := fun t => ∑' n : ℕ, (E.LFunction n : ℂ) *
    ((Real.exp (-2 * Real.pi * (n : ℝ) * t) : ℝ) : ℂ)
  have hcont_f : ContinuousOn F (Set.Ioi 0) :=
    continuousOn_theta hC hb
  let g : ℝ → ℂ := fun u => (((u : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ) * F (1 / u)
  have hcont_g : ContinuousOn g (Set.Ioi 0) := by
    have hpow : ContinuousOn (fun u : ℝ => (((u : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ)) (Set.Ioi 0) :=
      Complex.continuous_ofReal.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun u hu => Or.inl (ne_of_gt hu))
    have hinv : ContinuousOn (fun u : ℝ => (1 : ℝ) / u) (Set.Ioi 0) :=
      continuousOn_const.div continuousOn_id fun u hu => ne_of_gt hu
    have hmaps : Set.MapsTo (fun u : ℝ => (1 : ℝ) / u) (Set.Ioi 0) (Set.Ioi 0) :=
      fun u hu => Set.mem_Ioi.mpr (one_div_pos.mpr (Set.mem_Ioi.mp hu))
    exact hpow.mul (hcont_f.comp hinv hmaps)
  let P : WeakFEPair ℂ := {
    f := F
    g := g
    k := 2
    ε := 1
    f₀ := 0
    g₀ := 0
    hf_int := hcont_f.locallyIntegrableOn measurableSet_Ioi
    hg_int := hcont_g.locallyIntegrableOn measurableSet_Ioi
    hk := by norm_num
    hε := one_ne_zero
    h_feq := fun u hu => by
      have hu_pos : 0 < u := hu
      dsimp only [g]
      rw [smul_eq_mul, one_mul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hu_pos]
      norm_num
    hf_top := fun r => by
      simpa only [sub_zero] using theta_isBigO_atTop hC hb r
    hg_top := fun r => by
      simp only [sub_zero]
      have hdecay := h2 E (r + 2)
      have hpow_O : (fun u : ℝ => (((u : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ)) =O[Filter.atTop]
          (fun u : ℝ => u ^ (-2 : ℝ)) := by
        refine IsBigO.of_bound 1 ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        rw [Complex.norm_real, one_mul]
      have hmul := hpow_O.mul hdecay
      refine hmul.congr' (EventuallyEq.of_eq rfl) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      rw [← Real.rpow_add hu]
      ring_nf
  }
  have hStrong : IsStrongFEPair P := ⟨rfl, rfl⟩
  refine ⟨P.Λ, hStrong.differentiable_Λ, fun x hx => ?_⟩
  rw [hStrong.Λ_eq]
  exact mellin_theta_eq hC hb hx (h1 E x hx)

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2
