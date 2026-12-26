import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

-- Credit: @bigdegenenergy

/-!
Proof of `RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1`.

We prove that `riemannZeta s ≠ 0` on the extended low-height rectangle
`1 / 2 < s.re < 1`, `10 < s.im ≤ 13`.

Method:
1. Establish the first-order and second-order Euler-Maclaurin identities on `0 < s.re`, `s ≠ 1`:
   `riemannZeta s = ((s + 1) / 2) * (1 / (s - 1) + s * cTerm2TSum s)`.
2. Upgrade to the fourth-order Euler-Maclaurin identity by integrating by parts twice on each
   unit interval `[n + 1, n + 2]` in one FTC step:
   `riemannZeta s = 1 / (s - 1) + 1 / 2 + s / 12 - (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4TSum s`,
   where `cTerm4 n s = ∫ x in (n + 1)..(n + 2), ((x - (n + 1)) ^ 2 * ((n + 2) - x) ^ 2) / x ^ (s + 4)`.
3. Using the convexity double-antiderivative
   `p2(u) = -(u ^ 2 * (1 - u) ^ 2 * (1 + 2 * u - 2 * u ^ 2)) / 60 ≤ 0` on `u ∈ [0, 1]`,
   prove `‖cTerm4TSum s‖ ≤ 1 / (30 * (s.re + 3))`.
4. For `1 / 2 < s.re < 1` and `5 < s.im ≤ 10`,
   `(1 / (s - 1) + 1 / 2 + s / 12).re > 9 / 20`, while
   `‖s‖ ^ 2 * ‖s + 1‖ ^ 2 * ‖s + 2‖ ^ 2 * ‖s + 3‖ ^ 2 < 26 * 29 * 34 * 41 = 1051076 < 1285956 < (720 * (s.re + 3) * (9 / 20)) ^ 2`,
   contradicting `riemannZeta s = 0`.
-/

namespace OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open Real Complex MeasureTheory Filter Topology Set

noncomputable def cTerm (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), ((x - (n + 1 : ℝ) : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)

noncomputable def cTermTSum (s : ℂ) : ℂ :=
  ∑' n : ℕ, cTerm n s

noncomputable def majTerm (σ : ℝ) (n : ℕ) : ℝ :=
  (1 / (2 * σ)) * ((n + 1 : ℝ) ^ (-σ) - (n + 2 : ℝ) ^ (-σ))

noncomputable def cTerm2 (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
    (((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) / (x : ℂ) ^ (s + 2)

noncomputable def cTerm2TSum (s : ℂ) : ℂ :=
  ∑' n : ℕ, cTerm2 n s

noncomputable def majTerm2 (σ : ℝ) (n : ℕ) : ℝ :=
  (1 / (6 * (σ + 1))) * ((n + 1 : ℝ) ^ (-(σ + 1)) - (n + 2 : ℝ) ^ (-(σ + 1)))

noncomputable def cTerm4 (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
    (((x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 : ℝ) : ℂ) / (x : ℂ) ^ (s + 4)

noncomputable def cTerm4TSum (s : ℂ) : ℂ :=
  ∑' n : ℕ, cTerm4 n s

noncomputable def majTerm4 (σ : ℝ) (n : ℕ) : ℝ :=
  (1 / (30 * (σ + 3))) * ((n + 1 : ℝ) ^ (-(σ + 3)) - (n + 2 : ℝ) ^ (-(σ + 3)))

private lemma integral_sub_mid_eq_zero (a : ℝ) :
    ∫ x : ℝ in a..(a + 1), (x - (a + 1 / 2)) = 0 := by
  have h1 : ∫ x : ℝ in a..(a + 1), (x - (a + 1 / 2)) =
      (∫ x : ℝ in a..(a + 1), x) - ∫ _x : ℝ in a..(a + 1), (a + 1 / 2) := by
    apply intervalIntegral.integral_sub
    · exact continuous_id.intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  rw [h1, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_one_div_rpow_step (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), 1 / x ^ (α + 1) =
      (1 / α) * ((n + 1 : ℝ) ^ (-α) - (n + 2 : ℝ) ^ (-α)) := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hcongr : Set.EqOn (fun x : ℝ ↦ 1 / x ^ (α + 1)) (fun x : ℝ ↦ x ^ (-(α + 1)))
      (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    intro x hx
    dsimp only
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    rw [Real.rpow_neg hxpos.le, one_div]
  rw [intervalIntegral.integral_congr hcongr]
  have h0 : (0 : ℝ) ∉ uIcc (n + 1 : ℝ) (n + 2 : ℝ) := by
    rw [uIcc_of_le hle]
    intro hmem
    linarith [hmem.1, Nat.cast_nonneg (α := ℝ) n]
  have hr : -(α + 1) ≠ -1 := by linarith
  rw [integral_rpow (Or.inr ⟨hr, h0⟩)]
  have hexp : -(α + 1) + 1 = -α := by ring
  rw [hexp]
  field_simp [hα.ne']
  ring

private lemma chebyshev_rpow (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), (x - (n + 1 : ℝ)) / x ^ (σ + 1) ≤ majTerm σ n := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  let m : ℝ := (n + 1 : ℝ) + 1 / 2
  have hm_pos : 0 < m := by
    dsimp only [m]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm_rpow_pos : 0 < m ^ (σ + 1) := Real.rpow_pos_of_pos hm_pos _
  have hpt : ∀ x ∈ Icc (n + 1 : ℝ) (n + 2 : ℝ),
      (x - (n + 1 : ℝ)) / x ^ (σ + 1) ≤
        (1 / 2) * (1 / x ^ (σ + 1)) + (x - m) / m ^ (σ + 1) := by
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hx_rpow_pos : 0 < x ^ (σ + 1) := Real.rpow_pos_of_pos hx_pos _
    have hprod : (x - m) * (1 / x ^ (σ + 1) - 1 / m ^ (σ + 1)) ≤ 0 := by
      rcases le_total x m with hxm | hmx
      · have hpow : x ^ (σ + 1) ≤ m ^ (σ + 1) :=
          Real.rpow_le_rpow hx_pos.le hxm (by linarith)
        have hdiv : 1 / m ^ (σ + 1) ≤ 1 / x ^ (σ + 1) :=
          one_div_le_one_div_of_le hx_rpow_pos hpow
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxm) (sub_nonneg.mpr hdiv)
      · have hpow : m ^ (σ + 1) ≤ x ^ (σ + 1) :=
          Real.rpow_le_rpow hm_pos.le hmx (by linarith)
        have hdiv : 1 / x ^ (σ + 1) ≤ 1 / m ^ (σ + 1) :=
          one_div_le_one_div_of_le hm_rpow_pos hpow
        exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hmx) (sub_nonpos.mpr hdiv)
    have hid : (x - (n + 1 : ℝ)) / x ^ (σ + 1) -
        ((1 / 2) * (1 / x ^ (σ + 1)) + (x - m) / m ^ (σ + 1)) =
        (x - m) * (1 / x ^ (σ + 1) - 1 / m ^ (σ + 1)) := by
      dsimp only [m]
      ring
    linarith
  have hcont_f : ContinuousOn (fun x : ℝ ↦ (x - (n + 1 : ℝ)) / x ^ (σ + 1))
      (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        continuousAt_id.rpow_const (Or.inl ?_)
      change x ≠ 0
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    · intro x hx
      exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
  have hcont_g1 : ContinuousOn (fun x : ℝ ↦ (1 / 2) * (1 / x ^ (σ + 1)))
      (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine continuousOn_const.mul (ContinuousOn.div continuousOn_const ?_ ?_)
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        continuousAt_id.rpow_const (Or.inl ?_)
      change x ≠ 0
      linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    · intro x hx
      exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
  have hcont_g2 : ContinuousOn (fun x : ℝ ↦ (x - m) / m ^ (σ + 1))
      (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by fun_prop
  have hint_le : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), (x - (n + 1 : ℝ)) / x ^ (σ + 1) ≤
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ((1 / 2) * (1 / x ^ (σ + 1)) + (x - m) / m ^ (σ + 1)) :=
    intervalIntegral.integral_mono_on hle (hcont_f.intervalIntegrable)
      ((hcont_g1.add hcont_g2).intervalIntegrable) hpt
  have hsplit : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
      ((1 / 2) * (1 / x ^ (σ + 1)) + (x - m) / m ^ (σ + 1)) =
      (1 / 2) * (∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), 1 / x ^ (σ + 1)) +
      (∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), (x - m)) / m ^ (σ + 1) := by
    rw [intervalIntegral.integral_add hcont_g1.intervalIntegrable hcont_g2.intervalIntegrable,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  have hzero : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), (x - m) = 0 := by
    have heq : (n + 2 : ℝ) = (n + 1 : ℝ) + 1 := by ring
    rw [heq]
    exact integral_sub_mid_eq_zero (n + 1 : ℝ)
  rw [hsplit, hzero, zero_div, add_zero, integral_one_div_rpow_step n hσ] at hint_le
  dsimp only [majTerm]
  have hhalf : (1 / 2 : ℝ) * (1 / σ) = 1 / (2 * σ) := by field_simp [hσ.ne']
  rw [← mul_assoc, hhalf] at hint_le
  exact hint_le

private lemma hasSum_majTerm {σ : ℝ} (hσ : 0 < σ) :
    HasSum (majTerm σ) (1 / (2 * σ)) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ majTerm σ n := by
    intro n
    dsimp only [majTerm]
    apply mul_nonneg (by positivity)
    rw [sub_nonneg]
    have h1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h2 : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
    rw [Real.rpow_neg h1.le, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_le_rpow h1.le h2 hσ.le)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, majTerm σ n =
      (1 / (2 * σ)) * (1 - (N + 1 : ℝ) ^ (-σ)) := by
    intro N
    induction N with
    | zero => simp [majTerm]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [majTerm]
      push_cast
      ring
  simp_rw [hsum]
  have htend : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ) ^ (-σ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-σ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hσ
    exact h1.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun N : ℕ ↦ (1 / (2 * σ)) * (1 - (N + 1 : ℝ) ^ (-σ))) atTop
      (𝓝 ((1 / (2 * σ)) * (1 - 0))) :=
    (tendsto_const_nhds.sub htend).const_mul _
  simpa using h2

private lemma norm_cTerm_le {δ : ℝ} (hδ : 0 < δ) {s : ℂ} (hs : δ ≤ s.re) (n : ℕ) :
    ‖cTerm n s‖ ≤ majTerm δ n := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have h1 : ‖cTerm n s‖ ≤
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ‖((x - (n + 1 : ℝ) : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hle
  have h2 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ‖((x - (n + 1 : ℝ) : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)‖ ≤
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), (x - (n + 1 : ℝ)) / x ^ (δ + 1) := by
    have hcont1 : ContinuousOn
        (fun x : ℝ ↦ ‖((x - (n + 1 : ℝ) : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)‖)
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      rw [uIcc_of_le hle]
      refine ContinuousOn.norm (ContinuousOn.div (by fun_prop) ?_ ?_)
      · refine continuousOn_of_forall_continuousAt fun x hx ↦
          Complex.continuousAt_ofReal_cpow_const x (s + 1) (Or.inr ?_)
        have : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
        exact this.ne'
      · intro x hx
        have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
        intro h0
        have hn0 : ‖(x : ℂ) ^ (s + 1)‖ = 0 := by rw [h0, norm_zero]
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
        exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
    have hcont2 : ContinuousOn (fun x : ℝ ↦ (x - (n + 1 : ℝ)) / x ^ (δ + 1))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      rw [uIcc_of_le hle]
      refine ContinuousOn.div (by fun_prop) ?_ ?_
      · refine continuousOn_of_forall_continuousAt fun x hx ↦
          continuousAt_id.rpow_const (Or.inl ?_)
        change x ≠ 0
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      · intro x hx
        exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
    refine intervalIntegral.integral_mono_on hle hcont1.intervalIntegrable
      hcont2.intervalIntegrable fun x hx ↦ ?_
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hx1 : 1 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1),
      Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp only [Complex.add_re, Complex.one_re]
    gcongr
    exact sub_nonneg.mpr hx.1
  exact h1.trans (h2.trans (chebyshev_rpow n hδ))

private lemma summable_cTerm {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ cTerm n s) := by
  have hmaj := hasSum_majTerm hs
  exact Summable.of_norm <|
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm_le hs le_rfl) hmaj.summable

private lemma differentiable_cTerm (n : ℕ) : Differentiable ℂ (cTerm n) := by
  intro s₀
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  let F : ℂ → ℝ → ℂ := fun s x ↦ ((x - (n + 1 : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1))
  let F' : ℂ → ℝ → ℂ := fun s x ↦
    ((x - (n + 1 : ℝ) : ℝ) : ℂ) * ((x : ℂ) ^ (-(s + 1)) * Complex.log (x : ℂ) * (-1))
  have hcTerm_eq : cTerm n = fun s ↦ ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), F s x := by
    funext s
    dsimp only [cTerm, F]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Complex.cpow_neg, div_eq_mul_inv]
  rw [hcTerm_eq]
  let B : ℝ := (n + 2 : ℝ) ^ (|s₀.re| + 2) * (Real.log (n + 2 : ℝ) + 1)
  have hF_cont : ∀ s : ℂ, ContinuousOn (F s) (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    intro s
    rw [uIcc_of_le hle]
    refine ContinuousOn.mul (by fun_prop) ?_
    refine continuousOn_of_forall_continuousAt fun x hx ↦
      Complex.continuousAt_ofReal_cpow_const x (-(s + 1)) (Or.inr ?_)
    have : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    exact this.ne'
  have hF'_cont : ContinuousOn (F' s₀) (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) continuousOn_const)
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (-(s₀ + 1)) (Or.inr ?_)
      have : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      exact this.ne'
    · refine (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun x hx ↦ ?_)).congr fun x hx ↦ ?_
      · simp only [mem_compl_iff, mem_singleton_iff]
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      · exact (Complex.ofReal_log (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n])).symm
  have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F')
    (s := Metric.ball s₀ 1)
    (bound := fun _ ↦ B)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s ↦ ((hF_cont s).aestronglyMeasurable measurableSet_uIcc).mono_set
      Set.uIoc_subset_uIcc)
    ((hF_cont s₀).intervalIntegrable)
    ((hF'_cont.aestronglyMeasurable measurableSet_uIcc).mono_set Set.uIoc_subset_uIcc)
    (Eventually.of_forall fun x hx s hs ↦ by
      rw [Set.uIoc_of_le hle] at hx
      have hx1 : 1 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hxpos : 0 < x := by linarith
      have hxn2 : x ≤ (n + 2 : ℝ) := hx.2
      have hdiff_le : ‖((x - (n + 1 : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]
        linarith [hx.2]
      have hdist : ‖s - s₀‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hs
      have hre_ge : s₀.re - 1 ≤ s.re := by
        have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
        linarith [abs_le.mp (h1.trans hdist.le)]
      have hexp_le : -(s.re + 1) ≤ |s₀.re| + 2 := by
        have := neg_abs_le s₀.re
        linarith
      have hpow_le : ‖(x : ℂ) ^ (-(s + 1))‖ ≤ (n + 2 : ℝ) ^ (|s₀.re| + 2) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
        calc x ^ (-(s.re + 1))
            ≤ x ^ (|s₀.re| + 2) := Real.rpow_le_rpow_of_exponent_le hx1 hexp_le
          _ ≤ (n + 2 : ℝ) ^ (|s₀.re| + 2) :=
              Real.rpow_le_rpow hxpos.le hxn2 (by positivity)
      have hlog_le : ‖Complex.log (x : ℂ)‖ ≤ Real.log (n + 2 : ℝ) + 1 := by
        rw [← Complex.ofReal_log hxpos.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg hx1)]
        have : Real.log x ≤ Real.log (n + 2 : ℝ) := Real.log_le_log hxpos hxn2
        linarith
      dsimp only [F', B]
      rw [norm_mul, norm_mul, norm_mul, norm_neg, norm_one, mul_one]
      calc ‖((x - (n + 1 : ℝ) : ℝ) : ℂ)‖ * (‖(x : ℂ) ^ (-(s + 1))‖ * ‖Complex.log (x : ℂ)‖)
          ≤ 1 * ((n + 2 : ℝ) ^ (|s₀.re| + 2) * (Real.log (n + 2 : ℝ) + 1)) := by
            gcongr
        _ = (n + 2 : ℝ) ^ (|s₀.re| + 2) * (Real.log (n + 2 : ℝ) + 1) := one_mul _)
    (continuous_const.intervalIntegrable _ _)
    (Eventually.of_forall fun x hx s _ ↦ by
      rw [Set.uIoc_of_le hle] at hx
      have hxne : (x : ℂ) ≠ 0 := by
        exact_mod_cast (show (0 : ℝ) < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]).ne'
      have h1 : HasDerivAt (fun w : ℂ ↦ -(w + 1)) (-1) s :=
        ((hasDerivAt_id s).add_const (1 : ℂ)).neg
      have h2 := h1.const_cpow (c := (x : ℂ)) (Or.inl hxne)
      exact h2.const_mul ((x - (n + 1 : ℝ) : ℝ) : ℂ))
  exact hderiv.2.differentiableAt

private lemma differentiableOn_cTermTSum :
    DifferentiableOn ℂ cTermTSum {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  have hδ : 0 < s₀.re / 2 := half_pos hs₀'
  let U : Set ℂ := {s : ℂ | s₀.re / 2 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hdiffU : DifferentiableOn ℂ cTermTSum U :=
    Complex.differentiableOn_tsum_of_summable_norm (hasSum_majTerm hδ).summable
      (fun n ↦ (differentiable_cTerm n).differentiableOn) hU_open
      (fun n w hw ↦ norm_cTerm_le hδ (le_of_lt hw) n)
  have hs₀U : s₀ ∈ U := by
    change s₀.re / 2 < s₀.re
    linarith
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs₀U)).differentiableWithinAt

private lemma isPreconnected_rightHalfPlane_sdiff_one :
    IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  let A1 : Set ℂ := {s : ℂ | 1 < s.re}
  let A2 : Set ℂ := {s : ℂ | 0 < s.re ∧ 0 < s.im}
  let A3 : Set ℂ := {s : ℂ | 0 < s.re ∧ s.im < 0}
  let A4 : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}
  have hA1 : Convex ℝ A1 := by
    intro x hx y hy a b ha hb hab
    simp only [A1, Set.mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha' <;> nlinarith
  have hA2 : Convex ℝ A2 := by
    intro x hx y hy a b ha hb hab
    simp only [A2, Set.mem_setOf_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have hA3 : Convex ℝ A3 := by
    intro x hx y hy a b ha hb hab
    simp only [A3, Set.mem_setOf_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have hA4 : Convex ℝ A4 := by
    intro x hx y hy a b ha hb hab
    simp only [A4, Set.mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have h12 : IsPreconnected (A1 ∪ A2) :=
    hA1.isPreconnected.union (2 + Complex.I)
      (by simp [A1]) (by simp [A2]) hA2.isPreconnected
  have h123 : IsPreconnected ((A1 ∪ A2) ∪ A3) :=
    h12.union (2 - Complex.I)
      (Or.inl (by simp [A1])) (by simp [A3]) hA3.isPreconnected
  have h1234 : IsPreconnected (((A1 ∪ A2) ∪ A3) ∪ A4) :=
    h123.union ((1 / 2 : ℂ) + Complex.I)
      (Or.inl (Or.inr (by norm_num [A2])))
      (by norm_num [A4]) hA4.isPreconnected
  have heq : (((A1 ∪ A2) ∪ A3) ∪ A4) = ({s : ℂ | 0 < s.re} \ {1}) := by
    ext s
    simp only [mem_union, mem_diff, mem_setOf_eq, mem_singleton_iff, A1, A2, A3, A4]
    constructor
    · rintro (((h1 | ⟨h2a, h2b⟩) | ⟨h3a, h3b⟩) | ⟨h4a, h4b⟩)
      · exact ⟨by linarith, fun h ↦ by subst h; norm_num at h1⟩
      · exact ⟨h2a, fun h ↦ by subst h; norm_num at h2b⟩
      · exact ⟨h3a, fun h ↦ by subst h; norm_num at h3b⟩
      · exact ⟨h4a, fun h ↦ by subst h; norm_num at h4b⟩
    · rintro ⟨hpos, hne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq1 | hgt
      · exact Or.inr ⟨hpos, hlt⟩
      · have him : s.im ≠ 0 := by
          intro h0
          apply hne
          exact Complex.ext heq1 (by simpa using h0)
        rcases lt_or_gt_of_ne him with hneg | hposim
        · exact Or.inl (Or.inr ⟨hpos, hneg⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hpos, hposim⟩))
      · exact Or.inl (Or.inl (Or.inl hgt))
  rwa [← heq]

private lemma cTermTSum_ofReal (x : ℝ) :
    cTermTSum (x : ℂ) = ((ZetaAsymptotics.termTSum x : ℝ) : ℂ) := by
  dsimp only [cTermTSum, ZetaAsymptotics.termTSum]
  rw [Complex.ofReal_tsum]
  congr 1
  funext n
  dsimp only [cTerm, ZetaAsymptotics.term]
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hcongr : Set.EqOn
      (fun t : ℝ ↦ ((t - (n + 1 : ℝ) : ℝ) : ℂ) / (t : ℂ) ^ ((x : ℂ) + 1))
      (fun t : ℝ ↦ (((t - (n + 1 : ℝ)) / t ^ (x + 1) : ℝ) : ℂ))
      (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    intro t ht
    dsimp only
    rw [uIcc_of_le hle] at ht
    have htpos : 0 < t := by linarith [ht.1, Nat.cast_nonneg (α := ℝ) n]
    rw [Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.ofReal_cpow htpos.le]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_ofReal]
  congr 1
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]

lemma riemannZeta_eq_eulerMaclaurin {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = s * (1 / (s - 1) - cTermTSum s) := by
  let V : Set ℂ := {z : ℂ | 0 < z.re} \ {1}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hf_an : AnalyticOnNhd ℂ riemannZeta V :=
    analyticOn_riemannZeta.mono fun z hz ↦ hz.2
  have hg_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z * (1 / (z - 1) - cTermTSum z)) V := by
    intro z hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 / (w - 1)) z :=
      (differentiableAt_const _).div ((differentiableAt_id).sub (differentiableAt_const _))
        (sub_ne_zero.mpr hz.2)
    have h2 : DifferentiableAt ℂ cTermTSum z :=
      (differentiableOn_cTermTSum.differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz.1))
    exact ((differentiableAt_id).mul (h1.sub h2)).differentiableWithinAt
  have hg_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ z * (1 / (z - 1) - cTermTSum z)) V :=
    hg_diff.analyticOnNhd hV_open
  have hreal : ∀ x : ℝ, 1 < x →
      riemannZeta (x : ℂ) = (x : ℂ) * (1 / ((x : ℂ) - 1) - cTermTSum (x : ℂ)) := by
    intro x hx
    have haux := ZetaAsymptotics.zeta_limit_aux1 hx
    have hzeta : riemannZeta (x : ℂ) = ((∑' n : ℕ, 1 / (n + 1 : ℝ) ^ x : ℝ) : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hx), Complex.ofReal_tsum]
      congr 1
      funext n
      rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
      norm_cast
    rw [hzeta, cTermTSum_ofReal x]
    have hsub : ((x : ℂ) - 1) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hx.ne'
    have hcast : ((∑' n : ℕ, 1 / (n + 1 : ℝ) ^ x : ℝ) : ℂ) - 1 / ((x : ℂ) - 1) =
        1 - (x : ℂ) * ((ZetaAsymptotics.termTSum x : ℝ) : ℂ) := by
      exact_mod_cast haux
    have halg : (x : ℂ) * (1 / ((x : ℂ) - 1)) = 1 + 1 / ((x : ℂ) - 1) := by
      field_simp [hsub]
      ring
    linear_combination hcast - halg
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ),
      riemannZeta z = z * (1 / (z - 1) - cTermTSum z) := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδpos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨((2 + δ : ℝ) : ℂ), hball ⟨?_, ?_⟩, hreal (2 + δ) (by linarith)⟩
    · rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : ((2 + δ : ℝ) : ℂ) - (2 : ℂ) = (δ : ℂ) := by push_cast; ring
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδpos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · simp only [mem_compl_iff, mem_singleton_iff]
      intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re, Complex.re_ofNat] at hre
      linarith
  have heqOn := hf_an.eqOn_of_preconnected_of_frequently_eq hg_an
    isPreconnected_rightHalfPlane_sdiff_one
    (by norm_num [V] : (2 : ℂ) ∈ V) hfreq
  exact heqOn ⟨hs, hs1⟩

private lemma convex_rpow_le (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
      (x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) / x ^ (σ + 2) ≤ majTerm2 σ n := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  let a : ℝ := (n + 1 : ℝ)
  let p1 : ℝ → ℝ := fun x ↦ -((x - a) * (1 - (x - a)) * (1 - 2 * (x - a)) / 6)
  let p2 : ℝ → ℝ := fun x ↦ -((x - a) ^ 2 * (1 - (x - a)) ^ 2 / 12)
  let G : ℝ → ℝ := fun x ↦ p1 x * x ^ (-(σ + 2)) + p2 x * (σ + 2) * x ^ (-(σ + 3))
  let g1 : ℝ → ℝ := fun x ↦ ((x - a) * (1 - (x - a)) - 1 / 6) * x ^ (-(σ + 2))
  let g2 : ℝ → ℝ := fun x ↦
    ((x - a) ^ 2 * (1 - (x - a)) ^ 2 / 12) * (σ + 2) * (σ + 3) * x ^ (-(σ + 4))
  have hderiv : ∀ x ∈ uIcc (n + 1 : ℝ) (n + 2 : ℝ), HasDerivAt G (g1 x + g2 x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hxne : x ≠ 0 := hxpos.ne'
    have hu : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h1u : HasDerivAt (fun t : ℝ ↦ 1 - (t - a)) (-1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub hu |>.congr_deriv (by ring)
    have h12u : HasDerivAt (fun t : ℝ ↦ 1 - 2 * (t - a)) (-2) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hu.const_mul 2)).congr_deriv (by ring)
    have hp1 : HasDerivAt p1 ((x - a) * (1 - (x - a)) - 1 / 6) x := by
      have hprod := (hu.mul h1u).mul h12u
      have hdiv := (hprod.div_const 6).neg
      exact hdiv.congr_deriv (by simp only [Pi.mul_apply]; ring)
    have hp2 : HasDerivAt p2 (p1 x) x := by
      have hsq1 := hu.pow 2
      have hsq2 := h1u.pow 2
      have hprod := hsq1.mul hsq2
      have hdiv := (hprod.div_const 12).neg
      exact hdiv.congr_deriv (by dsimp only [p1]; simp only [Pi.pow_apply]; ring)
    have hr1 : HasDerivAt (fun t : ℝ ↦ t ^ (-(σ + 2))) (-(σ + 2) * x ^ (-(σ + 3))) x := by
      have h := Real.hasDerivAt_rpow_const (p := -(σ + 2)) (Or.inl hxne)
      exact h.congr_deriv (by rw [show -(σ + 2) - 1 = -(σ + 3) by ring])
    have hr2 : HasDerivAt (fun t : ℝ ↦ t ^ (-(σ + 3))) (-(σ + 3) * x ^ (-(σ + 4))) x := by
      have h := Real.hasDerivAt_rpow_const (p := -(σ + 3)) (Or.inl hxne)
      exact h.congr_deriv (by rw [show -(σ + 3) - 1 = -(σ + 4) by ring])
    have ht1 := hp1.mul hr1
    have ht2 := (hp2.mul_const (σ + 2)).mul hr2
    have hsum := ht1.add ht2
    refine hsum.congr_deriv ?_
    dsimp only [p1, p2, g1, g2]
    ring
  have hcont_g1 : ContinuousOn g1 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.mul (by fun_prop) ?_
    refine continuousOn_of_forall_continuousAt fun x hx ↦
      continuousAt_id.rpow_const (Or.inl ?_)
    change x ≠ 0
    linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
  have hcont_g2 : ContinuousOn g2 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.mul (by fun_prop) ?_
    refine continuousOn_of_forall_continuousAt fun x hx ↦
      continuousAt_id.rpow_const (Or.inl ?_)
    change x ≠ 0
    linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont_g1.add hcont_g2).intervalIntegrable)
  have hGa : G (n + 1 : ℝ) = 0 := by
    dsimp only [G, p1, p2, a]
    ring
  have hGb : G (n + 2 : ℝ) = 0 := by
    dsimp only [G, p1, p2, a]
    have h1 : (n + 2 : ℝ) - (n + 1 : ℝ) = 1 := by ring
    rw [h1]
    ring
  rw [hGa, hGb, sub_zero,
    intervalIntegral.integral_add hcont_g1.intervalIntegrable hcont_g2.intervalIntegrable] at hftc
  have hg2_nonneg : 0 ≤ ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), g2 x := by
    apply intervalIntegral.integral_nonneg hle
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    dsimp only [g2]
    positivity
  have hg1_le : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), g1 x ≤ 0 := by linarith
  have hsplit : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), g1 x =
      (∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        (x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) / x ^ (σ + 2)) -
      (1 / 6) * ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), 1 / x ^ ((σ + 1) + 1) := by
    have hcongr1 : Set.EqOn g1
        (fun x : ℝ ↦ (x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) / x ^ (σ + 2) -
          (1 / 6) * (1 / x ^ ((σ + 1) + 1)))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      intro x hx
      rw [uIcc_of_le hle] at hx
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      dsimp only [g1, a]
      rw [Real.rpow_neg hxpos.le, show (σ + 1) + 1 = σ + 2 by ring]
      have h1sub : 1 - (x - (n + 1 : ℝ)) = (n + 2 : ℝ) - x := by ring
      rw [h1sub]
      ring
    rw [intervalIntegral.integral_congr hcongr1]
    have hcontA : ContinuousOn
        (fun x : ℝ ↦ (x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) / x ^ (σ + 2))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      rw [uIcc_of_le hle]
      refine ContinuousOn.div (by fun_prop) ?_ ?_
      · refine continuousOn_of_forall_continuousAt fun x hx ↦
          continuousAt_id.rpow_const (Or.inl ?_)
        change x ≠ 0
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      · intro x hx
        exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
    have hcontB : ContinuousOn (fun x : ℝ ↦ (1 / 6) * (1 / x ^ ((σ + 1) + 1)))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      rw [uIcc_of_le hle]
      refine continuousOn_const.mul (ContinuousOn.div continuousOn_const ?_ ?_)
      · refine continuousOn_of_forall_continuousAt fun x hx ↦
          continuousAt_id.rpow_const (Or.inl ?_)
        change x ≠ 0
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      · intro x hx
        exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
    rw [intervalIntegral.integral_sub hcontA.intervalIntegrable hcontB.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  rw [hsplit, integral_one_div_rpow_step n (by linarith : 0 < σ + 1)] at hg1_le
  dsimp only [majTerm2]
  have hfac : (1 / 6 : ℝ) * (1 / (σ + 1)) = 1 / (6 * (σ + 1)) := by
    have hne : σ + 1 ≠ 0 := by linarith
    field_simp [hne]
  rw [← mul_assoc, hfac] at hg1_le
  linarith

private lemma hasSum_majTerm2 {σ : ℝ} (hσ : 0 < σ) :
    HasSum (majTerm2 σ) (1 / (6 * (σ + 1))) := by
  have hα : 0 < σ + 1 := by linarith
  have hnonneg : ∀ n : ℕ, 0 ≤ majTerm2 σ n := by
    intro n
    dsimp only [majTerm2]
    apply mul_nonneg (by positivity)
    rw [sub_nonneg]
    have h1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h2 : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
    rw [Real.rpow_neg h1.le, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_le_rpow h1.le h2 hα.le)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, majTerm2 σ n =
      (1 / (6 * (σ + 1))) * (1 - (N + 1 : ℝ) ^ (-(σ + 1))) := by
    intro N
    induction N with
    | zero => simp [majTerm2]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [majTerm2]
      push_cast
      ring
  simp_rw [hsum]
  have htend : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ) ^ (-(σ + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(σ + 1))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hα
    exact h1.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun N : ℕ ↦ (1 / (6 * (σ + 1))) * (1 - (N + 1 : ℝ) ^ (-(σ + 1)))) atTop
      (𝓝 ((1 / (6 * (σ + 1))) * (1 - 0))) :=
    (tendsto_const_nhds.sub htend).const_mul _
  simpa using h2

private lemma norm_cTerm2_le {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖cTerm2 n s‖ ≤ majTerm2 s.re n := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have h1 : ‖cTerm2 n s‖ ≤
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ‖(((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) / (x : ℂ) ^ (s + 2)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hle
  have h2 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ‖(((x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) / (x : ℂ) ^ (s + 2)‖ =
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        (x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) / x ^ (s.re + 2) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hnonneg : 0 ≤ (x - (n + 1 : ℝ)) * ((n + 2 : ℝ) - x) :=
      mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg,
      Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp only [Complex.add_re, Complex.re_ofNat]
  rw [h2] at h1
  exact h1.trans (convex_rpow_le n hs)

private lemma summable_cTerm2 {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ cTerm2 n s) := by
  have hmaj := hasSum_majTerm2 hs
  exact Summable.of_norm <|
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm2_le hs) hmaj.summable

private lemma cTerm_add_cTerm2 (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    cTerm n s + ((s + 1) / 2) * cTerm2 n s =
      (1 / (2 * s)) * (((n + 1 : ℝ) : ℂ) ^ (-s) - ((n + 2 : ℝ) : ℂ) ^ (-s)) := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hs1ne : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  let a : ℝ := (n + 1 : ℝ)
  let F : ℝ → ℂ := fun x ↦
    ((((x - a) ^ 2 - (x - a)) / 2 : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 1)) -
      (1 / (2 * s)) * (x : ℂ) ^ (-s)
  let f1 : ℝ → ℂ := fun x ↦ ((x - a : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)
  let f2 : ℝ → ℂ := fun x ↦
    ((s + 1) / 2) * ((((x - a) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) / (x : ℂ) ^ (s + 2))
  have hderiv : ∀ x ∈ uIcc (n + 1 : ℝ) (n + 2 : ℝ), HasDerivAt F (f1 x + f2 x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hxne : x ≠ 0 := hxpos.ne'
    have hq_real : HasDerivAt (fun t : ℝ ↦ ((t - a) ^ 2 - (t - a)) / 2) (x - a - 1 / 2) x := by
      have hu : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
      exact (((hu.pow 2).sub hu).div_const 2).congr_deriv (by ring)
    have hq : HasDerivAt (fun t : ℝ ↦ ((((t - a) ^ 2 - (t - a)) / 2 : ℝ) : ℂ))
        ((x - a - 1 / 2 : ℝ) : ℂ) x := hq_real.ofReal_comp
    have hp1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 1)))
        (-(s + 1) * (x : ℂ) ^ (-(s + 2))) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := -(s + 1)) (neg_ne_zero.mpr hs1ne)
      convert h using 2
      ring
    have hp2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-s))
        (-s * (x : ℂ) ^ (-(s + 1))) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := -s) (neg_ne_zero.mpr hsne)
      convert h using 2
      ring
    have hF := (hq.mul hp1).sub (hp2.const_mul (1 / (2 * s)))
    refine hF.congr_deriv ?_
    dsimp only [f1, f2]
    have hcast1 : ((x - a - 1 / 2 : ℝ) : ℂ) = ((x - a : ℝ) : ℂ) - 1 / 2 := by
      push_cast
      ring
    have hcast2 : ((((x - a) ^ 2 - (x - a)) / 2 : ℝ) : ℂ) =
        -((((x - a) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) / 2) := by
      have hr : ((x - a) ^ 2 - (x - a)) / 2 = -((x - a) * ((n + 2 : ℝ) - x) / 2) := by
        dsimp only [a]
        ring
      rw [hr]
      push_cast
      ring
    rw [hcast1, hcast2, Complex.cpow_neg, Complex.cpow_neg, div_eq_mul_inv, div_eq_mul_inv]
    field_simp [hsne]
    ring
  have hcont1 : ContinuousOn f1 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (s + 1) (Or.inr ?_)
      exact (show (0 : ℝ) < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]).ne'
    · intro x hx h0
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hn0 : ‖(x : ℂ) ^ (s + 1)‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
  have hcont2 : ContinuousOn f2 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) ?_ ?_)
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (s + 2) (Or.inr ?_)
      exact (show (0 : ℝ) < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]).ne'
    · intro x hx h0
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hn0 : ‖(x : ℂ) ^ (s + 2)‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont1.add hcont2).intervalIntegrable)
  rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
  have hint1 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), f1 x = cTerm n s := rfl
  have hint2 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), f2 x = ((s + 1) / 2) * cTerm2 n s := by
    dsimp only [f2, cTerm2]
    exact intervalIntegral.integral_const_mul _ _
  have hFa : F (n + 1 : ℝ) = -(1 / (2 * s)) * ((n + 1 : ℝ) : ℂ) ^ (-s) := by
    dsimp only [F, a]
    simp
  have hFb : F (n + 2 : ℝ) = -(1 / (2 * s)) * ((n + 2 : ℝ) : ℂ) ^ (-s) := by
    dsimp only [F, a]
    have h1 : (n + 2 : ℝ) - (n + 1 : ℝ) = 1 := by ring
    rw [h1]
    norm_num
  rw [hint1, hint2, hFa, hFb] at hftc
  rw [hftc]
  ring

private lemma hasSum_tele {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n : ℕ ↦ (1 / (2 * s)) * (((n + 1 : ℝ) : ℂ) ^ (-s) - ((n + 2 : ℝ) : ℂ) ^ (-s)))
      (1 / (2 * s)) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N,
        (1 / (2 * s)) * (((n + 1 : ℝ) : ℂ) ^ (-s) - ((n + 2 : ℝ) : ℂ) ^ (-s)) =
        (1 / (2 * s)) * (1 - ((N + 1 : ℝ) : ℂ) ^ (-s)) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have hcast : ((N : ℂ) + 1 + 1 : ℂ) = (N : ℂ) + 2 := by ring
        rw [hcast]
        ring
    simp_rw [hsum]
    have htend : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ N : ℕ, ‖((N + 1 : ℝ) : ℂ) ^ (-s)‖ = (N + 1 : ℝ) ^ (-s.re) := by
        intro N
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < N + 1), Complex.neg_re]
      simp_rw [hnorm]
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-s.re)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs
      exact h1.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun N : ℕ ↦ (1 / (2 * s)) * (1 - ((N + 1 : ℝ) : ℂ) ^ (-s))) atTop
        (𝓝 ((1 / (2 * s)) * (1 - 0))) :=
      (tendsto_const_nhds.sub htend).const_mul _
    simpa using h2
  · have hsum1 : Summable (fun n : ℕ ↦ ‖cTerm n s‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm_le hs le_rfl)
        (hasSum_majTerm hs).summable
    have hsum2 : Summable (fun n : ℕ ↦ ‖((s + 1) / 2) * cTerm2 n s‖) := by
      simp_rw [norm_mul]
      exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm2_le hs)
        (hasSum_majTerm2 hs).summable).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hsum1.add hsum2)
    rw [← cTerm_add_cTerm2 n hs]
    exact norm_add_le _ _

lemma riemannZeta_eq_eulerMaclaurin2 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = ((s + 1) / 2) * (1 / (s - 1) + s * cTerm2TSum s) := by
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hsubne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1 : HasSum (fun n : ℕ ↦ cTerm n s) (cTermTSum s) := (summable_cTerm hs).hasSum
  have h2 : HasSum (fun n : ℕ ↦ ((s + 1) / 2) * cTerm2 n s) (((s + 1) / 2) * cTerm2TSum s) :=
    (summable_cTerm2 hs).hasSum.mul_left _
  have h12 : HasSum (fun n : ℕ ↦ cTerm n s + ((s + 1) / 2) * cTerm2 n s)
      (cTermTSum s + ((s + 1) / 2) * cTerm2TSum s) := h1.add h2
  have htele := hasSum_tele hs
  have hcongr : (fun n : ℕ ↦ cTerm n s + ((s + 1) / 2) * cTerm2 n s) =
      (fun n : ℕ ↦ (1 / (2 * s)) * (((n + 1 : ℝ) : ℂ) ^ (-s) - ((n + 2 : ℝ) : ℂ) ^ (-s))) := by
    funext n
    exact cTerm_add_cTerm2 n hs
  rw [hcongr] at h12
  have hrel : cTermTSum s + ((s + 1) / 2) * cTerm2TSum s = 1 / (2 * s) :=
    h12.unique htele
  have hEM := riemannZeta_eq_eulerMaclaurin hs hs1
  rw [hEM]
  have hcT : cTermTSum s = 1 / (2 * s) - ((s + 1) / 2) * cTerm2TSum s :=
    eq_sub_of_add_eq hrel
  rw [hcT]
  field_simp [hsne, hsubne]
  ring

private lemma convex_rpow4_le (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
      (x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 / x ^ (σ + 4) ≤ majTerm4 σ n := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  let a : ℝ := (n + 1 : ℝ)
  let p1 : ℝ → ℝ := fun x ↦
    (1 / 5 : ℝ) * (x - a) ^ 5 - (1 / 2 : ℝ) * (x - a) ^ 4 +
      (1 / 3 : ℝ) * (x - a) ^ 3 - (1 / 30 : ℝ) * (x - a)
  let p2 : ℝ → ℝ := fun x ↦
    -((x - a) ^ 2 * (1 - (x - a)) ^ 2 * (1 + 2 * (x - a) - 2 * (x - a) ^ 2) / 60)
  let G : ℝ → ℝ := fun x ↦ p1 x * x ^ (-(σ + 4)) + p2 x * (σ + 4) * x ^ (-(σ + 5))
  let g1 : ℝ → ℝ := fun x ↦ ((x - a) ^ 2 * (1 - (x - a)) ^ 2 - 1 / 30) * x ^ (-(σ + 4))
  let g2 : ℝ → ℝ := fun x ↦
    ((x - a) ^ 2 * (1 - (x - a)) ^ 2 * (1 + 2 * (x - a) * (1 - (x - a))) / 60) *
      (σ + 4) * (σ + 5) * x ^ (-(σ + 6))
  have hderiv : ∀ x ∈ uIcc (n + 1 : ℝ) (n + 2 : ℝ), HasDerivAt G (g1 x + g2 x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hxne : x ≠ 0 := hxpos.ne'
    have hu : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h1u : HasDerivAt (fun t : ℝ ↦ 1 - (t - a)) (-1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub hu |>.congr_deriv (by ring)
    have hq3 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * (t - a) - 2 * (t - a) ^ 2)
        (2 - 4 * (x - a)) x := by
      have h1 := ((hasDerivAt_const x (1 : ℝ)).add (hu.const_mul 2)).sub ((hu.pow 2).const_mul 2)
      exact h1.congr_deriv (by ring)
    have hp1 : HasDerivAt p1 ((x - a) ^ 2 * (1 - (x - a)) ^ 2 - 1 / 30) x := by
      have h5 := (hu.pow 5).const_mul (1 / 5 : ℝ)
      have h4 := (hu.pow 4).const_mul (1 / 2 : ℝ)
      have h3 := (hu.pow 3).const_mul (1 / 3 : ℝ)
      have h1 := hu.const_mul (1 / 30 : ℝ)
      exact (((h5.sub h4).add h3).sub h1).congr_deriv (by ring)
    have hp2 : HasDerivAt p2 (p1 x) x := by
      have hprod := ((hu.pow 2).mul (h1u.pow 2)).mul hq3
      have hdiv := (hprod.div_const 60).neg
      exact hdiv.congr_deriv (by dsimp only [p1]; simp only [Pi.mul_apply, Pi.pow_apply]; ring)
    have hr1 : HasDerivAt (fun t : ℝ ↦ t ^ (-(σ + 4))) (-(σ + 4) * x ^ (-(σ + 5))) x := by
      have h := Real.hasDerivAt_rpow_const (p := -(σ + 4)) (Or.inl hxne)
      exact h.congr_deriv (by rw [show -(σ + 4) - 1 = -(σ + 5) by ring])
    have hr2 : HasDerivAt (fun t : ℝ ↦ t ^ (-(σ + 5))) (-(σ + 5) * x ^ (-(σ + 6))) x := by
      have h := Real.hasDerivAt_rpow_const (p := -(σ + 5)) (Or.inl hxne)
      exact h.congr_deriv (by rw [show -(σ + 5) - 1 = -(σ + 6) by ring])
    have ht1 := hp1.mul hr1
    have ht2 := (hp2.mul_const (σ + 4)).mul hr2
    have hsum := ht1.add ht2
    refine hsum.congr_deriv ?_
    dsimp only [p1, p2, g1, g2]
    ring
  have hcont_g1 : ContinuousOn g1 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.mul (by fun_prop) ?_
    refine continuousOn_of_forall_continuousAt fun x hx ↦
      continuousAt_id.rpow_const (Or.inl ?_)
    change x ≠ 0
    linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
  have hcont_g2 : ContinuousOn g2 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.mul (by fun_prop) ?_
    refine continuousOn_of_forall_continuousAt fun x hx ↦
      continuousAt_id.rpow_const (Or.inl ?_)
    change x ≠ 0
    linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont_g1.add hcont_g2).intervalIntegrable)
  have hGa : G (n + 1 : ℝ) = 0 := by
    dsimp only [G, p1, p2, a]
    ring
  have hGb : G (n + 2 : ℝ) = 0 := by
    dsimp only [G, p1, p2, a]
    have h1 : (n + 2 : ℝ) - (n + 1 : ℝ) = 1 := by ring
    rw [h1]
    ring
  rw [hGa, hGb, sub_zero,
    intervalIntegral.integral_add hcont_g1.intervalIntegrable hcont_g2.intervalIntegrable] at hftc
  have hg2_nonneg : 0 ≤ ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), g2 x := by
    apply intervalIntegral.integral_nonneg hle
    intro x hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hu0 : 0 ≤ x - a := by dsimp only [a]; linarith [hx.1]
    have hu1 : 0 ≤ 1 - (x - a) := by dsimp only [a]; linarith [hx.2]
    dsimp only [g2]
    positivity
  have hg1_le : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), g1 x ≤ 0 := by linarith
  have hsplit : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), g1 x =
      (∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        (x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 / x ^ (σ + 4)) -
      (1 / 30) * ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), 1 / x ^ ((σ + 3) + 1) := by
    have hcongr1 : Set.EqOn g1
        (fun x : ℝ ↦ (x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 / x ^ (σ + 4) -
          (1 / 30) * (1 / x ^ ((σ + 3) + 1)))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      intro x hx
      rw [uIcc_of_le hle] at hx
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      dsimp only [g1, a]
      rw [Real.rpow_neg hxpos.le, show (σ + 3) + 1 = σ + 4 by ring]
      have h1sub : 1 - (x - (n + 1 : ℝ)) = (n + 2 : ℝ) - x := by ring
      rw [h1sub]
      ring
    rw [intervalIntegral.integral_congr hcongr1]
    have hcontA : ContinuousOn
        (fun x : ℝ ↦ (x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 / x ^ (σ + 4))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      rw [uIcc_of_le hle]
      refine ContinuousOn.div (by fun_prop) ?_ ?_
      · refine continuousOn_of_forall_continuousAt fun x hx ↦
          continuousAt_id.rpow_const (Or.inl ?_)
        change x ≠ 0
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      · intro x hx
        exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
    have hcontB : ContinuousOn (fun x : ℝ ↦ (1 / 30) * (1 / x ^ ((σ + 3) + 1)))
        (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
      rw [uIcc_of_le hle]
      refine continuousOn_const.mul (ContinuousOn.div continuousOn_const ?_ ?_)
      · refine continuousOn_of_forall_continuousAt fun x hx ↦
          continuousAt_id.rpow_const (Or.inl ?_)
        change x ≠ 0
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      · intro x hx
        exact (Real.rpow_pos_of_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]) _).ne'
    rw [intervalIntegral.integral_sub hcontA.intervalIntegrable hcontB.intervalIntegrable,
      intervalIntegral.integral_const_mul]
  rw [hsplit, integral_one_div_rpow_step n (by linarith : 0 < σ + 3)] at hg1_le
  dsimp only [majTerm4]
  have hfac : (1 / 30 : ℝ) * (1 / (σ + 3)) = 1 / (30 * (σ + 3)) := by
    have hne : σ + 3 ≠ 0 := by linarith
    field_simp [hne]
  rw [← mul_assoc, hfac] at hg1_le
  linarith

private lemma hasSum_majTerm4 {σ : ℝ} (hσ : 0 < σ) :
    HasSum (majTerm4 σ) (1 / (30 * (σ + 3))) := by
  have hα : 0 < σ + 3 := by linarith
  have hnonneg : ∀ n : ℕ, 0 ≤ majTerm4 σ n := by
    intro n
    dsimp only [majTerm4]
    apply mul_nonneg (by positivity)
    rw [sub_nonneg]
    have h1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h2 : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
    rw [Real.rpow_neg h1.le, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_le_rpow h1.le h2 hα.le)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, majTerm4 σ n =
      (1 / (30 * (σ + 3))) * (1 - (N + 1 : ℝ) ^ (-(σ + 3))) := by
    intro N
    induction N with
    | zero => simp [majTerm4]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [majTerm4]
      push_cast
      ring
  simp_rw [hsum]
  have htend : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ) ^ (-(σ + 3))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(σ + 3))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hα
    exact h1.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have h2 : Tendsto (fun N : ℕ ↦ (1 / (30 * (σ + 3))) * (1 - (N + 1 : ℝ) ^ (-(σ + 3)))) atTop
      (𝓝 ((1 / (30 * (σ + 3))) * (1 - 0))) :=
    (tendsto_const_nhds.sub htend).const_mul _
  simpa using h2

private lemma norm_cTerm4_le {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖cTerm4 n s‖ ≤ majTerm4 s.re n := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have h1 : ‖cTerm4 n s‖ ≤
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ‖(((x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 : ℝ) : ℂ) / (x : ℂ) ^ (s + 4)‖ :=
    intervalIntegral.norm_integral_le_integral_norm hle
  have h2 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        ‖(((x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 : ℝ) : ℂ) / (x : ℂ) ^ (s + 4)‖ =
      ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ),
        (x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 / x ^ (s.re + 4) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hnonneg : 0 ≤ (x - (n + 1 : ℝ)) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 := by positivity
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg,
      Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
    simp only [Complex.add_re, Complex.re_ofNat]
  rw [h2] at h1
  exact h1.trans (convex_rpow4_le n hs)

private lemma summable_cTerm4 {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ cTerm4 n s) := by
  have hmaj := hasSum_majTerm4 hs
  exact Summable.of_norm <|
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm4_le hs) hmaj.summable

lemma norm_cTerm4TSum_le {s : ℂ} (hs : 0 < s.re) :
    ‖cTerm4TSum s‖ ≤ 1 / (30 * (s.re + 3)) := by
  have hmaj := hasSum_majTerm4 hs
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖cTerm4 n s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm4_le hs) hmaj.summable
  calc ‖cTerm4TSum s‖
      ≤ ∑' n : ℕ, ‖cTerm4 n s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, majTerm4 s.re n :=
        hnorm_sum.tsum_le_tsum (norm_cTerm4_le hs) hmaj.summable
    _ = 1 / (30 * (s.re + 3)) := hmaj.tsum_eq

private lemma cTerm2_add_cTerm4 (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    cTerm2 n s + ((s + 2) * (s + 3) / 12) * cTerm4 n s =
      (1 / (6 * (s + 1))) * (((n + 1 : ℝ) : ℂ) ^ (-(s + 1)) - ((n + 2 : ℝ) : ℂ) ^ (-(s + 1))) := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hs1ne : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hs2ne : s + 2 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
    linarith
  have hs3ne : s + 3 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.re_ofNat, Complex.zero_re] at hre
    linarith
  let a : ℝ := (n + 1 : ℝ)
  let p1 : ℝ → ℝ := fun x ↦ -((x - a) * (1 - (x - a)) * (1 - 2 * (x - a)) / 6)
  let p2 : ℝ → ℝ := fun x ↦ -((x - a) ^ 2 * (1 - (x - a)) ^ 2 / 12)
  let F : ℝ → ℂ := fun x ↦
    ((p1 x : ℝ) : ℂ) * (x : ℂ) ^ (-(s + 2)) +
      ((p2 x : ℝ) : ℂ) * (s + 2) * (x : ℂ) ^ (-(s + 3)) -
      (1 / (6 * (s + 1))) * (x : ℂ) ^ (-(s + 1))
  let f1 : ℝ → ℂ := fun x ↦
    (((x - a) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) / (x : ℂ) ^ (s + 2)
  let f2 : ℝ → ℂ := fun x ↦
    ((s + 2) * (s + 3) / 12) *
      ((((x - a) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 : ℝ) : ℂ) / (x : ℂ) ^ (s + 4))
  have hderiv : ∀ x ∈ uIcc (n + 1 : ℝ) (n + 2 : ℝ), HasDerivAt F (f1 x + f2 x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
    have hxne : x ≠ 0 := hxpos.ne'
    have hu : HasDerivAt (fun t : ℝ ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h1u : HasDerivAt (fun t : ℝ ↦ 1 - (t - a)) (-1) x :=
      (hasDerivAt_const x (1 : ℝ)).sub hu |>.congr_deriv (by ring)
    have h12u : HasDerivAt (fun t : ℝ ↦ 1 - 2 * (t - a)) (-2) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hu.const_mul 2)).congr_deriv (by ring)
    have hp1_r : HasDerivAt p1 ((x - a) * (1 - (x - a)) - 1 / 6) x := by
      have hprod := (hu.mul h1u).mul h12u
      have hdiv := (hprod.div_const 6).neg
      exact hdiv.congr_deriv (by simp only [Pi.mul_apply]; ring)
    have hp2_r : HasDerivAt p2 (p1 x) x := by
      have hprod := (hu.pow 2).mul (h1u.pow 2)
      have hdiv := (hprod.div_const 12).neg
      exact hdiv.congr_deriv (by dsimp only [p1]; simp only [Pi.pow_apply]; ring)
    have hp1 : HasDerivAt (fun t : ℝ ↦ ((p1 t : ℝ) : ℂ))
        (((x - a) * (1 - (x - a)) - 1 / 6 : ℝ) : ℂ) x := hp1_r.ofReal_comp
    have hp2 : HasDerivAt (fun t : ℝ ↦ ((p2 t : ℝ) : ℂ)) ((p1 x : ℝ) : ℂ) x :=
      hp2_r.ofReal_comp
    have hpow1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 1)))
        (-(s + 1) * (x : ℂ) ^ (-(s + 2))) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := -(s + 1)) (neg_ne_zero.mpr hs1ne)
      convert h using 2
      ring
    have hpow2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 2)))
        (-(s + 2) * (x : ℂ) ^ (-(s + 3))) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := -(s + 2)) (neg_ne_zero.mpr hs2ne)
      convert h using 2
      ring
    have hpow3 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 3)))
        (-(s + 3) * (x : ℂ) ^ (-(s + 4))) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := -(s + 3)) (neg_ne_zero.mpr hs3ne)
      convert h using 2
      ring
    have hF := ((hp1.mul hpow2).add ((hp2.mul_const (s + 2)).mul hpow3)).sub
      (hpow1.const_mul (1 / (6 * (s + 1))))
    refine hF.congr_deriv ?_
    dsimp only [f1, f2, p2]
    have h1sub : 1 - (x - a) = (n + 2 : ℝ) - x := by dsimp only [a]; ring
    have hcast1 : (((x - a) * (1 - (x - a)) - 1 / 6 : ℝ) : ℂ) =
        (((x - a) * ((n + 2 : ℝ) - x) : ℝ) : ℂ) - 1 / 6 := by
      rw [h1sub]
      push_cast
      ring
    have hcast2 : ((-((x - a) ^ 2 * (1 - (x - a)) ^ 2 / 12) : ℝ) : ℂ) =
        -((((x - a) ^ 2 * ((n + 2 : ℝ) - x) ^ 2 : ℝ) : ℂ) / 12) := by
      rw [h1sub]
      push_cast
      ring
    rw [hcast1, hcast2, Complex.cpow_neg, Complex.cpow_neg, Complex.cpow_neg,
      div_eq_mul_inv, div_eq_mul_inv]
    field_simp [hs1ne]
    ring
  have hcont1 : ContinuousOn f1 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (s + 2) (Or.inr ?_)
      exact (show (0 : ℝ) < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]).ne'
    · intro x hx h0
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hn0 : ‖(x : ℂ) ^ (s + 2)‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
  have hcont2 : ContinuousOn f2 (uIcc (n + 1 : ℝ) (n + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) ?_ ?_)
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (s + 4) (Or.inr ?_)
      exact (show (0 : ℝ) < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]).ne'
    · intro x hx h0
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
      have hn0 : ‖(x : ℂ) ^ (s + 4)‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont1.add hcont2).intervalIntegrable)
  rw [intervalIntegral.integral_add hcont1.intervalIntegrable hcont2.intervalIntegrable] at hftc
  have hint1 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), f1 x = cTerm2 n s := rfl
  have hint2 : ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), f2 x =
      ((s + 2) * (s + 3) / 12) * cTerm4 n s := by
    dsimp only [f2, cTerm4]
    exact intervalIntegral.integral_const_mul _ _
  have hFa : F (n + 1 : ℝ) = -(1 / (6 * (s + 1))) * ((n + 1 : ℝ) : ℂ) ^ (-(s + 1)) := by
    dsimp only [F, p1, p2, a]
    simp
  have hFb : F (n + 2 : ℝ) = -(1 / (6 * (s + 1))) * ((n + 2 : ℝ) : ℂ) ^ (-(s + 1)) := by
    dsimp only [F, p1, p2, a]
    have h1 : (n + 2 : ℝ) - (n + 1 : ℝ) = 1 := by ring
    rw [h1]
    norm_num
  rw [hint1, hint2, hFa, hFb] at hftc
  rw [hftc]
  ring

private lemma hasSum_tele4 {s : ℂ} (hs : 0 < s.re) :
    HasSum (fun n : ℕ ↦ (1 / (6 * (s + 1))) *
      (((n + 1 : ℝ) : ℂ) ^ (-(s + 1)) - ((n + 2 : ℝ) : ℂ) ^ (-(s + 1))))
      (1 / (6 * (s + 1))) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N,
        (1 / (6 * (s + 1))) *
          (((n + 1 : ℝ) : ℂ) ^ (-(s + 1)) - ((n + 2 : ℝ) : ℂ) ^ (-(s + 1))) =
        (1 / (6 * (s + 1))) * (1 - ((N + 1 : ℝ) : ℂ) ^ (-(s + 1))) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        have hcast : ((N : ℂ) + 1 + 1 : ℂ) = (N : ℂ) + 2 := by ring
        rw [hcast]
        ring
    simp_rw [hsum]
    have htend : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ) : ℂ) ^ (-(s + 1))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hnorm : ∀ N : ℕ, ‖((N + 1 : ℝ) : ℂ) ^ (-(s + 1))‖ = (N + 1 : ℝ) ^ (-(s.re + 1)) := by
        intro N
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0 : ℝ) < N + 1)]
        simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      simp_rw [hnorm]
      have h1 : Tendsto (fun x : ℝ ↦ x ^ (-(s.re + 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      exact h1.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 : Tendsto (fun N : ℕ ↦ (1 / (6 * (s + 1))) * (1 - ((N + 1 : ℝ) : ℂ) ^ (-(s + 1))))
        atTop (𝓝 ((1 / (6 * (s + 1))) * (1 - 0))) :=
      (tendsto_const_nhds.sub htend).const_mul _
    simpa using h2
  · have hsum1 : Summable (fun n : ℕ ↦ ‖cTerm2 n s‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm2_le hs)
        (hasSum_majTerm2 hs).summable
    have hsum2 : Summable (fun n : ℕ ↦ ‖((s + 2) * (s + 3) / 12) * cTerm4 n s‖) := by
      simp_rw [norm_mul]
      exact (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm4_le hs)
        (hasSum_majTerm4 hs).summable).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hsum1.add hsum2)
    rw [← cTerm2_add_cTerm4 n hs]
    exact norm_add_le _ _

lemma riemannZeta_eq_eulerMaclaurin4 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 / (s - 1) + 1 / 2 + s / 12 -
        (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4TSum s := by
  have hs1ne : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hsubne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1 : HasSum (fun n : ℕ ↦ cTerm2 n s) (cTerm2TSum s) := (summable_cTerm2 hs).hasSum
  have h2 : HasSum (fun n : ℕ ↦ ((s + 2) * (s + 3) / 12) * cTerm4 n s)
      (((s + 2) * (s + 3) / 12) * cTerm4TSum s) :=
    (summable_cTerm4 hs).hasSum.mul_left _
  have h12 : HasSum (fun n : ℕ ↦ cTerm2 n s + ((s + 2) * (s + 3) / 12) * cTerm4 n s)
      (cTerm2TSum s + ((s + 2) * (s + 3) / 12) * cTerm4TSum s) := h1.add h2
  have htele := hasSum_tele4 hs
  have hcongr : (fun n : ℕ ↦ cTerm2 n s + ((s + 2) * (s + 3) / 12) * cTerm4 n s) =
      (fun n : ℕ ↦ (1 / (6 * (s + 1))) *
        (((n + 1 : ℝ) : ℂ) ^ (-(s + 1)) - ((n + 2 : ℝ) : ℂ) ^ (-(s + 1)))) := by
    funext n
    exact cTerm2_add_cTerm4 n hs
  rw [hcongr] at h12
  have hrel : cTerm2TSum s + ((s + 2) * (s + 3) / 12) * cTerm4TSum s = 1 / (6 * (s + 1)) :=
    h12.unique htele
  have hEM2 := riemannZeta_eq_eulerMaclaurin2 hs hs1
  rw [hEM2]
  have hcT2 : cTerm2TSum s = 1 / (6 * (s + 1)) - ((s + 2) * (s + 3) / 12) * cTerm4TSum s :=
    eq_sub_of_add_eq hrel
  rw [hcT2]
  field_simp [hs1ne, hsubne]
  ring


noncomputable def cTerm4Tail4 (s : ℂ) : ℂ :=
  ∑' n : ℕ, cTerm4 (n + 3) s

private lemma cTerm_eval (k : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    cTerm k s =
      ((((k + 1 : ℝ) : ℂ) ^ (1 - s) - ((k + 2 : ℝ) : ℂ) ^ (1 - s)) / (s - 1)) -
        ((k + 1 : ℝ) : ℂ) * ((((k + 1 : ℝ) : ℂ) ^ (-s) - ((k + 2 : ℝ) : ℂ) ^ (-s)) / s) := by
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hsubne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1sne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let a : ℝ := (k + 1 : ℝ)
  let b : ℝ := (k + 2 : ℝ)
  let F : ℝ → ℂ := fun x ↦ -((x : ℂ) ^ (1 - s)) / (s - 1) + (a : ℂ) * ((x : ℂ) ^ (-s) / s)
  let f : ℝ → ℂ := fun x ↦ ((x - a : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)
  have hle : a ≤ b := by dsimp only [a, b]; linarith
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt F (f x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by
      have ha : (0 : ℝ) < a := by dsimp only [a]; positivity
      linarith [hx.1]
    have hxne : x ≠ 0 := hxpos.ne'
    have hxcne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxne
    have hp1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (-s)) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := 1 - s) h1sne
      convert h using 2
      ring
    have hp2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (-s * (x : ℂ) ^ (-(s + 1))) x := by
      have h := hasDerivAt_ofReal_cpow_const hxne (r := -s) (neg_ne_zero.mpr hsne)
      convert h using 2
      ring
    have hF := ((hp1.neg).div_const (s - 1)).add ((hp2.div_const s).const_mul (a : ℂ))
    refine hF.congr_deriv ?_
    dsimp only [f]
    have hcp : (x : ℂ) ^ (s + 1) = (x : ℂ) ^ s * (x : ℂ) := by
      rw [Complex.cpow_add _ _ hxcne, Complex.cpow_one]
    have hpow_ne : (x : ℂ) ^ s ≠ 0 := by
      intro h0
      have hn0 : ‖(x : ℂ) ^ s‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
    rw [Complex.cpow_neg, Complex.cpow_neg, hcp]
    push_cast
    field_simp [hsne, hsubne, hxcne, hpow_ne]
    ring
  have hcont : ContinuousOn f (uIcc a b) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (s + 1) (Or.inr ?_)
      have ha : (0 : ℝ) < a := by dsimp only [a]; positivity
      exact (show (0 : ℝ) < x by linarith [hx.1]).ne'
    · intro x hx h0
      have ha : (0 : ℝ) < a := by dsimp only [a]; positivity
      have hxpos : 0 < x := by linarith [hx.1]
      have hn0 : ‖(x : ℂ) ^ (s + 1)‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hc : cTerm k s = ∫ x : ℝ in a..b, f x := rfl
  rw [hc, hftc]
  dsimp only [F, a, b]
  ring

private lemma eulerMaclaurin4_step (k : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    -(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4 k s =
      ((k + 1 : ℝ) : ℂ) ^ (-s) +
        ((k + 2 : ℝ) : ℂ) ^ (-s) *
          (((k + 2 : ℝ) : ℂ) / (s - 1) + 1 / 2 + s / (12 * ((k + 2 : ℝ) : ℂ))) -
        ((k + 1 : ℝ) : ℂ) ^ (-s) *
          (((k + 1 : ℝ) : ℂ) / (s - 1) + 1 / 2 + s / (12 * ((k + 1 : ℝ) : ℂ))) := by
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hsubne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hs1ne : s + 1 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  let a : ℂ := ((k + 1 : ℝ) : ℂ)
  let b : ℂ := ((k + 2 : ℝ) : ℂ)
  have ha_ne : a ≠ 0 := by
    dsimp only [a]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hb_ne : b ≠ 0 := by
    dsimp only [b]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hba : b = a + 1 := by dsimp only [a, b]; push_cast; ring
  have hapow1 : a ^ (1 - s) = a * a ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ ha_ne, Complex.cpow_one]
  have hbpow1 : b ^ (1 - s) = b * b ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ hb_ne, Complex.cpow_one]
  have hapow2 : a ^ (-(s + 1)) = a ^ (-s) / a := by
    rw [show -(s + 1 : ℂ) = -s + (-1) by ring, Complex.cpow_add _ _ ha_ne,
      Complex.cpow_neg_one, div_eq_mul_inv]
  have hbpow2 : b ^ (-(s + 1)) = b ^ (-s) / b := by
    rw [show -(s + 1 : ℂ) = -s + (-1) by ring, Complex.cpow_add _ _ hb_ne,
      Complex.cpow_neg_one, div_eq_mul_inv]
  have h0 := cTerm_eval k hs hs1
  have h12 := cTerm_add_cTerm2 k hs
  have h24 := cTerm2_add_cTerm4 k hs
  change cTerm k s = ((a ^ (1 - s) - b ^ (1 - s)) / (s - 1)) - a * ((a ^ (-s) - b ^ (-s)) / s) at h0
  change cTerm k s + ((s + 1) / 2) * cTerm2 k s = (1 / (2 * s)) * (a ^ (-s) - b ^ (-s)) at h12
  change cTerm2 k s + ((s + 2) * (s + 3) / 12) * cTerm4 k s =
      (1 / (6 * (s + 1))) * (a ^ (-(s + 1)) - b ^ (-(s + 1))) at h24
  rw [hapow1, hbpow1] at h0
  rw [hapow2, hbpow2] at h24
  have hrel1 : ((s + 1) / 2) * cTerm2 k s = (1 / (2 * s)) * (a ^ (-s) - b ^ (-s)) - cTerm k s :=
    eq_sub_of_add_eq' h12
  have hrel2 : ((s + 2) * (s + 3) / 12) * cTerm4 k s =
      (1 / (6 * (s + 1))) * (a ^ (-s) / a - b ^ (-s) / b) - cTerm2 k s :=
    eq_sub_of_add_eq' h24
  have hc4 : -(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4 k s =
      -(s * (s + 1) / 2) * (((s + 2) * (s + 3) / 12) * cTerm4 k s) := by ring
  have hc2 : (s * (s + 1) / 2) * cTerm2 k s = s * (((s + 1) / 2) * cTerm2 k s) := by ring
  change -(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4 k s =
      a ^ (-s) + b ^ (-s) * (b / (s - 1) + 1 / 2 + s / (12 * b)) -
        a ^ (-s) * (a / (s - 1) + 1 / 2 + s / (12 * a))
  rw [hc4, hrel2, mul_sub, neg_mul, neg_mul, sub_neg_eq_add, hc2, hrel1, h0]
  have hsub_ba : b - a = 1 := by rw [hba]; ring
  field_simp [hsne, hsubne, hs1ne, ha_ne, hb_ne]
  rw [hba]
  ring

lemma riemannZeta_eq_eulerMaclaurin4_from4 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) +
        (4 : ℂ) ^ (-s) * (4 / (s - 1) + 1 / 2 + s / 48) -
        (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail4 s := by
  have hsum := summable_cTerm4 hs
  have hsplit : cTerm4TSum s = cTerm4 0 s + cTerm4 1 s + cTerm4 2 s + cTerm4Tail4 s := by
    have h := (hsum.sum_add_tsum_nat_add 3).symm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    exact h
  have hEM4 := riemannZeta_eq_eulerMaclaurin4 hs hs1
  have hst0 := eulerMaclaurin4_step 0 hs hs1
  have hst1 := eulerMaclaurin4_step 1 hs hs1
  have hst2 := eulerMaclaurin4_step 2 hs hs1
  have hc01 : ((0 + 1 : ℝ) : ℂ) = 1 := by norm_num
  have hc02 : ((0 + 2 : ℝ) : ℂ) = 2 := by norm_num
  have hc11 : ((1 + 1 : ℝ) : ℂ) = 2 := by norm_num
  have hc12 : ((1 + 2 : ℝ) : ℂ) = 3 := by norm_num
  have hc21 : ((2 + 1 : ℝ) : ℂ) = 3 := by norm_num
  have hc22 : ((2 + 2 : ℝ) : ℂ) = 4 := by norm_num
  have hm1 : (12 : ℂ) * 1 = 12 := by norm_num
  have hm2 : (12 : ℂ) * 2 = 24 := by norm_num
  have hm3 : (12 : ℂ) * 3 = 36 := by norm_num
  have hm4 : (12 : ℂ) * 4 = 48 := by norm_num
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, hc01, hc02, hc11, hc12, hc21, hc22,
    Complex.one_cpow, hm1, hm2, hm3, hm4, one_mul] at hst0 hst1 hst2
  rw [hEM4, hsplit]
  generalize cTerm4 0 s = x0 at hst0 ⊢
  generalize cTerm4 1 s = x1 at hst1 ⊢
  generalize cTerm4 2 s = x2 at hst2 ⊢
  generalize cTerm4Tail4 s = xt
  linear_combination hst0 + hst1 + hst2

lemma norm_cTerm4Tail4_le {s : ℂ} (hs : 0 < s.re) :
    ‖cTerm4Tail4 s‖ ≤ (1 / (30 * (s.re + 3))) * (4 : ℝ) ^ (-(s.re + 3)) := by
  have hmaj := hasSum_majTerm4 hs
  have hmaj_shift : Summable (fun n : ℕ ↦ majTerm4 s.re (n + 3)) :=
    (summable_nat_add_iff 3).mpr hmaj.summable
  have hnorm_le : ∀ n : ℕ, ‖cTerm4 (n + 3) s‖ ≤ majTerm4 s.re (n + 3) :=
    fun n ↦ norm_cTerm4_le hs (n + 3)
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖cTerm4 (n + 3) s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hmaj_shift
  have hmaj_tsum : ∑' n : ℕ, majTerm4 s.re (n + 3) =
      (1 / (30 * (s.re + 3))) * (4 : ℝ) ^ (-(s.re + 3)) := by
    have h := hmaj.summable.sum_add_tsum_nat_add 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
    rw [hmaj.tsum_eq] at h
    have h0 : majTerm4 s.re 0 = (1 / (30 * (s.re + 3))) * (1 - (2 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h1 : majTerm4 s.re 1 =
        (1 / (30 * (s.re + 3))) * ((2 : ℝ) ^ (-(s.re + 3)) - (3 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    have h2 : majTerm4 s.re 2 =
        (1 / (30 * (s.re + 3))) * ((3 : ℝ) ^ (-(s.re + 3)) - (4 : ℝ) ^ (-(s.re + 3))) := by
      dsimp only [majTerm4]; norm_num
    linarith
  calc ‖cTerm4Tail4 s‖
      ≤ ∑' n : ℕ, ‖cTerm4 (n + 3) s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, majTerm4 s.re (n + 3) :=
        hnorm_sum.tsum_le_tsum hnorm_le hmaj_shift
    _ = (1 / (30 * (s.re + 3))) * (4 : ℝ) ^ (-(s.re + 3)) := hmaj_tsum

private lemma cpow_neg_re_eq {a : ℝ} (ha : 0 < a) (s : ℂ) :
    ((a : ℂ) ^ (-s)).re = a ^ (-s.re) * Real.cos (s.im * Real.log a) := by
  have hane : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero hane, ← Complex.ofReal_log ha.le, Complex.exp_re]
  have hre : ((Real.log a : ℂ) * (-s)).re = -s.re * Real.log a := by
    simp [Complex.mul_re]; ring
  have him : ((Real.log a : ℂ) * (-s)).im = -(s.im * Real.log a) := by
    simp [Complex.mul_im]; ring
  rw [hre, him, Real.cos_neg, Real.rpow_def_of_pos ha, mul_comm (-s.re) (Real.log a)]

private lemma cpow_neg_im_eq {a : ℝ} (ha : 0 < a) (s : ℂ) :
    ((a : ℂ) ^ (-s)).im = -(a ^ (-s.re) * Real.sin (s.im * Real.log a)) := by
  have hane : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero hane, ← Complex.ofReal_log ha.le, Complex.exp_im]
  have hre : ((Real.log a : ℂ) * (-s)).re = -s.re * Real.log a := by
    simp [Complex.mul_re]; ring
  have him : ((Real.log a : ℂ) * (-s)).im = -(s.im * Real.log a) := by
    simp [Complex.mul_im]; ring
  rw [hre, him, Real.sin_neg, Real.rpow_def_of_pos ha, mul_comm (-s.re) (Real.log a)]
  ring

private lemma log_three_bounds : (1098 / 1000 : ℝ) < Real.log 3 ∧ Real.log 3 < 1099 / 1000 := by
  constructor
  · rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 3)]
    have hhalf : Real.exp (549 / 1000 : ℝ) < 1732 / 1000 := by
      have hb := Real.exp_bound (x := (549 / 1000 : ℝ))
        (by rw [abs_of_nonneg (by norm_num)]; norm_num) (n := 6) (by norm_num)
      have habs := (abs_sub_le_iff.mp hb).1
      norm_num [Finset.sum_range_succ, Nat.factorial] at habs
      linarith
    have hsq : Real.exp (1098 / 1000 : ℝ) = (Real.exp (549 / 1000 : ℝ)) ^ 2 := by
      rw [sq, ← Real.exp_add]; norm_num
    rw [hsq]
    have hpos : 0 < Real.exp (549 / 1000 : ℝ) := Real.exp_pos _
    nlinarith
  · rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 3)]
    have hser := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1099 / 1000) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at hser
    linarith

private lemma err4_bound {s : ℂ} (hs_gt : 1 / 2 < s.re) (hs_lt : s.re < 1)
    (him_gt : 10 < s.im) (him_le : s.im ≤ 13) :
    ‖(4 : ℂ) ^ (-s) * (4 / (s - 1) + 1 / 2 + s / 48) -
      (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail4 s‖ <
      (4 : ℝ) ^ (-s.re) * (82 / 100) := by
  have hs_pos : 0 < s.re := by linarith
  have h4norm : ‖(4 : ℂ) ^ (-s)‖ = (4 : ℝ) ^ (-s.re) := by
    have h := Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 4) (-s)
    simpa [Complex.neg_re] using h
  have h4pos : 0 < (4 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
  let w : ℂ := 4 / (s - 1) + 1 / 2 + s / 48
  have hden_pos : 0 < (s.re - 1) ^ 2 + s.im ^ 2 := by nlinarith
  have hden_gt : (100 : ℝ) < (s.re - 1) ^ 2 + s.im ^ 2 := by nlinarith
  have hden_lt : (s.re - 1) ^ 2 + s.im ^ 2 < 170 := by nlinarith
  have hre_div : ((4 : ℂ) / (s - 1)).re = 4 * (s.re - 1) / ((s.re - 1) ^ 2 + s.im ^ 2) := by
    rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero, zero_mul]
    ring
  have him_div : ((4 : ℂ) / (s - 1)).im = -(4 * s.im) / ((s.re - 1) ^ 2 + s.im ^ 2) := by
    rw [div_eq_mul_inv, Complex.mul_im, Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, sub_zero, zero_mul, add_zero]
    ring
  have hw_re : w.re = 4 * (s.re - 1) / ((s.re - 1) ^ 2 + s.im ^ 2) + 1 / 2 + s.re / 48 := by
    dsimp only [w]
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re]
    rw [hre_div]
  have hw_im : w.im = -(4 * s.im) / ((s.re - 1) ^ 2 + s.im ^ 2) + s.im / 48 := by
    dsimp only [w]
    simp only [Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div, add_zero]
    rw [him_div]
  have hre_div_neg : 4 * (s.re - 1) / ((s.re - 1) ^ 2 + s.im ^ 2) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hden_pos
  have hre_div_gt : -(2 / 100 : ℝ) < 4 * (s.re - 1) / ((s.re - 1) ^ 2 + s.im ^ 2) := by
    rw [lt_div_iff₀ hden_pos]; nlinarith
  have hw_re_pos : 0 < w.re := by linarith
  have hw_re_lt : w.re < 25 / 48 := by linarith
  have him_div_gt : -(52 / 100 : ℝ) < -(4 * s.im) / ((s.re - 1) ^ 2 + s.im ^ 2) := by
    rw [lt_div_iff₀ hden_pos]; nlinarith
  have him_div_lt : -(4 * s.im) / ((s.re - 1) ^ 2 + s.im ^ 2) < -(40 / 170 : ℝ) := by
    rw [div_lt_iff₀ hden_pos]; nlinarith
  have hw_im_gt : -(32 / 100 : ℝ) < w.im := by linarith
  have hw_im_lt : w.im < 4 / 100 := by linarith
  have hw_sq : ‖w‖ ^ 2 < (62 / 100 : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  have hw_lt : ‖w‖ < 62 / 100 := by
    have h1 : 0 ≤ ‖w‖ := norm_nonneg _
    nlinarith
  have h4pow_split : (4 : ℝ) ^ (-(s.re + 3)) = (4 : ℝ) ^ (-s.re) / 64 := by
    rw [show -(s.re + 3 : ℝ) = (-s.re) + (-3) by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 4)]
    norm_num [Real.rpow_neg]
    ring
  have htail_norm : ‖(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail4 s‖ ≤
      (4 : ℝ) ^ (-s.re) * ((‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖) / (46080 * (s.re + 3))) := by
    have htail := norm_cTerm4Tail4_le hs_pos
    rw [h4pow_split] at htail
    rw [norm_mul, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    have hmul := mul_le_mul_of_nonneg_left htail
      (by positivity : 0 ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24)
    calc ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 * ‖cTerm4Tail4 s‖
        ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ / 24 *
            ((1 / (30 * (s.re + 3))) * ((4 : ℝ) ^ (-s.re) / 64)) := hmul
      _ = (4 : ℝ) ^ (-s.re) * ((‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖) / (46080 * (s.re + 3))) := by
          have hne : (s.re + 3 : ℝ) ≠ 0 := by linarith
          field_simp [hne]; ring
  have hns0 : ‖s‖ ^ 2 < 170 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith only [hs_gt, hs_lt, him_gt, him_le]
  have hns1 : ‖s + 1‖ ^ 2 < 173 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero]
    nlinarith only [hs_gt, hs_lt, him_gt, him_le]
  have hns2 : ‖s + 2‖ ^ 2 < 178 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero]
    nlinarith only [hs_gt, hs_lt, him_gt, him_le]
  have hns3 : ‖s + 3‖ ^ 2 < 185 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.re_ofNat, Complex.add_im, Complex.im_ofNat, add_zero]
    nlinarith only [hs_gt, hs_lt, him_gt, him_le]
  have hprod01 : ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 < 170 * 173 := by
    have h0 : 0 ≤ ‖s‖ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ ‖s + 1‖ ^ 2 := sq_nonneg _
    nlinarith only [hns0, hns1, h0, h1]
  have hprod23 : ‖s + 2‖ ^ 2 * ‖s + 3‖ ^ 2 < 178 * 185 := by
    have h2 : 0 ≤ ‖s + 2‖ ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ‖s + 3‖ ^ 2 := sq_nonneg _
    nlinarith only [hns2, hns3, h2, h3]
  have hprod_all : ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 * ‖s + 2‖ ^ 2 * ‖s + 3‖ ^ 2 < 170 * 173 * 178 * 185 := by
    have ha : 0 ≤ ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 := by positivity
    have hb : 0 ≤ ‖s + 2‖ ^ 2 * ‖s + 3‖ ^ 2 := by positivity
    have h1 : (‖s‖ ^ 2 * ‖s + 1‖ ^ 2) * (‖s + 2‖ ^ 2 * ‖s + 3‖ ^ 2) <
        (170 * 173) * (178 * 185) := by
      nlinarith only [hprod01, hprod23, ha, hb]
    linarith only [h1]
  have hprod_lt : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ < 31121 := by
    have hsq : (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖) ^ 2 =
        ‖s‖ ^ 2 * ‖s + 1‖ ^ 2 * ‖s + 2‖ ^ 2 * ‖s + 3‖ ^ 2 := by ring
    have hnn : 0 ≤ ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ := by positivity
    nlinarith only [hprod_all, hsq, hnn]
  have hB_lt : (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖) / (46080 * (s.re + 3)) < 20 / 100 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 46080 * (s.re + 3))]
    nlinarith only [hprod_lt, hs_gt]
  have hterm1 : ‖(4 : ℂ) ^ (-s) * w‖ < (4 : ℝ) ^ (-s.re) * (62 / 100) := by
    rw [norm_mul, h4norm]
    exact mul_lt_mul_of_pos_left hw_lt h4pos
  have hterm2 : ‖(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail4 s‖ <
      (4 : ℝ) ^ (-s.re) * (20 / 100) :=
    htail_norm.trans_lt (mul_lt_mul_of_pos_left hB_lt h4pos)
  calc ‖(4 : ℂ) ^ (-s) * w - (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail4 s‖
      ≤ ‖(4 : ℂ) ^ (-s) * w‖ + ‖(s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail4 s‖ :=
        norm_sub_le _ _
    _ < (4 : ℝ) ^ (-s.re) * (62 / 100) + (4 : ℝ) ^ (-s.re) * (20 / 100) :=
        add_lt_add hterm1 hterm2
    _ = (4 : ℝ) ^ (-s.re) * (82 / 100) := by ring

end OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  open OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1 in
  intro s hs_gt hs_lt him_gt him_le hs0
  have hs_pos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := by
    intro h1
    rw [h1, Complex.one_re] at hs_lt
    exact lt_irrefl 1 hs_lt
  have hEM := riemannZeta_eq_eulerMaclaurin4_from4 hs_pos hs1
  rw [hs0] at hEM
  have herr : ‖(4 : ℂ) ^ (-s) * (4 / (s - 1) + 1 / 2 + s / 48) -
      (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail4 s‖ <
      (4 : ℝ) ^ (-s.re) * (82 / 100) := err4_bound hs_gt hs_lt him_gt him_le
  have hadd : (1 : ℂ) + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s) +
      ((4 : ℂ) ^ (-s) * (4 / (s - 1) + 1 / 2 + s / 48) -
        (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail4 s) = 0 := by
    linear_combination -hEM
  generalize ((4 : ℂ) ^ (-s) * (4 / (s - 1) + 1 / 2 + s / 48) -
      (s * (s + 1) * (s + 2) * (s + 3) / 24) * cTerm4Tail4 s) = err at herr hadd
  clear hEM
  let p3 : ℂ := 1 + (2 : ℂ) ^ (-s) + (3 : ℂ) ^ (-s)
  have hp3_eq : p3 = -err := by
    dsimp only [p3]
    linear_combination hadd
  have hpi_lo : (31415 / 10000 : ℝ) < Real.pi := by have := Real.pi_gt_d4; linarith
  have hpi_hi : Real.pi < (31416 / 10000 : ℝ) := by have := Real.pi_lt_d4; linarith
  have hlog2_lo : (6931 / 10000 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog2_hi : Real.log 2 < (6932 / 10000 : ℝ) := by
    have := Real.log_two_lt_d9; linarith
  obtain ⟨hlog3_lo, hlog3_hi⟩ := log_three_bounds
  by_cases ht12 : s.im ≤ 12
  · -- Subcase A: 10 < s.im ≤ 12, prove p3.re > ‖err‖
    have hcos2 : -(1 / 2 : ℝ) ≤ Real.cos (s.im * Real.log 2) := by
      have h1 : 2 * Real.pi ≤ s.im * Real.log 2 := by nlinarith
      have h2 : s.im * Real.log 2 ≤ 2 * Real.pi + 2 * Real.pi / 3 := by nlinarith
      have heq : Real.cos (s.im * Real.log 2) = Real.cos (s.im * Real.log 2 - 2 * Real.pi) := by
        rw [Real.cos_sub_two_pi]
      rw [heq]
      have hle := Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith)
        (show s.im * Real.log 2 - 2 * Real.pi ≤ 2 * Real.pi / 3 by linarith)
      have hval : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
        rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
          Real.cos_pi_div_three]
      linarith
    have hcos3 : -(1 / 10 : ℝ) ≤ Real.cos (s.im * Real.log 3) := by
      have h1 : 7 * Real.pi / 2 - 1 / 10 ≤ s.im * Real.log 3 := by nlinarith
      have h2 : s.im * Real.log 3 ≤ 9 * Real.pi / 2 := by nlinarith
      by_cases hge : 7 * Real.pi / 2 ≤ s.im * Real.log 3
      · have heq : Real.cos (s.im * Real.log 3) = Real.cos (s.im * Real.log 3 - 4 * Real.pi) := by
          rw [show s.im * Real.log 3 - 4 * Real.pi = (s.im * Real.log 3 - 2 * Real.pi) - 2 * Real.pi by ring,
            Real.cos_sub_two_pi, Real.cos_sub_two_pi]
        rw [heq]
        have hnn : 0 ≤ Real.cos (s.im * Real.log 3 - 4 * Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
        linarith
      · push Not at hge
        set u : ℝ := 7 * Real.pi / 2 - s.im * Real.log 3
        have hu_pos : 0 < u := by dsimp only [u]; linarith
        have hu_le : u ≤ 1 / 10 := by dsimp only [u]; linarith
        have hcos_eq : Real.cos (s.im * Real.log 3) = -Real.sin u := by
          have hx : s.im * Real.log 3 = (Real.pi / 2 - u) + 3 * Real.pi := by dsimp only [u]; ring
          rw [hx, show (Real.pi / 2 - u) + 3 * Real.pi = ((Real.pi / 2 - u) + Real.pi) + 2 * Real.pi by ring,
            Real.cos_add_two_pi, Real.cos_add_pi, Real.cos_pi_div_two_sub]
        have hsin_le : Real.sin u ≤ u := Real.sin_le hu_pos.le
        rw [hcos_eq]
        linarith
    have h2le : (2 : ℝ) ^ (-s.re) ≤ 71 / 100 := by
      have h1 : (2 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hsq : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num [Real.rpow_neg]
      have hp : 0 ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith
    have h3le : (3 : ℝ) ^ (-s.re) ≤ 58 / 100 := by
      have h1 : (3 : ℝ) ^ (-s.re) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hsq : ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num [Real.rpow_neg]
      have hp : 0 ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith
    have h4le : (4 : ℝ) ^ (-s.re) ≤ 1 / 2 := by
      have h1 : (4 : ℝ) ^ (-s.re) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hsq : ((4 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num [Real.rpow_neg]
      have hp : 0 ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      nlinarith
    have hp3_re : p3.re = 1 + (2 : ℝ) ^ (-s.re) * Real.cos (s.im * Real.log 2) +
        (3 : ℝ) ^ (-s.re) * Real.cos (s.im * Real.log 3) := by
      have h2re : ((2 : ℂ) ^ (-s)).re = (2 : ℝ) ^ (-s.re) * Real.cos (s.im * Real.log 2) := by
        simpa using cpow_neg_re_eq (by norm_num : (0 : ℝ) < 2) s
      have h3re : ((3 : ℂ) ^ (-s)).re = (3 : ℝ) ^ (-s.re) * Real.cos (s.im * Real.log 3) := by
        simpa using cpow_neg_re_eq (by norm_num : (0 : ℝ) < 3) s
      dsimp only [p3]
      simp only [Complex.add_re, Complex.one_re, h2re, h3re]
    have h2term : -(1 / 2 : ℝ) * (71 / 100) ≤ (2 : ℝ) ^ (-s.re) * Real.cos (s.im * Real.log 2) := by
      have h2pos : 0 < (2 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
      nlinarith
    have h3term : -(1 / 10 : ℝ) * (58 / 100) ≤ (3 : ℝ) ^ (-s.re) * Real.cos (s.im * Real.log 3) := by
      have h3pos : 0 < (3 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
      nlinarith
    have hp3_gt : (58 / 100 : ℝ) < p3.re := by linarith
    have herr_lt : ‖err‖ < 41 / 100 := by linarith
    have hp3_le_err : p3.re ≤ ‖err‖ := by
      have h1 : p3.re = (-err).re := congrArg Complex.re hp3_eq
      rw [h1, Complex.neg_re]
      have h2 := Complex.abs_re_le_norm err
      linarith [(abs_le.mp h2).1]
    linarith
  · -- Subcase B: 12 < s.im ≤ 13, prove -p3.im > ‖err‖
    push Not at ht12
    have hsin2 : (26 / 100 : ℝ) ≤ Real.sin (s.im * Real.log 2) := by
      set u : ℝ := 3 * Real.pi - s.im * Real.log 2
      have hu_lo : (41 / 100 : ℝ) ≤ u := by dsimp only [u]; nlinarith
      have hu_hi : u ≤ Real.pi / 2 := by dsimp only [u]; nlinarith
      have hsin_eq : Real.sin (s.im * Real.log 2) = Real.sin u := by
        have hx : s.im * Real.log 2 = (Real.pi - u) + 2 * Real.pi := by dsimp only [u]; ring
        rw [hx, Real.sin_add_two_pi, Real.sin_pi_sub]
      have hmul := Real.mul_le_sin (by linarith : 0 ≤ u) hu_hi
      have hdiv : (26 / 100 : ℝ) ≤ (2 / Real.pi) * u := by
        rw [show (2 / Real.pi) * u = (2 * u) / Real.pi by ring, le_div_iff₀ Real.pi_pos]
        nlinarith
      linarith
    have hsin3 : (1 / 2 : ℝ) ≤ Real.sin (s.im * Real.log 3) := by
      have h1 : 4 * Real.pi + Real.pi / 6 ≤ s.im * Real.log 3 := by nlinarith
      have h2 : s.im * Real.log 3 ≤ 4 * Real.pi + 5 * Real.pi / 6 := by nlinarith
      set v : ℝ := s.im * Real.log 3 - 4 * Real.pi
      have hsin_eq : Real.sin (s.im * Real.log 3) = Real.sin v := by
        have hx : s.im * Real.log 3 = (v + 2 * Real.pi) + 2 * Real.pi := by dsimp only [v]; ring
        rw [hx, Real.sin_add_two_pi, Real.sin_add_two_pi]
      rw [hsin_eq]
      by_cases hv : v ≤ Real.pi / 2
      · have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hv
          (show Real.pi / 6 ≤ v by dsimp only [v]; linarith)
        rw [Real.sin_pi_div_six] at hle
        exact hle
      · push Not at hv
        have hsym : Real.sin v = Real.sin (Real.pi - v) := (Real.sin_pi_sub v).symm
        rw [hsym]
        have hle := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith)
          (show Real.pi / 6 ≤ Real.pi - v by dsimp only [v]; linarith)
        rw [Real.sin_pi_div_six] at hle
        exact hle
    have hp3_nim : -p3.im = (2 : ℝ) ^ (-s.re) * Real.sin (s.im * Real.log 2) +
        (3 : ℝ) ^ (-s.re) * Real.sin (s.im * Real.log 3) := by
      have h2im : ((2 : ℂ) ^ (-s)).im = -((2 : ℝ) ^ (-s.re) * Real.sin (s.im * Real.log 2)) := by
        simpa using cpow_neg_im_eq (by norm_num : (0 : ℝ) < 2) s
      have h3im : ((3 : ℂ) ^ (-s)).im = -((3 : ℝ) ^ (-s.re) * Real.sin (s.im * Real.log 3)) := by
        simpa using cpow_neg_im_eq (by norm_num : (0 : ℝ) < 3) s
      dsimp only [p3]
      simp only [Complex.add_im, Complex.one_im, zero_add, h2im, h3im]
      ring
    have h4pos : 0 < (4 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
    have h2ratio : (4 : ℝ) ^ (-s.re) * (141 / 100) ≤ (2 : ℝ) ^ (-s.re) := by
      have hfac : (2 : ℝ) ^ (-s.re) = (4 : ℝ) ^ (-s.re) * (2 : ℝ) ^ s.re := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num),
          mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero,
          mul_one]
      rw [hfac]
      apply mul_le_mul_of_nonneg_left _ h4pos.le
      have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_gt.le
      have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      have hp : 0 ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
      nlinarith
    have h3ratio : (4 : ℝ) ^ (-s.re) * (115 / 100) ≤ (3 : ℝ) ^ (-s.re) := by
      have hfac : (3 : ℝ) ^ (-s.re) = (4 : ℝ) ^ (-s.re) * (4 / 3 : ℝ) ^ s.re := by
        rw [Real.div_rpow (by norm_num) (by norm_num),
          show (4 : ℝ) ^ (-s.re) * ((4 : ℝ) ^ s.re / (3 : ℝ) ^ s.re) =
            ((4 : ℝ) ^ (-s.re) * (4 : ℝ) ^ s.re) / (3 : ℝ) ^ s.re by ring,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 4), neg_add_cancel, Real.rpow_zero, one_div,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
      rw [hfac]
      apply mul_le_mul_of_nonneg_left _ h4pos.le
      have h1 : (4 / 3 : ℝ) ^ (1 / 2 : ℝ) ≤ (4 / 3 : ℝ) ^ s.re :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_gt.le
      have hsq : ((4 / 3 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 4 / 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4 / 3)]; norm_num
      have hp : 0 ≤ (4 / 3 : ℝ) ^ (1 / 2 : ℝ) := by positivity
      nlinarith
    have h2pos : 0 < (2 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
    have h3pos : 0 < (3 : ℝ) ^ (-s.re) := Real.rpow_pos_of_pos (by norm_num) _
    have h2t : (4 : ℝ) ^ (-s.re) * (36 / 100) ≤ (2 : ℝ) ^ (-s.re) * Real.sin (s.im * Real.log 2) := by
      nlinarith only [h2ratio, hsin2, h4pos]
    have h3t : (4 : ℝ) ^ (-s.re) * (57 / 100) ≤ (3 : ℝ) ^ (-s.re) * Real.sin (s.im * Real.log 3) := by
      nlinarith only [h3ratio, hsin3, h4pos]
    have hp3_gt : (4 : ℝ) ^ (-s.re) * (93 / 100) ≤ -p3.im := by
      rw [hp3_nim]
      linarith only [h2t, h3t]
    have hp3_le_err : -p3.im ≤ ‖err‖ := by
      have h1 : p3.im = (-err).im := congrArg Complex.im hp3_eq
      rw [h1, Complex.neg_im, neg_neg]
      exact (abs_le.mp (Complex.abs_im_le_norm err)).2
    have hfin : (4 : ℝ) ^ (-s.re) * (93 / 100) < (4 : ℝ) ^ (-s.re) * (82 / 100) :=
      lt_of_le_of_lt (hp3_gt.trans hp3_le_err) herr
    nlinarith only [hfin, h4pos]
