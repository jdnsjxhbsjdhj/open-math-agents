import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing

-- Credit: @bigdegenenergy

/-!
Proof of `RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H3.R1.H3.R1.H2`.

We prove the classical de la Vallee Poussin zero-free region near `Re(s) = 1`:
for all `s : ℂ` with `1 / 2 < s.re < 1`, `5 < s.im`, and
`1 - 1 / (5000 * Real.log (s.im + 2)) ≤ s.re`, we have `riemannZeta s ≠ 0`.

Method:
1. Establish the first-order Euler-Maclaurin continuation
   `riemannZeta s = s * (1 / (s - 1) - cTermTSum s)` on `0 < s.re`, `s ≠ 1`, yielding
   `‖riemannZeta (1 + ε)‖ ≤ 2 / ε` and `‖riemannZeta z‖ ≤ 2 * (z.im + 3)` on
   `1 / 2 ≤ z.re ≤ 2`, `2 ≤ z.im`.
2. Using `F s = s - s * (s - 1) * cTermTSum s = (s - 1) * riemannZeta s` and Cauchy's derivative
   estimate on `closedBall (1 + ε) (1 / 2)`, establish the sharp pole bound
   `-(logDeriv riemannZeta (1 + ε)).re ≤ 1 / ε + 16` for `0 < ε ≤ 1 / 2`.
3. From `LSeries_one_mul_Lseries_moebius` and `|μ n| ≤ 1`, deduce the lower bound
   `ε / 2 ≤ ‖riemannZeta (1 + ε + t * I)‖`.
4. From `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` and `3 + 4 cos θ + cos (2 θ) = 2 (1 + cos θ) ^ 2 ≥ 0`,
   prove the logarithmic-derivative 3-4-1 inequality.
5. Prove Landau's lemma on `closedBall 0 R` using `MeromorphicOn.exists_canonicalDecomp`
   (finite Blaschke product), the maximum modulus principle, `DifferentiableOn.isExactOn_ball`
   (holomorphic logarithm), and the Schwarz / Borel-Caratheodory derivative bound.
6. Apply Landau's lemma with `R = 1 / 2` and `ε = 1 / (400 * Real.log (t + 2))` at
   `1 + ε + t * I` and `1 + ε + 2 * t * I` to contradict `1 - s.re ≤ 1 / (5000 * Real.log (t + 2))`.
-/

namespace OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2

open Real Complex MeasureTheory Filter Topology Set Metric
open scoped ComplexConjugate ArithmeticFunction.vonMangoldt

/- ### Section 1: First-order Euler-Maclaurin continuation and growth bounds -/

noncomputable def cTerm (n : ℕ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), ((x - (n + 1 : ℝ) : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)

noncomputable def cTermTSum (s : ℂ) : ℂ :=
  ∑' n : ℕ, cTerm n s

noncomputable def majTerm (σ : ℝ) (n : ℕ) : ℝ :=
  (1 / (2 * σ)) * ((n + 1 : ℝ) ^ (-σ) - (n + 2 : ℝ) ^ (-σ))

private lemma integral_sub_mid_eq_zero (a : ℝ) :
    ∫ x : ℝ in a..(a + 1), (x - (a + 1 / 2)) = 0 := by
  have h1 : ∫ x : ℝ in a..(a + 1), (x - (a + 1 / 2)) =
      (∫ x : ℝ in a..(a + 1), x) - ∫ _x : ℝ in a..(a + 1), (a + 1 / 2) := by
    apply intervalIntegral.integral_sub
    · exact continuous_id.intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  rw [h1, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_one_div_rpow_step (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ in (n + 1 : ℝ)..(n + 2 : ℝ), 1 / x ^ (σ + 1) =
      (1 / σ) * ((n + 1 : ℝ) ^ (-σ) - (n + 2 : ℝ) ^ (-σ)) := by
  have hle : (n + 1 : ℝ) ≤ (n + 2 : ℝ) := by linarith
  have hcongr : Set.EqOn (fun x : ℝ ↦ 1 / x ^ (σ + 1)) (fun x : ℝ ↦ x ^ (-(σ + 1)))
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
  have hr : -(σ + 1) ≠ -1 := by linarith
  rw [integral_rpow (Or.inr ⟨hr, h0⟩)]
  have hexp : -(σ + 1) + 1 = -σ := by ring
  rw [hexp]
  field_simp [hσ.ne']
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

private lemma norm_cTermTSum_le {s : ℂ} (hs : 0 < s.re) :
    ‖cTermTSum s‖ ≤ 1 / (2 * s.re) := by
  have hmaj := hasSum_majTerm hs
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖cTerm n s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm_le hs le_rfl) hmaj.summable
  calc ‖cTermTSum s‖
      ≤ ∑' n : ℕ, ‖cTerm n s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, majTerm s.re n :=
        hnorm_sum.tsum_le_tsum (norm_cTerm_le hs le_rfl) hmaj.summable
    _ = 1 / (2 * s.re) := hmaj.tsum_eq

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
    refine ContinuousOn.mul (by fun_prop)
      (ContinuousOn.mul (ContinuousOn.mul ?_ ?_) continuousOn_const)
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

lemma norm_riemannZeta_one_add_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ‖riemannZeta (1 + (ε : ℂ))‖ ≤ 2 / ε := by
  have hre : (1 + (ε : ℂ)).re = 1 + ε := by simp
  have hpos : 0 < (1 + (ε : ℂ)).re := by linarith
  have hne1 : (1 + (ε : ℂ)) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [riemannZeta_eq_eulerMaclaurin hpos hne1, norm_mul]
  have hnorm_s : ‖(1 : ℂ) + (ε : ℂ)‖ = 1 + ε := by
    have heq : (1 : ℂ) + (ε : ℂ) = ((1 + ε : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hinv : ‖(1 : ℂ) / ((1 + (ε : ℂ)) - 1)‖ = 1 / ε := by
    rw [add_sub_cancel_left, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε0]
  have hF : ‖cTermTSum (1 + (ε : ℂ))‖ ≤ 1 / (2 * (1 + ε)) := by
    simpa [hre] using norm_cTermTSum_le hpos
  have hdiff : ‖(1 : ℂ) / ((1 + (ε : ℂ)) - 1) - cTermTSum (1 + (ε : ℂ))‖ ≤
      1 / ε + 1 / (2 * (1 + ε)) := by
    calc ‖(1 : ℂ) / ((1 + (ε : ℂ)) - 1) - cTermTSum (1 + (ε : ℂ))‖
        ≤ ‖(1 : ℂ) / ((1 + (ε : ℂ)) - 1)‖ + ‖cTermTSum (1 + (ε : ℂ))‖ := norm_sub_le _ _
      _ ≤ 1 / ε + 1 / (2 * (1 + ε)) := by linarith
  have hmul : ‖(1 : ℂ) + (ε : ℂ)‖ *
      ‖(1 : ℂ) / ((1 + (ε : ℂ)) - 1) - cTermTSum (1 + (ε : ℂ))‖ ≤
      (1 + ε) * (1 / ε + 1 / (2 * (1 + ε))) := by
    rw [hnorm_s]
    exact mul_le_mul_of_nonneg_left hdiff (by linarith)
  have halg : (1 + ε) * (1 / ε + 1 / (2 * (1 + ε))) = 1 / ε + 3 / 2 := by
    have h1p : (1 + ε : ℝ) ≠ 0 := by linarith
    field_simp [hε0.ne', h1p]
    ring
  have hfin : 1 / ε + 3 / 2 ≤ 2 / ε := by
    have h3 : (3 / 2 : ℝ) ≤ 1 / ε := by
      rw [le_div_iff₀ hε0]
      linarith
    have h2 : (2 / ε : ℝ) = 1 / ε + 1 / ε := by ring
    linarith
  linarith

lemma norm_riemannZeta_linear_le {z : ℂ} (hre1 : 1 / 2 ≤ z.re) (hre2 : z.re ≤ 2)
    (him : 2 ≤ z.im) : ‖riemannZeta z‖ ≤ 2 * (z.im + 3) := by
  have hz_pos : 0 < z.re := by linarith
  have hz_ne1 : z ≠ 1 := by
    intro h1
    rw [h1, Complex.one_im] at him
    linarith
  rw [riemannZeta_eq_eulerMaclaurin hz_pos hz_ne1, norm_mul]
  have hnorm_z : ‖z‖ ≤ z.im + 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hz_pos, abs_of_pos (by linarith : 0 < z.im)] at h1
    linarith
  have hzm1 : 2 ≤ ‖z - 1‖ := by
    have h1 := Complex.abs_im_le_norm (z - 1)
    simp only [Complex.sub_im, Complex.one_im, sub_zero, abs_of_pos (by linarith : 0 < z.im)] at h1
    linarith
  have hinv : ‖(1 : ℂ) / (z - 1)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num) hzm1
  have hcT : ‖cTermTSum z‖ ≤ 1 := by
    calc ‖cTermTSum z‖ ≤ 1 / (2 * z.re) := norm_cTermTSum_le hz_pos
      _ ≤ 1 := by
        rw [div_le_one (by linarith)]
        linarith
  have hdiff : ‖(1 : ℂ) / (z - 1) - cTermTSum z‖ ≤ 3 / 2 := by
    calc ‖(1 : ℂ) / (z - 1) - cTermTSum z‖
        ≤ ‖(1 : ℂ) / (z - 1)‖ + ‖cTermTSum z‖ := norm_sub_le _ _
      _ ≤ 1 / 2 + 1 := by linarith
      _ = 3 / 2 := by norm_num
  have hmul := mul_le_mul hnorm_z hdiff (norm_nonneg _) (by linarith)
  linarith

/- ### Section 2: Sharp pole bound on `-Re(logDeriv riemannZeta (1 + ε))` -/

private noncomputable def zetaReg (s : ℂ) : ℂ :=
  s - s * (s - 1) * cTermTSum s

private lemma zetaReg_eq_mul_riemannZeta {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    zetaReg s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_eulerMaclaurin hs hs1]
  have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  dsimp only [zetaReg]
  field_simp [hsub]

private lemma differentiableOn_zetaReg :
    DifferentiableOn ℂ zetaReg {s : ℂ | 0 < s.re} := by
  intro s hs
  have hc : DifferentiableAt ℂ cTermTSum s :=
    differentiableOn_cTermTSum.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ w - w * (w - 1) * cTermTSum w) s :=
    differentiableAt_id.sub
      ((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const _))).mul hc)
  exact h1.differentiableWithinAt

lemma neg_logDeriv_riemannZeta_real_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    -(logDeriv riemannZeta (1 + (ε : ℂ))).re ≤ 1 / ε + 16 := by
  let s : ℂ := 1 + (ε : ℂ)
  have hs_re : s.re = 1 + ε := by dsimp only [s]; simp
  have hs_im : s.im = 0 := by dsimp only [s]; simp
  have hs_pos : 0 < s.re := by linarith
  have hs_ne1 : s ≠ 1 := by
    intro h1
    have := congrArg Complex.re h1
    simp only [hs_re, Complex.one_re] at this
    linarith
  have hs_sub : s - 1 = (ε : ℂ) := by dsimp only [s]; ring
  have hball_sub : closedBall s (1 / 2) ⊆ {z : ℂ | 0 < z.re} := by
    intro z hz
    have hdist : ‖z - s‖ ≤ 1 / 2 := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hz
    have hre_d : |z.re - s.re| ≤ 1 / 2 := by
      have h1 := Complex.abs_re_le_norm (z - s)
      simp only [Complex.sub_re] at h1
      exact h1.trans hdist
    obtain ⟨hl, _⟩ := abs_le.mp hre_d
    change 0 < z.re
    linarith
  have hdiff_cl : ∀ z ∈ closedBall s (1 / 2), DifferentiableAt ℂ zetaReg z := by
    intro z hz
    exact differentiableOn_zetaReg.differentiableAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (hball_sub hz))
  have hd : DiffContOnCl ℂ zetaReg (ball s (1 / 2)) := by
    refine ⟨fun z hz ↦ (hdiff_cl z (ball_subset_closedBall hz)).differentiableWithinAt,
      fun z hz ↦ (hdiff_cl z (closure_ball_subset_closedBall hz)).continuousAt.continuousWithinAt⟩
  have hbound : ∀ z ∈ sphere s (1 / 2), ‖zetaReg z‖ ≤ 6 := by
    intro z hz
    have hdist : ‖z - s‖ = 1 / 2 := by simpa [Complex.dist_eq] using Metric.mem_sphere.mp hz
    have hre_d : |z.re - s.re| ≤ 1 / 2 := by
      have h1 := Complex.abs_re_le_norm (z - s)
      simp only [Complex.sub_re] at h1
      exact h1.trans hdist.le
    have him_d : |z.im - s.im| ≤ 1 / 2 := by
      have h1 := Complex.abs_im_le_norm (z - s)
      simp only [Complex.sub_im] at h1
      exact h1.trans hdist.le
    obtain ⟨hre_l, hre_u⟩ := abs_le.mp hre_d
    obtain ⟨him_l, him_u⟩ := abs_le.mp him_d
    have hz_re_ge : 1 / 2 < z.re := by linarith
    have hz_norm : ‖z‖ ≤ 3 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos (by linarith : 0 < z.re)] at h1
      have h2 : |z.im| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
      linarith
    have hzm1_norm : ‖z - 1‖ ≤ 1 := by
      have h1 : z - 1 = (z - s) + (s - 1) := by ring
      rw [h1]
      calc ‖(z - s) + (s - 1)‖
          ≤ ‖z - s‖ + ‖s - 1‖ := norm_add_le _ _
        _ = 1 / 2 + ε := by
            rw [hdist, hs_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
        _ ≤ 1 := by linarith
    have hcT_le : ‖cTermTSum z‖ ≤ 1 := by
      calc ‖cTermTSum z‖ ≤ 1 / (2 * z.re) := norm_cTermTSum_le (by linarith)
        _ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    dsimp only [zetaReg]
    calc ‖z - z * (z - 1) * cTermTSum z‖
        ≤ ‖z‖ + ‖z * (z - 1) * cTermTSum z‖ := norm_sub_le _ _
      _ = ‖z‖ + ‖z‖ * ‖z - 1‖ * ‖cTermTSum z‖ := by rw [norm_mul, norm_mul]
      _ ≤ 3 + 3 * 1 * 1 := by
          have hmul1 : ‖z‖ * ‖z - 1‖ ≤ 3 * 1 :=
            mul_le_mul hz_norm hzm1_norm (norm_nonneg _) (by norm_num)
          have hmul2 : ‖z‖ * ‖z - 1‖ * ‖cTermTSum z‖ ≤ (3 * 1) * 1 :=
            mul_le_mul hmul1 hcT_le (norm_nonneg _) (by norm_num)
          linarith
      _ = 6 := by norm_num
  have hderiv_le : ‖deriv zetaReg s‖ ≤ 12 := by
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (R := 1 / 2) (C := 6) (by norm_num) hd hbound
    norm_num at hc
    exact hc
  have hFs_ge : 3 / 4 < ‖zetaReg s‖ := by
    have hnorm_s : ‖s‖ = 1 + ε := by
      have heq : s = ((1 + ε : ℝ) : ℂ) := by dsimp only [s]; push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hnorm_sub : ‖s - 1‖ = ε := by
      rw [hs_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0]
    have hcT_le : ‖cTermTSum s‖ ≤ 1 / (2 * (1 + ε)) := by
      simpa [hs_re] using norm_cTermTSum_le hs_pos
    have hprod_le : ‖s * (s - 1) * cTermTSum s‖ ≤ ε / 2 := by
      rw [norm_mul, norm_mul, hnorm_s, hnorm_sub]
      calc (1 + ε) * ε * ‖cTermTSum s‖
          ≤ (1 + ε) * ε * (1 / (2 * (1 + ε))) :=
            mul_le_mul_of_nonneg_left hcT_le (by positivity)
        _ = ε / 2 := by
            have h1p : (1 + ε : ℝ) ≠ 0 := by linarith
            field_simp [h1p]
    have hrev := norm_sub_norm_le s (s * (s - 1) * cTermTSum s)
    dsimp only [zetaReg]
    linarith
  have hFs_ne0 : zetaReg s ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hFs_ge
    linarith
  have hzeta_ne0 : riemannZeta s ≠ 0 :=
    riemannZeta_ne_zero_of_one_le_re (by linarith)
  have hev : zetaReg =ᶠ[𝓝 s] fun w : ℂ ↦ (w - 1) * riemannZeta w := by
    have hopen : IsOpen ({z : ℂ | 0 < z.re} \ {1}) :=
      (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
    filter_upwards [hopen.mem_nhds ⟨hs_pos, hs_ne1⟩] with z hz
    exact zetaReg_eq_mul_riemannZeta hz.1 hz.2
  have hlog : logDeriv zetaReg s = 1 / (s - 1) + logDeriv riemannZeta s := by
    have hcongr : logDeriv zetaReg s = logDeriv (fun w : ℂ ↦ (w - 1) * riemannZeta w) s := by
      simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
    rw [hcongr, logDeriv_mul (f := fun w : ℂ ↦ w - 1) (g := riemannZeta) s
      (sub_ne_zero.mpr hs_ne1) hzeta_ne0
      (differentiableAt_id.sub_const (1 : ℂ)) (differentiableAt_riemannZeta hs_ne1)]
    congr 1
    simp only [logDeriv_apply, deriv_sub_const, deriv_id'']
  have hneg : -(logDeriv riemannZeta s) = 1 / (s - 1) - logDeriv zetaReg s := by
    linear_combination hlog
  have hre_neg : -(logDeriv riemannZeta s).re = 1 / ε - (logDeriv zetaReg s).re := by
    have h1 := congrArg Complex.re hneg
    simp only [Complex.neg_re, Complex.sub_re] at h1
    have hinv_re : ((1 : ℂ) / (s - 1)).re = 1 / ε := by
      rw [hs_sub, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]
    rw [hinv_re] at h1
    exact h1
  have hratio_le : ‖logDeriv zetaReg s‖ ≤ 16 := by
    rw [logDeriv_apply, norm_div]
    rw [div_le_iff₀ (by linarith : 0 < ‖zetaReg s‖)]
    linarith
  have hre_bound : -(logDeriv zetaReg s).re ≤ 16 := by
    have h1 : |(logDeriv zetaReg s).re| ≤ ‖logDeriv zetaReg s‖ := Complex.abs_re_le_norm _
    linarith [neg_le_abs (logDeriv zetaReg s).re]
  linarith

/- ### Section 3: Lower bound on `‖riemannZeta (1 + ε + t * I)‖` via Mobius L-series -/

lemma norm_riemannZeta_ge_of_one_add {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (t : ℝ) :
    ε / 2 ≤ ‖riemannZeta (1 + (ε : ℂ) + (t : ℂ) * Complex.I)‖ := by
  let s : ℂ := 1 + (ε : ℂ) + (t : ℂ) * Complex.I
  have hs_re : s.re = 1 + ε := by dsimp only [s]; simp
  have hs_gt1 : 1 < s.re := by linarith
  have hmul := LSeries_one_mul_Lseries_moebius hs_gt1
  rw [LSeries_one_eq_riemannZeta hs_gt1] at hmul
  have h1 : 1 = ‖riemannZeta s‖ * ‖LSeries (fun n ↦ ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ := by
    have h := congrArg norm hmul
    simpa [norm_mul] using h.symm
  have hmu_le : ‖LSeries (fun n ↦ ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ ≤ 2 / ε := by
    have hsum_mu : Summable
        (fun n : ℕ ↦ ‖LSeries.term (fun k ↦ ((ArithmeticFunction.moebius k : ℤ) : ℂ)) s n‖) :=
      (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs_gt1).norm
    have hsum_one : Summable (fun n : ℕ ↦ ‖LSeries.term 1 (1 + (ε : ℂ)) n‖) :=
      (LSeriesSummable_one_iff.mpr (by simp; linarith)).norm
    have hpt : ∀ n : ℕ, ‖LSeries.term (fun k ↦ ((ArithmeticFunction.moebius k : ℤ) : ℂ)) s n‖ ≤
        ‖LSeries.term 1 (1 + (ε : ℂ)) n‖ := by
      intro n
      by_cases hn : n = 0
      · simp [hn, LSeries.term]
      · simp only [LSeries.term_of_ne_zero hn, norm_div, Pi.one_apply, norm_one]
        have hden : ‖(n : ℂ) ^ s‖ = ‖(n : ℂ) ^ (1 + (ε : ℂ))‖ := by
          rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
          simp [hs_re]
        rw [hden]
        have hmu_norm : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        exact div_le_div_of_nonneg_right hmu_norm (norm_nonneg _)
    have htsum_eq : ∑' n : ℕ, ‖LSeries.term 1 (1 + (ε : ℂ)) n‖ =
        (riemannZeta (1 + (ε : ℂ))).re := by
      rw [← LSeries_one_eq_riemannZeta (by simp; linarith)]
      dsimp only [LSeries]
      rw [Complex.re_tsum (LSeriesSummable_one_iff.mpr (by simp; linarith))]
      congr 1
      funext n
      by_cases hn : n = 0
      · simp [hn, LSeries.term]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, norm_div, norm_one]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hcpow : (n : ℂ) ^ (1 + (ε : ℂ)) = (((n : ℝ) ^ (1 + ε) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_natCast,
            Complex.ofReal_cpow hn_pos.le]
        rw [hcpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
          one_div, one_div, ← Complex.ofReal_inv, Complex.ofReal_re]
    calc ‖LSeries (fun n ↦ ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun k ↦ ((ArithmeticFunction.moebius k : ℤ) : ℂ)) s n‖ :=
          norm_tsum_le_tsum_norm hsum_mu
      _ ≤ ∑' n : ℕ, ‖LSeries.term 1 (1 + (ε : ℂ)) n‖ :=
          hsum_mu.tsum_le_tsum hpt hsum_one
      _ = (riemannZeta (1 + (ε : ℂ))).re := htsum_eq
      _ ≤ ‖riemannZeta (1 + (ε : ℂ))‖ := Complex.re_le_norm _
      _ ≤ 2 / ε := norm_riemannZeta_one_add_le hε0 hε1
  have hprod : 1 ≤ ‖riemannZeta s‖ * (2 / ε) := by
    calc 1 = ‖riemannZeta s‖ * ‖LSeries (fun n ↦ ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s‖ := h1
      _ ≤ ‖riemannZeta s‖ * (2 / ε) := mul_le_mul_of_nonneg_left hmu_le (norm_nonneg _)
  have h2e : 0 < 2 / ε := by positivity
  have hdiv : 1 / (2 / ε) ≤ ‖riemannZeta s‖ := by
    rw [div_le_iff₀ h2e]
    linarith
  have heq : 1 / (2 / ε) = ε / 2 := by field_simp [hε0.ne']
  linarith

/- ### Section 4: Logarithmic-derivative 3-4-1 inequality -/

private lemma LSeries_term_vonMangoldt_re {σ t : ℝ} (n : ℕ) :
    (LSeries.term (fun k ↦ (Λ k : ℂ)) ((σ : ℂ) + (t : ℂ) * Complex.I) n).re =
      if n = 0 then 0 else Λ n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
  by_cases hn : n = 0
  · simp [hn, LSeries.term]
  · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdiv : ((Λ n : ℂ) / (n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I)) =
        (Λ n : ℂ) * Complex.exp (-(((σ : ℂ) + (t : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ))) := by
      rw [div_eq_mul_inv, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero (by exact_mod_cast hn)]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
      ring_nf
    rw [hdiv]
    have hexp_arg : -(((σ : ℂ) + (t : ℂ) * Complex.I) * ((Real.log n : ℝ) : ℂ)) =
        ((-σ * Real.log n : ℝ) : ℂ) + ((-t * Real.log n : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp_arg, Complex.exp_add, Complex.exp_ofReal_mul_I]
    have hrpow : Complex.exp ((-σ * Real.log n : ℝ) : ℂ) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_exp, Real.rpow_def_of_pos hn_pos]
      congr 2
      ring
    rw [hrpow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.I_re, Complex.I_im,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im, mul_zero, zero_mul, sub_zero, add_zero,
      mul_one]
    have hcos : Real.cos (-t * Real.log n) = Real.cos (t * Real.log n) := by
      rw [show -t * Real.log n = -(t * Real.log n) by ring, Real.cos_neg]
    rw [hcos]
    ring

lemma three_four_one_neg_logDeriv {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    0 ≤ 3 * (-(logDeriv riemannZeta (σ : ℂ)).re) +
        4 * (-(logDeriv riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)).re) +
        (-(logDeriv riemannZeta ((σ : ℂ) + (2 * t : ℂ) * Complex.I)).re) := by
  let s0 : ℂ := (σ : ℂ)
  let s1 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let s2 : ℂ := (σ : ℂ) + (2 * t : ℂ) * Complex.I
  have hs0 : 1 < s0.re := by simpa [s0] using hσ
  have hs1 : 1 < s1.re := by simpa [s1] using hσ
  have hs2 : 1 < s2.re := by simpa [s2] using hσ
  have hL0 : -(logDeriv riemannZeta s0).re =
      (LSeries (fun k ↦ (Λ k : ℂ)) s0).re := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs0,
      logDeriv_apply, neg_div, Complex.neg_re]
  have hL1 : -(logDeriv riemannZeta s1).re =
      (LSeries (fun k ↦ (Λ k : ℂ)) s1).re := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs1,
      logDeriv_apply, neg_div, Complex.neg_re]
  have hL2 : -(logDeriv riemannZeta s2).re =
      (LSeries (fun k ↦ (Λ k : ℂ)) s2).re := by
    rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs2,
      logDeriv_apply, neg_div, Complex.neg_re]
  rw [hL0, hL1, hL2]
  have hS0 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs0
  have hS1 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs1
  have hS2 := ArithmeticFunction.LSeriesSummable_vonMangoldt hs2
  have hR0 : Summable (fun n ↦ (LSeries.term (fun k ↦ (Λ k : ℂ)) s0 n).re) :=
    Complex.reCLM.summable hS0
  have hR1 : Summable (fun n ↦ (LSeries.term (fun k ↦ (Λ k : ℂ)) s1 n).re) :=
    Complex.reCLM.summable hS1
  have hR2 : Summable (fun n ↦ (LSeries.term (fun k ↦ (Λ k : ℂ)) s2 n).re) :=
    Complex.reCLM.summable hS2
  dsimp only [LSeries]
  rw [Complex.re_tsum hS0, Complex.re_tsum hS1, Complex.re_tsum hS2,
    ← tsum_mul_left, ← tsum_mul_left,
    ← (hR0.mul_left 3).tsum_add (hR1.mul_left 4),
    ← ((hR0.mul_left 3).add (hR1.mul_left 4)).tsum_add hR2]
  apply tsum_nonneg
  intro n
  have hs0_eq : s0 = (σ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I := by dsimp only [s0]; simp
  have hs2_eq : s2 = (σ : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by dsimp only [s2]; push_cast; ring
  rw [hs0_eq, hs2_eq]
  rw [LSeries_term_vonMangoldt_re n, LSeries_term_vonMangoldt_re n, LSeries_term_vonMangoldt_re n]
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte, zero_mul, Real.cos_zero, mul_one]
    have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have hrpow : 0 ≤ (n : ℝ) ^ (-σ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hcos2 : Real.cos (2 * t * Real.log n) =
        2 * Real.cos (t * Real.log n) ^ 2 - 1 := by
      rw [show 2 * t * Real.log n = 2 * (t * Real.log n) by ring, Real.cos_two_mul]
    rw [hcos2]
    have htrig : 3 + 4 * Real.cos (t * Real.log n) + (2 * Real.cos (t * Real.log n) ^ 2 - 1) =
        2 * (1 + Real.cos (t * Real.log n)) ^ 2 := by ring
    have hcomb : 3 * (Λ n * (n : ℝ) ^ (-σ)) +
        4 * (Λ n * (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n)) +
        Λ n * (n : ℝ) ^ (-σ) * (2 * Real.cos (t * Real.log n) ^ 2 - 1) =
        Λ n * (n : ℝ) ^ (-σ) * (2 * (1 + Real.cos (t * Real.log n)) ^ 2) := by ring
    rw [hcomb]
    positivity

/- ### Section 5: Landau's lemma via Blaschke Canonical Decomposition and Borel-Caratheodory -/

private lemma logDeriv_canonicalFactor_zero {R : ℝ} (hR : 0 < R) {u : ℂ}
    (hu : u ∈ ball 0 R) (hu0 : u ≠ 0) :
    logDeriv (canonicalFactor R u) 0 = 1 / u - conj u / (R : ℂ) ^ 2 := by
  have hRne : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hnum : HasDerivAt (fun z : ℂ ↦ (R : ℂ) ^ 2 - conj u * z) (-conj u) 0 := by
    have h1 := (hasDerivAt_const (0 : ℂ) ((R : ℂ) ^ 2)).sub ((hasDerivAt_id (0 : ℂ)).const_mul (conj u))
    exact h1.congr_deriv (by ring)
  have hden : HasDerivAt (fun z : ℂ ↦ (R : ℂ) * (z - u)) (R : ℂ) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℂ)).sub_const u).const_mul (R : ℂ)
    exact h1.congr_deriv (by ring)
  have hden_ne : (R : ℂ) * ((0 : ℂ) - u) ≠ 0 := by
    simp [hRne, hu0]
  have hdiv : HasDerivAt (canonicalFactor R u)
      ((-conj u * ((R : ℂ) * (0 - u)) - ((R : ℂ) ^ 2 - conj u * 0) * (R : ℂ)) /
        ((R : ℂ) * (0 - u)) ^ 2) 0 := hnum.div hden hden_ne
  rw [logDeriv_apply, hdiv.deriv, canonicalFactor_apply]
  field_simp [hRne, hu0]
  ring

private lemma neg_logDeriv_canonicalFactor_zero_re {R : ℝ} (hR : 0 < R) {u : ℂ}
    (hu : u ∈ ball 0 R) (hu0 : u ≠ 0) :
    (-(logDeriv (canonicalFactor R u) 0)).re = (-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2) := by
  rw [logDeriv_canonicalFactor_zero hR hu hu0]
  have h1 : (-(1 / u - conj u / (R : ℂ) ^ 2)).re = -(1 / u).re + (conj u / (R : ℂ) ^ 2).re := by
    simp only [Complex.neg_re, Complex.sub_re]
    ring
  rw [h1]
  have hinv : (1 / u).re = u.re / ‖u‖ ^ 2 := by
    rw [one_div, Complex.inv_re, Complex.normSq_eq_norm_sq]
  have hconj : (conj u / (R : ℂ) ^ 2).re = u.re / R ^ 2 := by
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.conj_re]
  rw [hinv, hconj]
  ring

private lemma norm_deriv_log_le_of_re_le {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 R)) (hh0 : h 0 = 0)
    (hre : ∀ z ∈ ball 0 R, (h z).re ≤ A) :
    ‖deriv h 0‖ ≤ 2 * A / R := by
  let w : ℂ → ℂ := fun z ↦ h z / (2 * (A : ℂ) - h z)
  have hden_ne : ∀ z ∈ ball 0 R, 2 * (A : ℂ) - h z ≠ 0 := by
    intro z hz h0
    have hre0 := congrArg Complex.re (sub_eq_zero.mp h0)
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
      Complex.ofReal_im, mul_zero, sub_zero] at hre0
    linarith [hre z hz]
  have hw_diff : DifferentiableOn ℂ w (ball 0 R) :=
    hh.div (hh.const_sub _) hden_ne
  have hw0 : w 0 = 0 := by simp [w, hh0]
  have hw_maps : Set.MapsTo w (ball 0 R) (closedBall (w 0) 1) := by
    intro z hz
    rw [hw0, Metric.mem_closedBall, dist_zero_right]
    dsimp only [w]
    rw [norm_div]
    have hnorm_le : ‖h z‖ ≤ ‖2 * (A : ℂ) - h z‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_mul, sub_zero, add_zero, zero_sub]
      nlinarith [hre z hz]
    exact div_le_one_of_le₀ hnorm_le (norm_nonneg _)
  have hschwarz : ‖deriv w 0‖ ≤ 1 / R :=
    Complex.norm_deriv_le_div_of_mapsTo_ball hw_diff hw_maps hR
  have hh_at0 : DifferentiableAt ℂ h 0 :=
    hh.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hw_deriv : HasDerivAt w (deriv h 0 / (2 * (A : ℂ))) 0 := by
    have hd1 : HasDerivAt h (deriv h 0) 0 := hh_at0.hasDerivAt
    have hd2 : HasDerivAt (fun z : ℂ ↦ 2 * (A : ℂ) - h z) (-deriv h 0) 0 := by
      have := (hasDerivAt_const (0 : ℂ) (2 * (A : ℂ))).sub hd1
      exact this.congr_deriv (by ring)
    have hdiv := hd1.div hd2 (hden_ne 0 (mem_ball_self hR))
    refine hdiv.congr_deriv ?_
    rw [hh0]
    have hA_ne : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    have h2A : (2 * (A : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hA_ne
    field_simp [h2A, hA_ne]
    ring
  rw [hw_deriv.deriv, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hA] at hschwarz
  rw [div_le_iff₀ (by positivity : 0 < 2 * A)] at hschwarz
  have heq : 1 / R * (2 * A) = 2 * A / R := by ring
  linarith

private lemma landau_neg_logDeriv_le {R B M : ℝ} (hR : 0 < R) (hM : 1 < M)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (hf0 : f 0 ≠ 0)
    (hB : ∀ z ∈ closedBall 0 R, ‖f z‖ ≤ B) (hBM : B / ‖f 0‖ ≤ M)
    (hzeros : ∀ u ∈ ball 0 R, f u = 0 → u.re ≤ 0) :
    (-(logDeriv f 0).re ≤ 2 * Real.log M / R) ∧
    (∀ u₀ ∈ ball 0 R, f u₀ = 0 →
      -(logDeriv f 0).re ≤ 2 * Real.log M / R - (-u₀.re) * (1 / ‖u₀‖ ^ 2 - 1 / R ^ 2)) := by
  have h1f : MeromorphicOn f (closedBall 0 R) := hf.meromorphicOn
  have h2f : ∀ u : closedBall (0 : ℂ) R, meromorphicOrderAt f u ≠ ⊤ := by
    have hconn : IsConnected (closedBall (0 : ℂ) R) := Metric.isConnected_closedBall hR.le
    rw [← h1f.exists_meromorphicOrderAt_ne_top_iff_forall hconn]
    refine ⟨⟨0, mem_closedBall_self hR.le⟩, ?_⟩
    have hord0 : meromorphicOrderAt f 0 = 0 :=
      (hf 0 (mem_closedBall_self hR.le)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hf0
    simp [hord0]
  obtain ⟨g, D⟩ := h1f.exists_canonicalDecomp h2f
  have hg_an : AnalyticOnNhd ℂ g (closedBall 0 R) := by
    rw [← D.meromorphicNFOn.divisor_nonneg_iff_analyticOnNhd]
    intro x
    rw [D.divisor_eq_divisor hR]
    exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.mono sphere_subset_closedBall) x
  have hfin : (MeromorphicOn.divisor f (ball 0 R)).support.Finite :=
    h1f.divisor_ball_support_finite
  let S : Finset ℂ := hfin.toFinset
  have hS_mem : ∀ u, u ∈ S ↔ u ∈ ball (0 : ℂ) R ∧ MeromorphicOn.divisor f (ball 0 R) u ≠ 0 := by
    intro u
    simp only [S, Set.Finite.mem_toFinset, Function.mem_support]
    constructor
    · intro hne
      refine ⟨?_, hne⟩
      by_contra hnot
      exact hne (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnot)
    · exact fun h ↦ h.2
  have hdiv_nonneg : ∀ u, 0 ≤ MeromorphicOn.divisor f (ball 0 R) u :=
    MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hf.mono ball_subset_closedBall)
  have hS_pos : ∀ u ∈ S, 1 ≤ MeromorphicOn.divisor f (ball 0 R) u := by
    intro u hu
    have hne := (hS_mem u).mp hu |>.2
    have hnn := hdiv_nonneg u
    omega
  have hS_zero : ∀ u ∈ S, f u = 0 := by
    intro u hu
    have ⟨huball, hne⟩ := (hS_mem u).mp hu
    by_contra hfu
    have hord0 : meromorphicOrderAt f u = 0 :=
      (hf u (ball_subset_closedBall huball)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hfu
    rw [MeromorphicOn.divisor_apply (h1f.mono_set ball_subset_closedBall) huball, hord0] at hne
    simp at hne
  have h0_not_S : (0 : ℂ) ∉ S := fun h0 ↦ hf0 (hS_zero 0 h0)
  have hS_ne0 : ∀ u ∈ S, u ≠ 0 := fun u hu h0 ↦ h0_not_S (h0 ▸ hu)
  let P : ℂ → ℂ := fun z ↦
    ∏ u ∈ S, canonicalFactor R u z ^ (-(MeromorphicOn.divisor f (ball 0 R) u))
  have hP_eq_finprod : (∏ᶠ u, canonicalFactor R u ^ (-(MeromorphicOn.divisor f (ball 0 R) u))) = P := by
    have hsub : (fun u ↦ canonicalFactor R u ^ (-(MeromorphicOn.divisor f (ball 0 R) u))).mulSupport ⊆
        (S : Set ℂ) := by
      intro u hu
      simp only [Function.mem_mulSupport, ne_eq] at hu
      simp only [Finset.mem_coe, hS_mem]
      by_contra hnot
      have hzero : MeromorphicOn.divisor f (ball 0 R) u = 0 := by
        by_cases hub : u ∈ ball (0 : ℂ) R
        · push Not at hnot
          exact hnot hub
        · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hub
      simp [hzero] at hu
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    ext z
    simp [P]
  have hD_ev : f =ᶠ[codiscreteWithin (closedBall 0 R)] fun z ↦ P z * g z := by
    filter_upwards [D.eventuallyEq] with z hz
    change f z = (∏ᶠ u, canonicalFactor R u ^ (-(MeromorphicOn.divisor f (ball 0 R) u))) z * g z at hz
    rw [hP_eq_finprod] at hz
    exact hz
  have hP_an_at : ∀ z ∈ closedBall (0 : ℂ) R, (∀ u ∈ S, z ≠ u) → AnalyticAt ℂ P z ∧ P z ≠ 0 := by
    intro z hz hzne
    have hfac_an : ∀ u ∈ S, AnalyticAt ℂ
        (fun w ↦ canonicalFactor R u w ^ (-(MeromorphicOn.divisor f (ball 0 R) u))) z := by
      intro u hu
      have hub := (hS_mem u).mp hu |>.1
      exact (analyticOnNhd_canonicalFactor R u z (hzne u hu)).zpow
        (canonicalFactor_ne_zero hub hz (hzne u hu))
    have hfac_ne : ∀ u ∈ S,
        canonicalFactor R u z ^ (-(MeromorphicOn.divisor f (ball 0 R) u)) ≠ 0 := by
      intro u hu
      have hub := (hS_mem u).mp hu |>.1
      exact zpow_ne_zero _ (canonicalFactor_ne_zero hub hz (hzne u hu))
    refine ⟨(Finset.analyticAt_prod S hfac_an).congr (Eventually.of_forall fun w ↦ ?_),
      Finset.prod_ne_zero_iff.mpr hfac_ne⟩
    simp [P]
  have hpreperf : Preperfect (closedBall (0 : ℂ) R) := by
    rw [← closure_ball (0 : ℂ) hR.ne']
    exact isOpen_ball.perfect_closure.2
  have heq_nhds : ∀ z ∈ closedBall (0 : ℂ) R, (∀ u ∈ S, z ≠ u) →
      f =ᶠ[𝓝 z] fun w ↦ P w * g w := by
    intro z hz hzne
    have hPg_an : AnalyticAt ℂ (fun w ↦ P w * g w) z :=
      (hP_an_at z hz hzne).1.mul (hg_an z hz)
    have hevNE : f =ᶠ[𝓝[≠] z] fun w ↦ P w * g w :=
      (hf z hz).meromorphicAt.eventuallyEq_nhdsNE_of_eventuallyEq_codiscreteWithin_preperfect
        hPg_an.meromorphicAt hz hpreperf hD_ev
    exact ((hf z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hPg_an.continuousAt).mp hevNE
  have hg_sphere : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ B := by
    intro z hz
    have hzne : ∀ u ∈ S, z ≠ u := by
      intro u hu hzu
      have hub := (hS_mem u).mp hu |>.1
      rw [mem_ball_zero_iff] at hub
      rw [mem_sphere_zero_iff_norm] at hz
      rw [hzu] at hz
      linarith
    have hfz : f z = P z * g z := (heq_nhds z (sphere_subset_closedBall hz) hzne).eq_of_nhds
    have hPnorm : ‖P z‖ = 1 := by
      dsimp only [P]
      rw [norm_prod]
      apply Finset.prod_eq_one
      intro u hu
      have hub := (hS_mem u).mp hu |>.1
      rw [norm_zpow, norm_canonicalFactor_eval_circle_eq_one hub hz, one_zpow]
    have hnorm : ‖g z‖ = ‖f z‖ := by
      rw [hfz, norm_mul, hPnorm, one_mul]
    rw [hnorm]
    exact hB z (sphere_subset_closedBall hz)
  have hg_ball_le : ∀ z ∈ ball (0 : ℂ) R, ‖g z‖ ≤ B := by
    intro z hz
    have hdiff : DiffContOnCl ℂ g (ball 0 R) := by
      refine ⟨fun w hw ↦ (hg_an w (ball_subset_closedBall hw)).differentiableAt.differentiableWithinAt,
        fun w hw ↦ (hg_an w (closure_ball_subset_closedBall hw)).continuousAt.continuousWithinAt⟩
    have hfr : ∀ w ∈ frontier (ball (0 : ℂ) R), ‖g w‖ ≤ B := by
      intro w hw
      exact hg_sphere w (frontier_ball_subset_sphere hw)
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdiff hfr
      (subset_closure hz)
  have hf0_eq : f =ᶠ[𝓝 0] fun w ↦ P w * g w :=
    heq_nhds 0 (mem_closedBall_self hR.le) (fun u hu h0 ↦ hS_ne0 u hu h0.symm)
  have hP0_le : ‖P 0‖ ≤ 1 := by
    dsimp only [P]
    rw [norm_prod]
    apply Finset.prod_le_one (fun _ _ ↦ norm_nonneg _)
    intro u hu
    have hub := (hS_mem u).mp hu |>.1
    have hu0 := hS_ne0 u hu
    have hnorm_cf : ‖canonicalFactor R u 0‖ = R / ‖u‖ := by
      rw [canonicalFactor_apply, mul_zero, sub_zero, zero_sub, norm_div, norm_pow,
        norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      field_simp [hR.ne', hu_pos.ne']
    have hgt1 : 1 ≤ R / ‖u‖ := by
      rw [one_le_div (norm_pos_iff.mpr hu0)]
      exact (mem_ball_zero_iff.mp hub).le
    rw [norm_zpow, hnorm_cf, zpow_neg]
    have hdiv_ge : 1 ≤ (R / ‖u‖) ^ (MeromorphicOn.divisor f (ball 0 R) u) := by
      have hm : 0 ≤ MeromorphicOn.divisor f (ball 0 R) u := hdiv_nonneg u
      lift MeromorphicOn.divisor f (ball 0 R) u to ℕ using hm with m
      rw [zpow_natCast]
      exact one_le_pow₀ hgt1
    exact inv_le_one_of_one_le₀ hdiv_ge
  have hg0_ge : ‖f 0‖ ≤ ‖g 0‖ := by
    have heq := hf0_eq.eq_of_nhds
    rw [heq, norm_mul]
    calc ‖P 0‖ * ‖g 0‖ ≤ 1 * ‖g 0‖ := mul_le_mul_of_nonneg_right hP0_le (norm_nonneg _)
      _ = ‖g 0‖ := one_mul _
  have hg0_ne0 : g 0 ≠ 0 := D.ne_zero 0 (mem_ball_self hR)
  have hlogDeriv_g_diff : DifferentiableOn ℂ (logDeriv g) (ball 0 R) := by
    intro z hz
    have hga : AnalyticAt ℂ g z := hg_an z (ball_subset_closedBall hz)
    exact (hga.deriv.differentiableAt.div hga.differentiableAt (D.ne_zero z hz)).differentiableWithinAt
  obtain ⟨h, hh0, hh_deriv⟩ := hlogDeriv_g_diff.isExactOn_ball.with_val_at 0 0
  have hh_diff : DifferentiableOn ℂ h (ball 0 R) :=
    fun z hz ↦ (hh_deriv z hz).differentiableAt.differentiableWithinAt
  have hexp_h : ∀ z ∈ ball (0 : ℂ) R, Complex.exp (h z) = g z / g 0 := by
    let φ : ℂ → ℂ := fun z ↦ g z * Complex.exp (-h z)
    have hφ_deriv : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt φ 0 z := by
      intro z hz
      have hg_d : HasDerivAt g (deriv g z) z :=
        (hg_an z (ball_subset_closedBall hz)).differentiableAt.hasDerivAt
      have he_d : HasDerivAt (fun w ↦ Complex.exp (-h w))
          (Complex.exp (-h z) * (-logDeriv g z)) z := (hh_deriv z hz).neg.cexp
      have hmul := hg_d.mul he_d
      refine hmul.congr_deriv ?_
      rw [logDeriv_apply]
      have hgz := D.ne_zero z hz
      field_simp [hgz]
      ring
    have hφ_const : ∀ z ∈ ball (0 : ℂ) R, φ z = φ 0 := by
      intro z hz
      exact (convex_ball (0 : ℂ) R).is_const_of_fderivWithin_eq_zero
        (fun w hw ↦ (hφ_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ by
          rw [fderivWithin_of_isOpen isOpen_ball hw, (hφ_deriv w hw).hasFDerivAt.fderiv]
          ext
          simp)
        hz (mem_ball_self hR)
    intro z hz
    have hcz := hφ_const z hz
    dsimp only [φ] at hcz
    rw [hh0, neg_zero, Complex.exp_zero, mul_one] at hcz
    rw [Complex.exp_neg] at hcz
    have hene : Complex.exp (h z) ≠ 0 := Complex.exp_ne_zero _
    rw [eq_div_iff hg0_ne0]
    calc Complex.exp (h z) * g 0
        = Complex.exp (h z) * (g z * (Complex.exp (h z))⁻¹) := by rw [← hcz]
      _ = g z := by field_simp [hene]
  have hh_re_le : ∀ z ∈ ball (0 : ℂ) R, (h z).re ≤ Real.log M := by
    intro z hz
    have hnorm_exp : Real.exp (h z).re ≤ M := by
      rw [← Complex.norm_exp, hexp_h z hz, norm_div]
      have h1 : ‖g z‖ / ‖g 0‖ ≤ B / ‖f 0‖ :=
        div_le_div₀ (by linarith [norm_nonneg (f 0), hB 0 (mem_closedBall_self hR.le)])
          (hg_ball_le z hz) (norm_pos_iff.mpr hf0) hg0_ge
      exact h1.trans hBM
    have hlog := Real.log_le_log (Real.exp_pos _) hnorm_exp
    rwa [Real.log_exp] at hlog
  have hA_pos : 0 < Real.log M := Real.log_pos hM
  have hderiv_h0 : deriv h 0 = logDeriv g 0 := (hh_deriv 0 (mem_ball_self hR)).deriv
  have hlogDeriv_g0_le : ‖logDeriv g 0‖ ≤ 2 * Real.log M / R := by
    rw [← hderiv_h0]
    exact norm_deriv_log_le_of_re_le hR hA_pos hh_diff hh0 hh_re_le
  have hlogDeriv_f0 : logDeriv f 0 =
      (∑ u ∈ S, (-(MeromorphicOn.divisor f (ball 0 R) u) : ℂ) * logDeriv (canonicalFactor R u) 0) +
        logDeriv g 0 := by
    have hcongr : logDeriv f 0 = logDeriv (fun w ↦ P w * g w) 0 := by
      simp only [logDeriv_apply, hf0_eq.deriv_eq, hf0_eq.eq_of_nhds]
    have hP0_an := hP_an_at 0 (mem_closedBall_self hR.le) (fun u hu h0 ↦ hS_ne0 u hu h0.symm)
    rw [hcongr, logDeriv_mul 0 hP0_an.2 hg0_ne0 hP0_an.1.differentiableAt
      (hg_an 0 (mem_closedBall_self hR.le)).differentiableAt]
    congr 1
    dsimp only [P]
    rw [logDeriv_prod]
    · apply Finset.sum_congr rfl
      intro u hu
      have hub := (hS_mem u).mp hu |>.1
      have hcf_d : DifferentiableAt ℂ (canonicalFactor R u) 0 :=
        (analyticOnNhd_canonicalFactor R u 0 (fun h ↦ hS_ne0 u hu h.symm)).differentiableAt
      rw [logDeriv_fun_zpow hcf_d]
      simp
    · intro u hu
      have hub := (hS_mem u).mp hu |>.1
      exact zpow_ne_zero _ (canonicalFactor_ne_zero hub (mem_closedBall_self hR.le)
        (fun h ↦ hS_ne0 u hu h.symm))
    · intro u hu
      have hub := (hS_mem u).mp hu |>.1
      exact ((analyticOnNhd_canonicalFactor R u 0 (fun h ↦ hS_ne0 u hu h.symm)).zpow
        (canonicalFactor_ne_zero hub (mem_closedBall_self hR.le)
          (fun h ↦ hS_ne0 u hu h.symm))).differentiableAt
  have hre_formula : -(logDeriv f 0).re = -(logDeriv g 0).re -
      ∑ u ∈ S, (MeromorphicOn.divisor f (ball 0 R) u : ℝ) *
        ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2)) := by
    have h1 := congrArg (fun z : ℂ ↦ (-z).re) hlogDeriv_f0
    simp only [Complex.neg_re, Complex.add_re, Complex.re_sum] at h1
    rw [h1]
    have hsum_eq : ∑ u ∈ S, ((-(MeromorphicOn.divisor f (ball 0 R) u) : ℂ) *
          logDeriv (canonicalFactor R u) 0).re =
        ∑ u ∈ S, (MeromorphicOn.divisor f (ball 0 R) u : ℝ) *
          ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2)) := by
      apply Finset.sum_congr rfl
      intro u hu
      have hub := (hS_mem u).mp hu |>.1
      have hu0 := hS_ne0 u hu
      have heq : (-(MeromorphicOn.divisor f (ball 0 R) u) : ℂ) * logDeriv (canonicalFactor R u) 0 =
          ((MeromorphicOn.divisor f (ball 0 R) u : ℝ) : ℂ) * (-(logDeriv (canonicalFactor R u) 0)) := by
        push_cast
        ring
      rw [heq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        neg_logDeriv_canonicalFactor_zero_re hR hub hu0]
    linarith
  have hterm_nonneg : ∀ u ∈ S, 0 ≤ (MeromorphicOn.divisor f (ball 0 R) u : ℝ) *
      ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2)) := by
    intro u hu
    have hub := (hS_mem u).mp hu |>.1
    have hu0 := hS_ne0 u hu
    have hm_nn : (0 : ℝ) ≤ (MeromorphicOn.divisor f (ball 0 R) u : ℝ) := by
      exact_mod_cast hdiv_nonneg u
    have hure_nn : 0 ≤ -u.re := by linarith [hzeros u hub (hS_zero u hu)]
    have hnorm_lt : ‖u‖ < R := mem_ball_zero_iff.mp hub
    have hinv_nn : 0 ≤ 1 / ‖u‖ ^ 2 - 1 / R ^ 2 := by
      have hsq : ‖u‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg u]
      have h1 : 1 / R ^ 2 ≤ 1 / ‖u‖ ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos (norm_pos_iff.mpr hu0)) hsq
      linarith
    positivity
  have hneg_g0_le : -(logDeriv g 0).re ≤ 2 * Real.log M / R := by
    have h1 := Complex.abs_re_le_norm (logDeriv g 0)
    linarith [neg_le_abs (logDeriv g 0).re]
  constructor
  · have hsum_nn : 0 ≤ ∑ u ∈ S, (MeromorphicOn.divisor f (ball 0 R) u : ℝ) *
        ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2)) := Finset.sum_nonneg hterm_nonneg
    linarith
  · intro u₀ hu₀ hfu₀
    have hu₀_in_S : u₀ ∈ S := by
      rw [hS_mem]
      refine ⟨hu₀, ?_⟩
      intro hdiv0
      rw [MeromorphicOn.divisor_apply (h1f.mono_set ball_subset_closedBall) hu₀] at hdiv0
      have hord_ne_top : meromorphicOrderAt f u₀ ≠ ⊤ :=
        h2f ⟨u₀, ball_subset_closedBall hu₀⟩
      have hord_eq0 : meromorphicOrderAt f u₀ = 0 := by
        cases h : meromorphicOrderAt f u₀ with
        | top => exact absurd h hord_ne_top
        | coe k =>
          rw [h] at hdiv0
          simp only [WithTop.untop₀_coe] at hdiv0
          subst hdiv0
          rfl
      have hne0 := (hf u₀ (ball_subset_closedBall hu₀)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp
        hord_eq0
      exact hne0 hfu₀
    have hsingle_le : (MeromorphicOn.divisor f (ball 0 R) u₀ : ℝ) *
          ((-u₀.re) * (1 / ‖u₀‖ ^ 2 - 1 / R ^ 2)) ≤
        ∑ u ∈ S, (MeromorphicOn.divisor f (ball 0 R) u : ℝ) *
          ((-u.re) * (1 / ‖u‖ ^ 2 - 1 / R ^ 2)) :=
      Finset.single_le_sum hterm_nonneg hu₀_in_S
    have hm1 : (1 : ℝ) ≤ (MeromorphicOn.divisor f (ball 0 R) u₀ : ℝ) := by
      exact_mod_cast hS_pos u₀ hu₀_in_S
    have hu₀0 := hS_ne0 u₀ hu₀_in_S
    have hfac_nn : 0 ≤ (-u₀.re) * (1 / ‖u₀‖ ^ 2 - 1 / R ^ 2) := by
      have hure_nn : 0 ≤ -u₀.re := by linarith [hzeros u₀ hu₀ hfu₀]
      have hsq : ‖u₀‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg u₀, mem_ball_zero_iff.mp hu₀]
      have h1 : 1 / R ^ 2 ≤ 1 / ‖u₀‖ ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos (norm_pos_iff.mpr hu₀0)) hsq
      exact mul_nonneg hure_nn (by linarith)
    have hge1 : (-u₀.re) * (1 / ‖u₀‖ ^ 2 - 1 / R ^ 2) ≤
        (MeromorphicOn.divisor f (ball 0 R) u₀ : ℝ) *
          ((-u₀.re) * (1 / ‖u₀‖ ^ 2 - 1 / R ^ 2)) := by
      calc (-u₀.re) * (1 / ‖u₀‖ ^ 2 - 1 / R ^ 2)
          = 1 * ((-u₀.re) * (1 / ‖u₀‖ ^ 2 - 1 / R ^ 2)) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right hm1 hfac_nn
    linarith




/-! ### Block 2: Abel Summation -/

lemma norm_sum_Ico_mul_le {a b : ℕ} (hab_le : a ≤ b) {w : ℕ → ℝ} {z : ℕ → ℂ} {B : ℝ}
    (hB : 0 ≤ B)
    (hw_nn : ∀ n, a ≤ n → n ≤ b → 0 ≤ w n)
    (hw_anti : ∀ n, a ≤ n → n < b → w (n + 1) ≤ w n)
    (hS : ∀ k, a ≤ k → k ≤ b → ‖∑ j ∈ Finset.Ico a k, z j‖ ≤ B) :
    ‖∑ n ∈ Finset.Ico a b, ((w n : ℝ) : ℂ) * z n‖ ≤ w a * B := by
  by_cases hab : a < b
  · let S : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.Ico a k, z j
    have hstep : ∀ m, a ≤ m →
        ∑ n ∈ Finset.Ico a m, ((w n : ℝ) : ℂ) * z n =
          ((w m : ℝ) : ℂ) * S m +
            ∑ n ∈ Finset.Ico a m, (((w n - w (n + 1) : ℝ) : ℂ) * S (n + 1)) := by
      intro m ham
      induction m, ham using Nat.le_induction with
      | base => simp [S]
      | succ k hak ih =>
        rw [Finset.sum_Ico_succ_top hak, Finset.sum_Ico_succ_top hak, ih]
        have hSk : S (k + 1) = S k + z k := Finset.sum_Ico_succ_top hak z
        rw [hSk]
        push_cast
        ring
    rw [hstep b hab.le]
    have hnorm1 : ‖((w b : ℝ) : ℂ) * S b‖ ≤ w b * B := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn b hab.le (le_refl b))]
      exact mul_le_mul_of_nonneg_left (hS b hab.le (le_refl b)) (hw_nn b hab.le (le_refl b))
    have hnorm2 : ‖∑ n ∈ Finset.Ico a b, (((w n - w (n + 1) : ℝ) : ℂ) * S (n + 1))‖ ≤
        (w a - w b) * B := by
      calc ‖∑ n ∈ Finset.Ico a b, (((w n - w (n + 1) : ℝ) : ℂ) * S (n + 1))‖
          ≤ ∑ n ∈ Finset.Ico a b, ‖(((w n - w (n + 1) : ℝ) : ℂ) * S (n + 1))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico a b, (w n - w (n + 1)) * B := by
            apply Finset.sum_le_sum
            intro n hn
            rw [Finset.mem_Ico] at hn
            have hdiff : 0 ≤ w n - w (n + 1) := sub_nonneg.mpr (hw_anti n hn.1 hn.2)
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff]
            exact mul_le_mul_of_nonneg_left (hS (n + 1) (by omega) (by omega)) hdiff
        _ = (∑ n ∈ Finset.Ico a b, (w n - w (n + 1))) * B := (Finset.sum_mul _ _ _).symm
        _ = (w a - w b) * B := by
            congr 1
            have htele : ∀ m, a ≤ m → ∑ n ∈ Finset.Ico a m, (w n - w (n + 1)) = w a - w m := by
              intro m ham
              induction m, ham using Nat.le_induction with
              | base => simp
              | succ k hak ih =>
                rw [Finset.sum_Ico_succ_top hak, ih]
                ring
            exact htele b hab.le
    calc ‖((w b : ℝ) : ℂ) * S b +
            ∑ n ∈ Finset.Ico a b, (((w n - w (n + 1) : ℝ) : ℂ) * S (n + 1))‖
        ≤ ‖((w b : ℝ) : ℂ) * S b‖ +
            ‖∑ n ∈ Finset.Ico a b, (((w n - w (n + 1) : ℝ) : ℂ) * S (n + 1))‖ :=
          norm_add_le _ _
      _ ≤ w b * B + (w a - w b) * B := add_le_add hnorm1 hnorm2
      _ = w a * B := by ring
  · have hle : b ≤ a := not_lt.mp hab
    rw [Finset.Ico_eq_empty (not_lt.mpr hle), Finset.sum_empty, norm_zero]
    exact mul_nonneg (hw_nn a (le_refl a) hab_le) hB

/-! ### Block 3: Kusmin-Landau Exponential Sum Lemma -/

noncomputable def eC (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  dsimp only [eC]
  exact Complex.norm_exp_ofReal_mul_I _

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  dsimp only [eC]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_sub (x y : ℝ) : eC (x - y) = eC x * (starRingEnd ℂ) (eC y) := by
  dsimp only [eC]
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  push_cast
  ring

noncomputable def uKL (θ : ℝ) : ℂ :=
  (1 / 2 : ℂ) + ((Real.cos (Real.pi * θ) / (2 * Real.sin (Real.pi * θ)) : ℝ) : ℂ) * Complex.I

lemma uKL_mul_one_sub_eC {θ : ℝ} (hsin : Real.sin (Real.pi * θ) ≠ 0) :
    uKL θ * (1 - eC θ) = 1 := by
  dsimp only [uKL, eC]
  rw [Complex.exp_mul_I]
  have hcos : Complex.cos ((2 * Real.pi * θ : ℝ) : ℂ) =
      ((1 - 2 * (Real.sin (Real.pi * θ)) ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cos, show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring,
      Real.cos_two_mul]
    congr 1
    linarith [Real.cos_sq_add_sin_sq (Real.pi * θ)]
  have hsin2 : Complex.sin ((2 * Real.pi * θ : ℝ) : ℂ) =
      ((2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sin, show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring,
      Real.sin_two_mul]
  rw [hcos, hsin2]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, Complex.sub_re, Complex.sub_im, Complex.one_im, Complex.mul_im,
      zero_add, Complex.add_im, Complex.div_ofNat_im, zero_div]
    have hpy : Real.cos (Real.pi * θ) ^ 2 + Real.sin (Real.pi * θ) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    field_simp [hsin]
    linear_combination 2 * Real.sin (Real.pi * θ) * hpy
  · simp only [Complex.mul_im, Complex.add_re, Complex.div_ofNat_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero, Complex.sub_re, Complex.sub_im, Complex.one_im, Complex.mul_re,
      zero_add, Complex.add_im, Complex.div_ofNat_im, zero_div]
    field_simp [hsin]
    ring

lemma norm_uKL_le {θ lam : ℝ} (hlam0 : 0 < lam) (hlam_le : lam ≤ 1 / 2)
    (hθ1 : lam ≤ θ) (hθ2 : θ ≤ 1 - lam) :
    ‖uKL θ‖ ≤ 1 / (2 * Real.sin (Real.pi * lam)) := by
  have hsin_lam : 0 < Real.sin (Real.pi * lam) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsin_ge : Real.sin (Real.pi * lam) ≤ Real.sin (Real.pi * θ) := by
    by_cases hhalf : θ ≤ 1 / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    · have hgt : 1 / 2 < θ := not_le.mp hhalf
      rw [← Real.sin_pi_sub (Real.pi * θ)]
      have harg : Real.pi - Real.pi * θ = Real.pi * (1 - θ) := by ring
      rw [harg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos])
        (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin (Real.pi * θ) := hsin_lam.trans_le hsin_ge
  have hsq : ‖uKL θ‖ ^ 2 = (1 / (2 * Real.sin (Real.pi * θ))) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp only [uKL]
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul,
      sub_zero, add_zero, Complex.add_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
      Complex.mul_im, mul_one, zero_add]
    have hpy : Real.cos (Real.pi * θ) ^ 2 + Real.sin (Real.pi * θ) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq _
    field_simp [hsin_pos.ne']
    nlinarith [hpy]
  have hnorm_eq : ‖uKL θ‖ = 1 / (2 * Real.sin (Real.pi * θ)) := by
    have h1 : 0 ≤ ‖uKL θ‖ := norm_nonneg _
    have h2 : 0 ≤ 1 / (2 * Real.sin (Real.pi * θ)) := by positivity
    nlinarith [hsq]
  rw [hnorm_eq]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma cot_half_anti {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (h12 : θ₁ ≤ θ₂) (h2 : θ₂ < 1) :
    Real.cos (Real.pi * θ₂) / (2 * Real.sin (Real.pi * θ₂)) ≤
      Real.cos (Real.pi * θ₁) / (2 * Real.sin (Real.pi * θ₁)) := by
  have hs1 : 0 < Real.sin (Real.pi * θ₁) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h1) (by nlinarith [Real.pi_pos])
  have hs2 : 0 < Real.sin (Real.pi * θ₂) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (by linarith)) (by nlinarith [Real.pi_pos])
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hsub : Real.cos (Real.pi * θ₁) * Real.sin (Real.pi * θ₂) -
      Real.cos (Real.pi * θ₂) * Real.sin (Real.pi * θ₁) =
      Real.sin (Real.pi * (θ₂ - θ₁)) := by
    rw [show Real.pi * (θ₂ - θ₁) = Real.pi * θ₂ - Real.pi * θ₁ by ring, Real.sin_sub]
    ring
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (θ₂ - θ₁)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  linarith

lemma kusmin_landau {f : ℕ → ℝ} {a b : ℕ} {lam : ℝ}
    (hlam0 : 0 < lam) (hlam_le : lam ≤ 1 / 2)
    (hrange : ∀ n, a ≤ n → n < b → lam ≤ f (n + 1) - f n ∧ f (n + 1) - f n ≤ 1 - lam)
    (hanti : ∀ n, a ≤ n → n + 1 < b → f (n + 2) - f (n + 1) ≤ f (n + 1) - f n) :
    ‖∑ n ∈ Finset.Ico a b, eC (f n)‖ ≤ 1 / lam := by
  by_cases hab : a < b
  · let d : ℕ → ℝ := fun n ↦ f (n + 1) - f n
    let c : ℕ → ℝ := fun n ↦ Real.cos (Real.pi * d n) / (2 * Real.sin (Real.pi * d n))
    have hsin_pos : ∀ n, a ≤ n → n < b → 0 < Real.sin (Real.pi * d n) := by
      intro n h1 h2
      have hr := hrange n h1 h2
      exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have hterm : ∀ n, a ≤ n → n < b → eC (f n) = uKL (d n) * (eC (f n) - eC (f (n + 1))) := by
      intro n h1 h2
      have hfn1 : f (n + 1) = f n + d n := by dsimp only [d]; ring
      rw [hfn1, eC_add]
      have hfac : eC (f n) - eC (f n) * eC (d n) = eC (f n) * (1 - eC (d n)) := by ring
      rw [hfac, ← mul_assoc, mul_comm (uKL (d n)), mul_assoc,
        uKL_mul_one_sub_eC (hsin_pos n h1 h2).ne', mul_one]
    have hsum_eq : ∑ n ∈ Finset.Ico a b, eC (f n) =
        uKL (d a) * eC (f a) - uKL (d (b - 1)) * eC (f b) +
          ∑ n ∈ Finset.Ico a (b - 1), (uKL (d (n + 1)) - uKL (d n)) * eC (f (n + 1)) := by
      have hcongr : ∑ n ∈ Finset.Ico a b, eC (f n) =
          ∑ n ∈ Finset.Ico a b, uKL (d n) * (eC (f n) - eC (f (n + 1))) := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.mem_Ico] at hn
        exact hterm n hn.1 hn.2
      rw [hcongr]
      have hind : ∀ m, a < m →
          ∑ n ∈ Finset.Ico a m, uKL (d n) * (eC (f n) - eC (f (n + 1))) =
            uKL (d a) * eC (f a) - uKL (d (m - 1)) * eC (f m) +
              ∑ n ∈ Finset.Ico a (m - 1), (uKL (d (n + 1)) - uKL (d n)) * eC (f (n + 1)) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          have hsub : a + 1 - 1 = a := Nat.add_sub_cancel a 1
          rw [hsub, Finset.Ico_self, Finset.sum_empty, add_zero]
          rw [Finset.sum_Ico_succ_top (le_refl a), Finset.Ico_self, Finset.sum_empty, zero_add]
          ring
        | succ k hak ih =>
          have hka : a ≤ k := Nat.le_of_lt hak
          rw [Finset.sum_Ico_succ_top hka, ih]
          have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
          have hsub2 : k - 1 + 1 = k := Nat.sub_add_cancel (by omega)
          rw [hsub]
          have hsplit : ∑ n ∈ Finset.Ico a k, (uKL (d (n + 1)) - uKL (d n)) * eC (f (n + 1)) =
              (∑ n ∈ Finset.Ico a (k - 1), (uKL (d (n + 1)) - uKL (d n)) * eC (f (n + 1))) +
                (uKL (d k) - uKL (d (k - 1))) * eC (f k) := by
            conv_lhs => rw [← hsub2]
            rw [Finset.sum_Ico_succ_top (by omega), hsub2]
          rw [hsplit]
          ring
      exact hind b hab
    rw [hsum_eq]
    have hsin_lam : 0 < Real.sin (Real.pi * lam) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hu_a : ‖uKL (d a) * eC (f a)‖ ≤ 1 / (2 * Real.sin (Real.pi * lam)) := by
      rw [norm_mul, norm_eC, mul_one]
      have hr := hrange a (le_refl a) hab
      exact norm_uKL_le hlam0 hlam_le hr.1 hr.2
    have hu_b : ‖uKL (d (b - 1)) * eC (f b)‖ ≤ 1 / (2 * Real.sin (Real.pi * lam)) := by
      rw [norm_mul, norm_eC, mul_one]
      have hr := hrange (b - 1) (by omega) (by omega)
      exact norm_uKL_le hlam0 hlam_le hr.1 hr.2
    have hc_mono : ∀ n, a ≤ n → n < b - 1 → c n ≤ c (n + 1) := by
      intro n h1 h2
      have hr1 := hrange n h1 (by omega)
      have hr2 := hrange (n + 1) (by omega) (by omega)
      exact cot_half_anti (by linarith [hr2.1]) (hanti n h1 (by omega)) (by linarith [hr1.2])
    have hsum_diff : ‖∑ n ∈ Finset.Ico a (b - 1), (uKL (d (n + 1)) - uKL (d n)) * eC (f (n + 1))‖ ≤
        c (b - 1) - c a := by
      calc ‖∑ n ∈ Finset.Ico a (b - 1), (uKL (d (n + 1)) - uKL (d n)) * eC (f (n + 1))‖
          ≤ ∑ n ∈ Finset.Ico a (b - 1), ‖(uKL (d (n + 1)) - uKL (d n)) * eC (f (n + 1))‖ :=
            norm_sum_le _ _
        _ = ∑ n ∈ Finset.Ico a (b - 1), (c (n + 1) - c n) := by
            apply Finset.sum_congr rfl
            intro n hn
            rw [Finset.mem_Ico] at hn
            rw [norm_mul, norm_eC, mul_one]
            have hsub_eq : uKL (d (n + 1)) - uKL (d n) =
                ((c (n + 1) - c n : ℝ) : ℂ) * Complex.I := by
              dsimp only [uKL, c]
              push_cast
              ring
            rw [hsub_eq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hc_mono n hn.1 hn.2))]
        _ = c (b - 1) - c a := by
            have htele : ∀ m, a ≤ m → ∑ n ∈ Finset.Ico a m, (c (n + 1) - c n) = c m - c a := by
              intro m ham
              induction m, ham using Nat.le_induction with
              | base => simp
              | succ k hak ih =>
                rw [Finset.sum_Ico_succ_top hak, ih]
                ring
            exact htele (b - 1) (by omega)
    have hc_hi : c (b - 1) ≤ 1 / (2 * Real.sin (Real.pi * lam)) := by
      have hr := hrange (b - 1) (by omega) (by omega)
      have hle := cot_half_anti hlam0 hr.1 (by linarith [hr.2])
      have hcos_le : Real.cos (Real.pi * lam) ≤ 1 := Real.cos_le_one _
      have hdiv : Real.cos (Real.pi * lam) / (2 * Real.sin (Real.pi * lam)) ≤
          1 / (2 * Real.sin (Real.pi * lam)) :=
        div_le_div_of_nonneg_right hcos_le (by positivity)
      exact hle.trans hdiv
    have hc_lo : -(1 / (2 * Real.sin (Real.pi * lam))) ≤ c a := by
      have hr := hrange a (le_refl a) hab
      have hle := cot_half_anti (by linarith [hr.1]) hr.2 (by linarith)
      have hsin_eq : Real.sin (Real.pi * (1 - lam)) = Real.sin (Real.pi * lam) := by
        rw [show Real.pi * (1 - lam) = Real.pi - Real.pi * lam by ring, Real.sin_pi_sub]
      have hcos_eq : Real.cos (Real.pi * (1 - lam)) = -Real.cos (Real.pi * lam) := by
        rw [show Real.pi * (1 - lam) = Real.pi - Real.pi * lam by ring, Real.cos_pi_sub]
      rw [hsin_eq, hcos_eq] at hle
      have hcos_le : Real.cos (Real.pi * lam) ≤ 1 := Real.cos_le_one _
      have hdiv : -(1 / (2 * Real.sin (Real.pi * lam))) ≤
          -Real.cos (Real.pi * lam) / (2 * Real.sin (Real.pi * lam)) := by
        rw [neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right hcos_le (by positivity))
      exact hdiv.trans hle
    have htri : ‖uKL (d a) * eC (f a) - uKL (d (b - 1)) * eC (f b) +
        ∑ n ∈ Finset.Ico a (b - 1), (uKL (d (n + 1)) - uKL (d n)) * eC (f (n + 1))‖ ≤
        2 / Real.sin (Real.pi * lam) := by
      have h1 := norm_add_le (uKL (d a) * eC (f a) - uKL (d (b - 1)) * eC (f b))
        (∑ n ∈ Finset.Ico a (b - 1), (uKL (d (n + 1)) - uKL (d n)) * eC (f (n + 1)))
      have h2 := norm_sub_le (uKL (d a) * eC (f a)) (uKL (d (b - 1)) * eC (f b))
      have halg : 1 / (2 * Real.sin (Real.pi * lam)) + 1 / (2 * Real.sin (Real.pi * lam)) +
          (1 / (2 * Real.sin (Real.pi * lam)) - -(1 / (2 * Real.sin (Real.pi * lam)))) =
          2 / Real.sin (Real.pi * lam) := by
        field_simp [hsin_lam.ne']
        ring
      linarith
    have hsin_ge_2lam : 2 * lam ≤ Real.sin (Real.pi * lam) := by
      have h := Real.mul_le_sin (by nlinarith [Real.pi_pos] : 0 ≤ Real.pi * lam)
        (by nlinarith [Real.pi_pos] : Real.pi * lam ≤ Real.pi / 2)
      have heq : 2 / Real.pi * (Real.pi * lam) = 2 * lam := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hfinal : 2 / Real.sin (Real.pi * lam) ≤ 1 / lam := by
      rw [div_le_div_iff₀ hsin_lam hlam0]
      linarith
    exact htri.trans hfinal
  · rw [Finset.Ico_eq_empty hab, Finset.sum_empty, norm_zero]
    positivity


/-! ### Block 4a: One-step Weyl / van der Corput Lemma -/

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have h0 : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have h1 : ∀ i, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i
      have hsq : ∀ j, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j ↦ by ring
      simp_rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have h2s : ∑ i ∈ s, 2 * f i = 2 * ∑ i ∈ s, f i := (Finset.mul_sum _ _ _).symm
    rw [h2s]
    ring
  linarith

private lemma norm_sq_sum_eq_double_sum {ι : Type*} (s : Finset ι) (v : ι → ℂ) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (v i * (starRingEnd ℂ) (v j)).re := by
  have h1 : ((‖∑ i ∈ s, v i‖ ^ 2 : ℝ) : ℂ) =
      (∑ i ∈ s, v i) * (starRingEnd ℂ) (∑ i ∈ s, v i) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have h2 := congrArg Complex.re h1
  rw [Complex.ofReal_re, map_sum, Finset.sum_mul] at h2
  simp_rw [Finset.mul_sum] at h2
  rw [Complex.re_sum] at h2
  rw [h2]
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.re_sum]

lemma weyl_step {z : ℕ → ℂ} (hz : ∀ n, ‖z n‖ ≤ 1) {a b N H : ℕ}
    (hba : b - a ≤ N) (hH1 : 1 ≤ H) (hHN : H ≤ N) :
    ‖∑ n ∈ Finset.Ico a b, z n‖ ^ 2 ≤
      2 * (N : ℝ) ^ 2 / (H : ℝ) +
        (4 * (N : ℝ) / (H : ℝ)) *
          ∑ d ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b - d), z (n + d) * (starRingEnd ℂ) (z n)‖ := by
  let u : ℕ → ℕ → ℂ := fun m h ↦ if a + h ≤ m ∧ m < b + h then z (m - h) else 0
  have hshift : ∀ h ∈ Finset.range H,
      ∑ m ∈ Finset.Ico a (b + H), u m h = ∑ n ∈ Finset.Ico a b, z n := by
    intro h hh
    rw [Finset.mem_range] at hh
    have hsub : Finset.Ico (a + h) (b + h) ⊆ Finset.Ico a (b + H) := by
      intro m hm
      rw [Finset.mem_Ico] at hm ⊢
      omega
    rw [← Finset.sum_subset hsub]
    · have hcongr : ∑ m ∈ Finset.Ico (a + h) (b + h), u m h =
          ∑ m ∈ Finset.Ico (a + h) (b + h), z (m - h) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_Ico] at hm
        simp [u, hm.1, hm.2]
      rw [hcongr]
      refine Finset.sum_nbij' (fun m ↦ m - h) (fun n ↦ n + h) ?_ ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
      · intro n hn; rw [Finset.mem_Ico] at hn ⊢; omega
      · intro m hm; rw [Finset.mem_Ico] at hm; omega
      · intro n _; omega
      · intro _ _; rfl
    · intro m _ hm
      rw [Finset.mem_Ico] at hm
      simp [u, hm]
  have hHmul : (H : ℂ) * ∑ n ∈ Finset.Ico a b, z n =
      ∑ m ∈ Finset.Ico a (b + H), ∑ h ∈ Finset.range H, u m h := by
    rw [Finset.sum_comm]
    have h1 : ∑ h ∈ Finset.range H, ∑ m ∈ Finset.Ico a (b + H), u m h =
        ∑ _h ∈ Finset.range H, ∑ n ∈ Finset.Ico a b, z n :=
      Finset.sum_congr rfl hshift
    rw [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hCS : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ico a b, z n‖ ^ 2 ≤
      ((Finset.Ico a (b + H)).card : ℝ) *
        ∑ m ∈ Finset.Ico a (b + H), ‖∑ h ∈ Finset.range H, u m h‖ ^ 2 := by
    have hnorm_eq : (H : ℝ) * ‖∑ n ∈ Finset.Ico a b, z n‖ =
        ‖∑ m ∈ Finset.Ico a (b + H), ∑ h ∈ Finset.range H, u m h‖ := by
      rw [← hHmul, norm_mul, Complex.norm_natCast]
    have htri : ‖∑ m ∈ Finset.Ico a (b + H), ∑ h ∈ Finset.range H, u m h‖ ≤
        ∑ m ∈ Finset.Ico a (b + H), ‖∑ h ∈ Finset.range H, u m h‖ :=
      norm_sum_le _ _
    have hsq1 : ((H : ℝ) * ‖∑ n ∈ Finset.Ico a b, z n‖) ^ 2 ≤
        (∑ m ∈ Finset.Ico a (b + H), ‖∑ h ∈ Finset.range H, u m h‖) ^ 2 := by
      rw [hnorm_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 := sq_sum_le_card_mul_sum_sq' (s := Finset.Ico a (b + H))
      (f := fun m ↦ ‖∑ h ∈ Finset.range H, u m h‖)
    have hlhs : ((H : ℝ) * ‖∑ n ∈ Finset.Ico a b, z n‖) ^ 2 =
        (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ico a b, z n‖ ^ 2 := by ring
    linarith
  have hcard : ((Finset.Ico a (b + H)).card : ℝ) ≤ 2 * (N : ℝ) := by
    rw [Nat.card_Ico]
    have : b + H - a ≤ 2 * N := by omega
    exact_mod_cast this
  -- Expand inner sum of squares
  have hexpand : ∑ m ∈ Finset.Ico a (b + H), ‖∑ h ∈ Finset.range H, u m h‖ ^ 2 =
      ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
        (∑ m ∈ Finset.Ico a (b + H), u m h₁ * (starRingEnd ℂ) (u m h₂)).re := by
    simp_rw [norm_sq_sum_eq_double_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h₂ _
    rw [Complex.re_sum]
  -- Evaluate each pair (h₁, h₂)
  have hdiag : ∀ h₁ ∈ Finset.range H,
      (∑ m ∈ Finset.Ico a (b + H), u m h₁ * (starRingEnd ℂ) (u m h₁)).re ≤ (N : ℝ) := by
    intro h₁ hh₁
    rw [Finset.mem_range] at hh₁
    have hsub : Finset.Ico (a + h₁) (b + h₁) ⊆ Finset.Ico a (b + H) := by
      intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
    have hsum_eq : ∑ m ∈ Finset.Ico a (b + H), u m h₁ * (starRingEnd ℂ) (u m h₁) =
        ∑ m ∈ Finset.Ico (a + h₁) (b + h₁), u m h₁ * (starRingEnd ℂ) (u m h₁) := by
      symm
      apply Finset.sum_subset hsub
      intro m _ hm
      rw [Finset.mem_Ico] at hm
      simp [u, hm]
    rw [hsum_eq, Complex.re_sum]
    calc ∑ m ∈ Finset.Ico (a + h₁) (b + h₁), (u m h₁ * (starRingEnd ℂ) (u m h₁)).re
        ≤ ∑ _m ∈ Finset.Ico (a + h₁) (b + h₁), (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro m hm
          rw [Finset.mem_Ico] at hm
          simp only [u, hm.1, hm.2, and_self, ↓reduceIte]
          rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
          have h1 := hz (m - h₁)
          nlinarith [norm_nonneg (z (m - h₁))]
      _ = ((Finset.Ico (a + h₁) (b + h₁)).card : ℝ) := by simp
      _ ≤ (N : ℝ) := by
          rw [Nat.card_Ico]
          have : b + h₁ - (a + h₁) ≤ N := by omega
          exact_mod_cast this
  have hoff_lt : ∀ h₁ ∈ Finset.range H, ∀ h₂ ∈ Finset.range H, h₁ < h₂ →
      ∑ m ∈ Finset.Ico a (b + H), u m h₁ * (starRingEnd ℂ) (u m h₂) =
        ∑ n ∈ Finset.Ico a (b - (h₂ - h₁)), z (n + (h₂ - h₁)) * (starRingEnd ℂ) (z n) := by
    intro h₁ hh₁ h₂ hh₂ hlt
    rw [Finset.mem_range] at hh₁ hh₂
    have hsub : Finset.Ico (a + h₂) (b + h₁) ⊆ Finset.Ico a (b + H) := by
      intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
    rw [← Finset.sum_subset hsub]
    · have hcongr : ∑ m ∈ Finset.Ico (a + h₂) (b + h₁), u m h₁ * (starRingEnd ℂ) (u m h₂) =
          ∑ m ∈ Finset.Ico (a + h₂) (b + h₁), z (m - h₁) * (starRingEnd ℂ) (z (m - h₂)) := by
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_Ico] at hm
        have h1 : a + h₁ ≤ m ∧ m < b + h₁ := by omega
        have h2 : a + h₂ ≤ m ∧ m < b + h₂ := by omega
        simp [u, h1, h2]
      rw [hcongr]
      refine Finset.sum_nbij' (fun m ↦ m - h₂) (fun n ↦ n + h₂) ?_ ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
      · intro n hn; rw [Finset.mem_Ico] at hn ⊢; omega
      · intro m hm; rw [Finset.mem_Ico] at hm; omega
      · intro n _; omega
      · intro m hm
        rw [Finset.mem_Ico] at hm
        have hidx : m - h₁ = m - h₂ + (h₂ - h₁) := by omega
        rw [hidx]
    · intro m _ hm
      rw [Finset.mem_Ico] at hm
      by_cases h1 : a + h₁ ≤ m ∧ m < b + h₁
      · have h2 : ¬ (a + h₂ ≤ m ∧ m < b + h₂) := by omega
        simp [u, h1, h2]
      · simp [u, h1]
  let T : ℝ := ∑ d ∈ Finset.Ico 1 H,
    ‖∑ n ∈ Finset.Ico a (b - d), z (n + d) * (starRingEnd ℂ) (z n)‖
  have hrow : ∀ h₁ ∈ Finset.range H,
      ∑ h₂ ∈ Finset.range H,
        (∑ m ∈ Finset.Ico a (b + H), u m h₁ * (starRingEnd ℂ) (u m h₂)).re ≤
      (N : ℝ) + 2 * T := by
    intro h₁ hh₁
    have hsplit : Finset.range H =
        insert h₁ (Finset.Ico (h₁ + 1) H ∪ Finset.range h₁) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ico]
      rw [Finset.mem_range] at hh₁
      omega
    have hdisj1 : h₁ ∉ Finset.Ico (h₁ + 1) H ∪ Finset.range h₁ := by
      simp [Finset.mem_union, Finset.mem_Ico, Finset.mem_range]
    have hdisj2 : Disjoint (Finset.Ico (h₁ + 1) H) (Finset.range h₁) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Ico] at hx1
      rw [Finset.mem_range] at hx2
      omega
    rw [hsplit, Finset.sum_insert hdisj1, Finset.sum_union hdisj2]
    have hgt_sum : ∑ h₂ ∈ Finset.Ico (h₁ + 1) H,
        (∑ m ∈ Finset.Ico a (b + H), u m h₁ * (starRingEnd ℂ) (u m h₂)).re ≤ T := by
      calc ∑ h₂ ∈ Finset.Ico (h₁ + 1) H,
            (∑ m ∈ Finset.Ico a (b + H), u m h₁ * (starRingEnd ℂ) (u m h₂)).re
          ≤ ∑ h₂ ∈ Finset.Ico (h₁ + 1) H,
              ‖∑ n ∈ Finset.Ico a (b - (h₂ - h₁)), z (n + (h₂ - h₁)) * (starRingEnd ℂ) (z n)‖ := by
            apply Finset.sum_le_sum
            intro h₂ hh₂
            rw [Finset.mem_Ico] at hh₂
            rw [hoff_lt h₁ hh₁ h₂ (Finset.mem_range.mpr hh₂.2) (by omega)]
            exact Complex.re_le_norm _
        _ = ∑ d ∈ Finset.Ico 1 (H - h₁),
              ‖∑ n ∈ Finset.Ico a (b - d), z (n + d) * (starRingEnd ℂ) (z n)‖ := by
            refine Finset.sum_nbij' (fun h₂ ↦ h₂ - h₁) (fun d ↦ d + h₁) ?_ ?_ ?_ ?_ ?_
            · intro h₂ hh₂; rw [Finset.mem_Ico] at hh₂ ⊢; omega
            · intro d hd; rw [Finset.mem_Ico] at hd ⊢; omega
            · intro h₂ hh₂; rw [Finset.mem_Ico] at hh₂; omega
            · intro d _; omega
            · intro _ _; rfl
        _ ≤ T := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro d hd; rw [Finset.mem_Ico] at hd ⊢; omega
            · intro _ _ _; exact norm_nonneg _
    have hlt_sum : ∑ h₂ ∈ Finset.range h₁,
        (∑ m ∈ Finset.Ico a (b + H), u m h₁ * (starRingEnd ℂ) (u m h₂)).re ≤ T := by
      calc ∑ h₂ ∈ Finset.range h₁,
            (∑ m ∈ Finset.Ico a (b + H), u m h₁ * (starRingEnd ℂ) (u m h₂)).re
          ≤ ∑ h₂ ∈ Finset.range h₁,
              ‖∑ n ∈ Finset.Ico a (b - (h₁ - h₂)), z (n + (h₁ - h₂)) * (starRingEnd ℂ) (z n)‖ := by
            apply Finset.sum_le_sum
            intro h₂ hh₂
            rw [Finset.mem_range] at hh₂
            have hconj : (∑ m ∈ Finset.Ico a (b + H), u m h₁ * (starRingEnd ℂ) (u m h₂)).re =
                (∑ m ∈ Finset.Ico a (b + H), u m h₂ * (starRingEnd ℂ) (u m h₁)).re := by
              rw [← Complex.conj_re, map_sum]
              congr 1
              apply Finset.sum_congr rfl
              intro m _
              simp [map_mul, mul_comm]
            rw [hconj, hoff_lt h₂ (Finset.mem_range.mpr (by rw [Finset.mem_range] at hh₁; omega))
              h₁ hh₁ hh₂]
            exact Complex.re_le_norm _
        _ = ∑ d ∈ Finset.Ico 1 (h₁ + 1),
              ‖∑ n ∈ Finset.Ico a (b - d), z (n + d) * (starRingEnd ℂ) (z n)‖ := by
            refine Finset.sum_nbij' (fun h₂ ↦ h₁ - h₂) (fun d ↦ h₁ - d) ?_ ?_ ?_ ?_ ?_
            · intro h₂ hh₂; rw [Finset.mem_range] at hh₂; rw [Finset.mem_Ico]; omega
            · intro d hd; rw [Finset.mem_Ico] at hd; rw [Finset.mem_range]; omega
            · intro h₂ hh₂; rw [Finset.mem_range] at hh₂; omega
            · intro d hd; rw [Finset.mem_Ico] at hd; omega
            · intro _ _; rfl
        _ ≤ T := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro d hd; rw [Finset.mem_Ico] at hd ⊢; rw [Finset.mem_range] at hh₁; omega
            · intro _ _ _; exact norm_nonneg _
    linarith [hdiag h₁ hh₁]
  have hsum_bound : ∑ m ∈ Finset.Ico a (b + H), ‖∑ h ∈ Finset.range H, u m h‖ ^ 2 ≤
      (H : ℝ) * ((N : ℝ) + 2 * T) := by
    rw [hexpand]
    calc ∑ h₁ ∈ Finset.range H, ∑ h₂ ∈ Finset.range H,
            (∑ m ∈ Finset.Ico a (b + H), u m h₁ * (starRingEnd ℂ) (u m h₂)).re
        ≤ ∑ _h₁ ∈ Finset.range H, ((N : ℝ) + 2 * T) := Finset.sum_le_sum hrow
      _ = (H : ℝ) * ((N : ℝ) + 2 * T) := by simp; ring
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.Ico a (b + H), ‖∑ h ∈ Finset.range H, u m h‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
  have hcomb : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ico a b, z n‖ ^ 2 ≤
      (2 * (N : ℝ)) * ((H : ℝ) * ((N : ℝ) + 2 * T)) := by
    calc (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Ico a b, z n‖ ^ 2
        ≤ ((Finset.Ico a (b + H)).card : ℝ) *
            ∑ m ∈ Finset.Ico a (b + H), ‖∑ h ∈ Finset.range H, u m h‖ ^ 2 := hCS
      _ ≤ (2 * (N : ℝ)) *
            ∑ m ∈ Finset.Ico a (b + H), ‖∑ h ∈ Finset.range H, u m h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcard hsum_nn
      _ ≤ (2 * (N : ℝ)) * ((H : ℝ) * ((N : ℝ) + 2 * T)) :=
          mul_le_mul_of_nonneg_left hsum_bound (by positivity)
  have hdiv : ‖∑ n ∈ Finset.Ico a b, z n‖ ^ 2 ≤
      (2 * (N : ℝ)) * ((H : ℝ) * ((N : ℝ) + 2 * T)) / (H : ℝ) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hHpos)]
    linarith
  have halg : (2 * (N : ℝ)) * ((H : ℝ) * ((N : ℝ) + 2 * T)) / (H : ℝ) ^ 2 =
      2 * (N : ℝ) ^ 2 / (H : ℝ) + (4 * (N : ℝ) / (H : ℝ)) * T := by
    field_simp [hHpos.ne']
    ring
  linarith

/-! ### Block 4b: Iterated q-fold Weyl Differencing -/

def iterDiff : ∀ {q : ℕ}, (Fin q → ℕ) → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, _, f => f
  | _ + 1, h, f => iterDiff (Fin.tail h) (fun n ↦ f (n + h 0) - f n)

def sumTuple {q : ℕ} (h : Fin q → ℕ) : ℕ := ∑ i : Fin q, h i

noncomputable def weylAvg (q H N a b : ℕ) (f : ℕ → ℝ) : ℝ :=
  (1 / ((H - 1 : ℕ) : ℝ) ^ q) *
    ∑ h : Fin q → Fin (H - 1),
      (1 / (N : ℝ)) *
        ‖∑ n ∈ Finset.Ico a (b - sumTuple (fun i ↦ (h i : ℕ) + 1)),
          eC (iterDiff (fun i ↦ (h i : ℕ) + 1) f n)‖

lemma weylAvg_zero (H N a b : ℕ) (f : ℕ → ℝ) :
    weylAvg 0 H N a b f = (1 / (N : ℝ)) * ‖∑ n ∈ Finset.Ico a b, eC (f n)‖ := by
  simp [weylAvg, sumTuple, iterDiff]

lemma weylAvg_nonneg (q H N a b : ℕ) (f : ℕ → ℝ) : 0 ≤ weylAvg q H N a b f := by
  dsimp only [weylAvg]
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg
  intro h _
  positivity

lemma iterDiff_snoc {q : ℕ} (h : Fin q → ℕ) (d : ℕ) (f : ℕ → ℝ) :
    iterDiff (Fin.snoc (α := fun _ ↦ ℕ) h d) f = fun n ↦ iterDiff h f (n + d) - iterDiff h f n := by
  induction q generalizing f with
  | zero =>
    funext n
    simp only [iterDiff]
    have h0 : Fin.snoc (α := fun _ ↦ ℕ) h d 0 = d := by
      change Fin.snoc (α := fun _ ↦ ℕ) h d (Fin.last 0) = d
      exact Fin.snoc_last (α := fun _ ↦ ℕ) d h
    rw [h0]
  | succ k ih =>
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ ℕ) h d) =
        Fin.snoc (α := fun _ ↦ ℕ) (Fin.tail h) d := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · change Fin.snoc (α := fun _ ↦ ℕ) h d (Fin.last (k + 1)) =
            Fin.snoc (α := fun _ ↦ ℕ) (Fin.tail h) d (Fin.last k)
        rw [Fin.snoc_last (α := fun _ ↦ ℕ), Fin.snoc_last (α := fun _ ↦ ℕ)]
      · intro j
        change Fin.snoc (α := fun _ ↦ ℕ) h d j.succ.castSucc =
            Fin.snoc (α := fun _ ↦ ℕ) (Fin.tail h) d j.castSucc
        rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ), Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
        rfl
    have h0 : Fin.snoc (α := fun _ ↦ ℕ) h d 0 = h 0 := by
      change Fin.snoc (α := fun _ ↦ ℕ) h d (Fin.castSucc 0) = h 0
      exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) d h 0
    simp only [iterDiff, htail, h0]
    exact ih (Fin.tail h) (fun n ↦ f (n + h 0) - f n)

lemma sumTuple_snoc {q : ℕ} (h : Fin q → ℕ) (d : ℕ) :
    sumTuple (Fin.snoc (α := fun _ ↦ ℕ) h d) = sumTuple h + d := by
  dsimp only [sumTuple]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma weylAvg_step {q H N a b : ℕ} (hH2 : 2 ≤ H) (hN1 : 1 ≤ N) (hHN : H ≤ N)
    (hba : b - a ≤ N) (f : ℕ → ℝ) :
    weylAvg q H N a b f ≤
      Real.sqrt (2 / (H : ℝ)) + 2 * Real.sqrt (weylAvg (q + 1) H N a b f) := by
  have hHm1 : (0 : ℝ) < ((H - 1 : ℕ) : ℝ) := by
    have : 1 ≤ H - 1 := by omega
    exact_mod_cast this
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hcard : (Fintype.card (Fin q → Fin (H - 1)) : ℝ) = ((H - 1 : ℕ) : ℝ) ^ q := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast
    rfl
  let A : (Fin q → Fin (H - 1)) → ℝ := fun h ↦
    (1 / (N : ℝ)) *
      ‖∑ n ∈ Finset.Ico a (b - sumTuple (fun i ↦ (h i : ℕ) + 1)),
        eC (iterDiff (fun i ↦ (h i : ℕ) + 1) f n)‖
  have hA_sq : ∀ h : Fin q → Fin (H - 1),
      (A h) ^ 2 ≤ 2 / (H : ℝ) +
        (4 / ((H - 1 : ℕ) : ℝ)) *
          ∑ d : Fin (H - 1),
            (1 / (N : ℝ)) *
              ‖∑ n ∈ Finset.Ico a (b - sumTuple (fun i ↦ (Fin.snoc (α := fun _ ↦ Fin (H - 1)) h d i : ℕ) + 1)),
                eC (iterDiff (fun i ↦ (Fin.snoc (α := fun _ ↦ Fin (H - 1)) h d i : ℕ) + 1) f n)‖ := by
    intro h
    let g := iterDiff (fun i ↦ (h i : ℕ) + 1) f
    let b' := b - sumTuple (fun i ↦ (h i : ℕ) + 1)
    have hstep := weyl_step (z := fun n ↦ eC (g n)) (fun n ↦ (norm_eC _).le)
      (a := a) (b := b') (N := N) (H := H) (by omega) (by omega) hHN
    have hdivN : (A h) ^ 2 ≤ 2 / (H : ℝ) +
        (4 / (H : ℝ)) *
          ∑ d ∈ Finset.Ico 1 H,
            (1 / (N : ℝ)) *
              ‖∑ n ∈ Finset.Ico a (b' - d), eC (g (n + d) - g n)‖ := by
      have hAeq : (A h) ^ 2 = ‖∑ n ∈ Finset.Ico a b', eC (g n)‖ ^ 2 / (N : ℝ) ^ 2 := by
        dsimp only [A, g, b']
        ring
      rw [hAeq, div_le_iff₀ (sq_pos_of_pos hNpos)]
      have hcongr : ∑ d ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b' - d), eC (g (n + d)) * (starRingEnd ℂ) (eC (g n))‖ =
          ∑ d ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b' - d), eC (g (n + d) - g n)‖ := by
        apply Finset.sum_congr rfl
        intro d _
        congr 1
        apply Finset.sum_congr rfl
        intro n _
        exact (eC_sub _ _).symm
      rw [hcongr] at hstep
      have hrhs : (2 / (H : ℝ) + (4 / (H : ℝ)) *
            ∑ d ∈ Finset.Ico 1 H, (1 / (N : ℝ)) * ‖∑ n ∈ Finset.Ico a (b' - d), eC (g (n + d) - g n)‖) *
          (N : ℝ) ^ 2 =
          2 * (N : ℝ) ^ 2 / (H : ℝ) + (4 * (N : ℝ) / (H : ℝ)) *
            ∑ d ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico a (b' - d), eC (g (n + d) - g n)‖ := by
        rw [← Finset.mul_sum]
        field_simp [hNpos.ne', hHpos.ne']
      linarith
    have hbij : ∑ d ∈ Finset.Ico 1 H,
          (1 / (N : ℝ)) * ‖∑ n ∈ Finset.Ico a (b' - d), eC (g (n + d) - g n)‖ =
        ∑ d : Fin (H - 1),
          (1 / (N : ℝ)) *
            ‖∑ n ∈ Finset.Ico a (b - sumTuple (fun i ↦ (Fin.snoc (α := fun _ ↦ Fin (H - 1)) h d i : ℕ) + 1)),
              eC (iterDiff (fun i ↦ (Fin.snoc (α := fun _ ↦ Fin (H - 1)) h d i : ℕ) + 1) f n)‖ := by
      refine Finset.sum_bij (fun d hd ↦ (⟨d - 1, by rw [Finset.mem_Ico] at hd; omega⟩ : Fin (H - 1)))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro d₁ hd₁ d₂ hd₂ heq
        rw [Finset.mem_Ico] at hd₁ hd₂
        have hval := congrArg Fin.val heq
        simp only at hval
        omega
      · intro d _
        refine ⟨(d : ℕ) + 1, by rw [Finset.mem_Ico]; have := d.isLt; omega, ?_⟩
        ext; simp
      · intro d hd
        rw [Finset.mem_Ico] at hd
        have hd1 : (d - 1 : ℕ) + 1 = d := by omega
        have hsnoc_fn : (fun i : Fin (q + 1) ↦ (Fin.snoc (α := fun _ ↦ Fin (H - 1)) h (⟨d - 1, by omega⟩ : Fin (H - 1)) i : ℕ) + 1) =
            Fin.snoc (α := fun _ ↦ ℕ) (fun i ↦ (h i : ℕ) + 1) d := by
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp only [Fin.snoc_last, Fin.val_mk, hd1]
          · intro j; simp only [Fin.snoc_castSucc]
        rw [hsnoc_fn, iterDiff_snoc, sumTuple_snoc]
        have hbsub : b' - d = b - (sumTuple (fun i ↦ (h i : ℕ) + 1) + d) := Nat.sub_sub _ _ _
        rw [hbsub]
    rw [hbij] at hdivN
    have h4le : 4 / (H : ℝ) ≤ 4 / ((H - 1 : ℕ) : ℝ) := by
      apply div_le_div_of_nonneg_left (by norm_num) hHm1
      have : H - 1 ≤ H := Nat.sub_le H 1
      exact_mod_cast this
    have hsum_nn : 0 ≤ ∑ d : Fin (H - 1),
        (1 / (N : ℝ)) *
          ‖∑ n ∈ Finset.Ico a (b - sumTuple (fun i ↦ (Fin.snoc (α := fun _ ↦ Fin (H - 1)) h d i : ℕ) + 1)),
            eC (iterDiff (fun i ↦ (Fin.snoc (α := fun _ ↦ Fin (H - 1)) h d i : ℕ) + 1) f n)‖ :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    nlinarith
  -- Average over h and apply Cauchy-Schwarz
  have hCS_avg : (weylAvg q H N a b f) ^ 2 ≤
      (1 / ((H - 1 : ℕ) : ℝ) ^ q) * ∑ h : Fin q → Fin (H - 1), (A h) ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq' (s := (Finset.univ : Finset (Fin q → Fin (H - 1)))) (f := A)
    simp only [Finset.card_univ, hcard] at hcs
    have hpow_pos : (0 : ℝ) < ((H - 1 : ℕ) : ℝ) ^ q := pow_pos hHm1 q
    dsimp only [weylAvg]
    change ((1 / ((H - 1 : ℕ) : ℝ) ^ q) * ∑ h, A h) ^ 2 ≤
      (1 / ((H - 1 : ℕ) : ℝ) ^ q) * ∑ h, (A h) ^ 2
    have hlhs : ((1 / ((H - 1 : ℕ) : ℝ) ^ q) * ∑ h, A h) ^ 2 =
        (∑ h, A h) ^ 2 / (((H - 1 : ℕ) : ℝ) ^ q) ^ 2 := by ring
    have hrhs : (1 / ((H - 1 : ℕ) : ℝ) ^ q) * ∑ h, (A h) ^ 2 =
        (((H - 1 : ℕ) : ℝ) ^ q * ∑ h, (A h) ^ 2) / (((H - 1 : ℕ) : ℝ) ^ q) ^ 2 := by
      field_simp [hpow_pos.ne']
    rw [hlhs, hrhs]
    exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
  have hsum_A_sq : (1 / ((H - 1 : ℕ) : ℝ) ^ q) * ∑ h : Fin q → Fin (H - 1), (A h) ^ 2 ≤
      2 / (H : ℝ) + 4 * weylAvg (q + 1) H N a b f := by
    have hsum1 : ∑ h : Fin q → Fin (H - 1), (A h) ^ 2 ≤
        ∑ h : Fin q → Fin (H - 1),
          (2 / (H : ℝ) + (4 / ((H - 1 : ℕ) : ℝ)) *
            ∑ d : Fin (H - 1),
              (1 / (N : ℝ)) *
                ‖∑ n ∈ Finset.Ico a (b - sumTuple (fun i ↦ (Fin.snoc (α := fun _ ↦ Fin (H - 1)) h d i : ℕ) + 1)),
                  eC (iterDiff (fun i ↦ (Fin.snoc (α := fun _ ↦ Fin (H - 1)) h d i : ℕ) + 1) f n)‖) :=
      Finset.sum_le_sum fun h _ ↦ hA_sq h
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
      ← Finset.mul_sum] at hsum1
    have hprod_sum : ∑ h : Fin q → Fin (H - 1), ∑ d : Fin (H - 1),
          (1 / (N : ℝ)) *
            ‖∑ n ∈ Finset.Ico a (b - sumTuple (fun i ↦ (Fin.snoc (α := fun _ ↦ Fin (H - 1)) h d i : ℕ) + 1)),
              eC (iterDiff (fun i ↦ (Fin.snoc (α := fun _ ↦ Fin (H - 1)) h d i : ℕ) + 1) f n)‖ =
        ∑ h' : Fin (q + 1) → Fin (H - 1),
          (1 / (N : ℝ)) *
            ‖∑ n ∈ Finset.Ico a (b - sumTuple (fun i ↦ (h' i : ℕ) + 1)),
              eC (iterDiff (fun i ↦ (h' i : ℕ) + 1) f n)‖ := by
      rw [← Fintype.sum_prod_type']
      let e : (Fin q → Fin (H - 1)) × Fin (H - 1) ≃ (Fin (q + 1) → Fin (H - 1)) :=
        { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Fin (H - 1)) p.1 p.2
          invFun := fun h' ↦ (Fin.init h', h' (Fin.last q))
          left_inv := fun p ↦ by
            ext i
            · simp [Fin.init]
            · simp
          right_inv := fun h' ↦ by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · simp
            · intro j; simp [Fin.init] }
      refine Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [hprod_sum] at hsum1
    have hpow_pos : (0 : ℝ) < ((H - 1 : ℕ) : ℝ) ^ q := pow_pos hHm1 q
    have hmul := mul_le_mul_of_nonneg_left hsum1 (by positivity : 0 ≤ 1 / ((H - 1 : ℕ) : ℝ) ^ q)
    have hrhs : (1 / ((H - 1 : ℕ) : ℝ) ^ q) *
        (((H - 1 : ℕ) : ℝ) ^ q * (2 / (H : ℝ)) +
          (4 / ((H - 1 : ℕ) : ℝ)) *
            ∑ h' : Fin (q + 1) → Fin (H - 1),
              (1 / (N : ℝ)) *
                ‖∑ n ∈ Finset.Ico a (b - sumTuple (fun i ↦ (h' i : ℕ) + 1)),
                  eC (iterDiff (fun i ↦ (h' i : ℕ) + 1) f n)‖) =
        2 / (H : ℝ) + 4 * weylAvg (q + 1) H N a b f := by
      dsimp only [weylAvg]
      rw [pow_succ]
      field_simp [hpow_pos.ne', hHm1.ne']
    linarith
  have hsq_le : (weylAvg q H N a b f) ^ 2 ≤ 2 / (H : ℝ) + 4 * weylAvg (q + 1) H N a b f :=
    hCS_avg.trans hsum_A_sq
  have hsqrt1 : weylAvg q H N a b f ≤ Real.sqrt (2 / (H : ℝ) + 4 * weylAvg (q + 1) H N a b f) := by
    rw [← Real.sqrt_sq (weylAvg_nonneg q H N a b f)]
    exact Real.sqrt_le_sqrt hsq_le
  have hsqrt_add : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
    intro x y hx hy
    have h1 : (Real.sqrt (x + y)) ^ 2 ≤ (Real.sqrt x + Real.sqrt y) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      have h2 : (Real.sqrt x + Real.sqrt y) ^ 2 =
          (Real.sqrt x) ^ 2 + (Real.sqrt y) ^ 2 + 2 * Real.sqrt x * Real.sqrt y := by ring
      rw [h2, Real.sq_sqrt hx, Real.sq_sqrt hy]
      nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg y]
    nlinarith [Real.sqrt_nonneg (x + y), Real.sqrt_nonneg x, Real.sqrt_nonneg y]
  have h4sqrt : Real.sqrt (4 * weylAvg (q + 1) H N a b f) =
      2 * Real.sqrt (weylAvg (q + 1) H N a b f) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact hsqrt1.trans ((hsqrt_add _ _ (by positivity) (by linarith [weylAvg_nonneg (q + 1) H N a b f])).trans_eq (by rw [h4sqrt]))

private lemma rpow_add_le {x y α : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (x + y) ^ α ≤ x ^ α + y ^ α := by
  by_cases hxy : x + y = 0
  · have hx0 : x = 0 := by linarith
    have hy0 : y = 0 := by linarith
    rw [hx0, hy0]
    simp [Real.zero_rpow hα0.ne']
  · have hpos : 0 < x + y := lt_of_le_of_ne (by linarith) (Ne.symm hxy)
    have h1 : x / (x + y) ≤ (x / (x + y)) ^ α := by
      by_cases hx0 : x = 0
      · simp [hx0, Real.zero_rpow hα0.ne']
      · have hxp : 0 < x / (x + y) := div_pos (lt_of_le_of_ne hx (Ne.symm hx0)) hpos
        have hle1 : x / (x + y) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        calc x / (x + y) = (x / (x + y)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (x / (x + y)) ^ α := Real.rpow_le_rpow_of_exponent_ge hxp hle1 hα1
    have h2 : y / (x + y) ≤ (y / (x + y)) ^ α := by
      by_cases hy0 : y = 0
      · simp [hy0, Real.zero_rpow hα0.ne']
      · have hyp : 0 < y / (x + y) := div_pos (lt_of_le_of_ne hy (Ne.symm hy0)) hpos
        have hle1 : y / (x + y) ≤ 1 := (div_le_one hpos).mpr (by linarith)
        calc y / (x + y) = (y / (x + y)) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (y / (x + y)) ^ α := Real.rpow_le_rpow_of_exponent_ge hyp hle1 hα1
    have hsum : 1 ≤ (x / (x + y)) ^ α + (y / (x + y)) ^ α := by
      have hadd : x / (x + y) + y / (x + y) = 1 := by
        field_simp [hpos.ne']
      linarith
    rw [Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le, ← add_div,
      one_le_div (Real.rpow_pos_of_pos hpos α)] at hsum
    exact hsum

lemma weyl_iterated (q : ℕ) {H N a b : ℕ} (hH2 : 2 ≤ H) (hN1 : 1 ≤ N) (hHN : H ≤ N)
    (hba : b - a ≤ N) (f : ℕ → ℝ) :
    (1 / (N : ℝ)) * ‖∑ n ∈ Finset.Ico a b, eC (f n)‖ ≤
      4 * (q : ℝ) * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) +
        (2 : ℝ) ^ (2 - 2 / (2 : ℝ) ^ q) * (weylAvg q H N a b f) ^ (1 / (2 : ℝ) ^ q) := by
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hHge1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (show 1 ≤ H by omega)
  have hind : ∀ k : ℕ,
      weylAvg 0 H N a b f ≤
        (∑ j ∈ Finset.range k, 4 * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ (j + 1)))) +
          (2 : ℝ) ^ (2 - 2 / (2 : ℝ) ^ k) * (weylAvg k H N a b f) ^ (1 / (2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, div_one, sub_self,
        Real.rpow_zero, Real.rpow_one, one_mul, le_refl]
    | succ k ih =>
      have hstep := weylAvg_step (q := k) hH2 hN1 hHN hba f
      have hα0 : (0 : ℝ) < 1 / (2 : ℝ) ^ k := by positivity
      have hα1 : 1 / (2 : ℝ) ^ k ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact one_le_pow₀ (by norm_num)
      have hrpow1 : (weylAvg k H N a b f) ^ (1 / (2 : ℝ) ^ k) ≤
          (Real.sqrt (2 / (H : ℝ)) + 2 * Real.sqrt (weylAvg (k + 1) H N a b f)) ^
            (1 / (2 : ℝ) ^ k) :=
        Real.rpow_le_rpow (weylAvg_nonneg k H N a b f) hstep hα0.le
      have hrpow2 : (Real.sqrt (2 / (H : ℝ)) + 2 * Real.sqrt (weylAvg (k + 1) H N a b f)) ^
            (1 / (2 : ℝ) ^ k) ≤
          (Real.sqrt (2 / (H : ℝ))) ^ (1 / (2 : ℝ) ^ k) +
            (2 * Real.sqrt (weylAvg (k + 1) H N a b f)) ^ (1 / (2 : ℝ) ^ k) :=
        rpow_add_le (Real.sqrt_nonneg _) (by positivity) hα0 hα1
      have hterm1 : (Real.sqrt (2 / (H : ℝ))) ^ (1 / (2 : ℝ) ^ k) =
          (2 : ℝ) ^ (1 / (2 : ℝ) ^ (k + 1)) * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ (k + 1))) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
          show (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ (k + 1) by rw [pow_succ]; ring,
          Real.div_rpow (by norm_num) hHpos.le, div_eq_mul_inv, ← Real.rpow_neg hHpos.le]
      have hterm2 : (2 * Real.sqrt (weylAvg (k + 1) H N a b f)) ^ (1 / (2 : ℝ) ^ k) =
          (2 : ℝ) ^ (1 / (2 : ℝ) ^ k) *
            (weylAvg (k + 1) H N a b f) ^ (1 / (2 : ℝ) ^ (k + 1)) := by
        rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (weylAvg_nonneg (k + 1) H N a b f),
          show (1 / 2 : ℝ) * (1 / (2 : ℝ) ^ k) = 1 / (2 : ℝ) ^ (k + 1) by rw [pow_succ]; ring]
      have hc1 : (2 : ℝ) ^ (2 - 2 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (1 / (2 : ℝ) ^ (k + 1)) ≤ 4 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        have hexp : 2 - 2 / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ (k + 1) ≤ 2 := by
          have h1 : 1 / (2 : ℝ) ^ (k + 1) ≤ 2 / (2 : ℝ) ^ k := by
            rw [pow_succ]
            have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            rw [div_le_div_iff₀ (by positivity) hp]
            nlinarith
          linarith
        calc (2 : ℝ) ^ (2 - 2 / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ (k + 1))
            ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = 4 := by norm_num
      have hc2 : (2 : ℝ) ^ (2 - 2 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (1 / (2 : ℝ) ^ k) =
          (2 : ℝ) ^ (2 - 2 / (2 : ℝ) ^ (k + 1)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        rw [pow_succ]
        have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        field_simp [hp.ne']
        ring
      have hmul := mul_le_mul_of_nonneg_left (hrpow1.trans hrpow2)
        (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (2 - 2 / (2 : ℝ) ^ k))
      rw [hterm1, hterm2, mul_add, ← mul_assoc, ← mul_assoc, hc2] at hmul
      have hterm1_le : (2 : ℝ) ^ (2 - 2 / (2 : ℝ) ^ k) * (2 : ℝ) ^ (1 / (2 : ℝ) ^ (k + 1)) *
            (H : ℝ) ^ (-(1 / (2 : ℝ) ^ (k + 1))) ≤
          4 * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ (k + 1))) :=
        mul_le_mul_of_nonneg_right hc1 (Real.rpow_nonneg hHpos.le _)
      rw [Finset.sum_range_succ]
      linarith
  have hq := hind q
  rw [weylAvg_zero] at hq
  have hsum_le : ∑ j ∈ Finset.range q, 4 * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ (j + 1))) ≤
      4 * (q : ℝ) * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) := by
    calc ∑ j ∈ Finset.range q, 4 * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ (j + 1)))
        ≤ ∑ _j ∈ Finset.range q, 4 * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply Real.rpow_le_rpow_of_exponent_le hHge1
          have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ q :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          have hdiv : 1 / (2 : ℝ) ^ q ≤ 1 / (2 : ℝ) ^ (j + 1) :=
            one_div_le_one_div_of_le (by positivity) hpow
          linarith
      _ = 4 * (q : ℝ) * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
  linarith

def iterDiffR : ∀ {q : ℕ}, (Fin q → ℕ) → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, _, f => f
  | _ + 1, h, f => iterDiffR (Fin.tail h) (fun x ↦ f (x + (h 0 : ℝ)) - f x)


lemma iterDiffR_snoc {q : ℕ} (h : Fin q → ℕ) (d : ℕ) (f : ℝ → ℝ) :
    iterDiffR (Fin.snoc (α := fun _ ↦ ℕ) h d) f = fun x ↦ iterDiffR h f (x + (d : ℝ)) - iterDiffR h f x := by
  induction q generalizing f with
  | zero =>
    funext x
    simp only [iterDiffR]
    have h0 : Fin.snoc (α := fun _ ↦ ℕ) h d 0 = d := by
      change Fin.snoc (α := fun _ ↦ ℕ) h d (Fin.last 0) = d
      exact Fin.snoc_last (α := fun _ ↦ ℕ) d h
    rw [h0]
  | succ k ih =>
    have htail : Fin.tail (Fin.snoc (α := fun _ ↦ ℕ) h d) =
        Fin.snoc (α := fun _ ↦ ℕ) (Fin.tail h) d := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · change Fin.snoc (α := fun _ ↦ ℕ) h d (Fin.last (k + 1)) =
            Fin.snoc (α := fun _ ↦ ℕ) (Fin.tail h) d (Fin.last k)
        rw [Fin.snoc_last (α := fun _ ↦ ℕ), Fin.snoc_last (α := fun _ ↦ ℕ)]
      · intro j
        change Fin.snoc (α := fun _ ↦ ℕ) h d j.succ.castSucc =
            Fin.snoc (α := fun _ ↦ ℕ) (Fin.tail h) d j.castSucc
        rw [Fin.snoc_castSucc (α := fun _ ↦ ℕ), Fin.snoc_castSucc (α := fun _ ↦ ℕ)]
        rfl
    have h0 : Fin.snoc (α := fun _ ↦ ℕ) h d 0 = h 0 := by
      change Fin.snoc (α := fun _ ↦ ℕ) h d (Fin.castSucc 0) = h 0
      exact Fin.snoc_castSucc (α := fun _ ↦ ℕ) d h 0
    simp only [iterDiffR, htail, h0]
    exact ih (Fin.tail h) (fun x ↦ f (x + (h 0 : ℝ)) - f x)

lemma iterDiffR_const_mul {q : ℕ} (h : Fin q → ℕ) (c : ℝ) (f : ℝ → ℝ) :
    iterDiffR h (fun x ↦ c * f x) = fun x ↦ c * iterDiffR h f x := by
  induction q generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [iterDiffR]
    have hsub : (fun x ↦ c * f (x + (h 0 : ℝ)) - c * f x) =
        fun x ↦ c * (f (x + (h 0 : ℝ)) - f x) := by funext x; ring
    rw [hsub]
    exact ih (Fin.tail h) (fun x ↦ f (x + (h 0 : ℝ)) - f x)

lemma iterDiffR_eq_mvt : ∀ {q : ℕ} (h : Fin q → ℕ) (_hh : ∀ i, 0 < h i)
    (g : ℕ → ℝ → ℝ) (x : ℝ)
    (_hderiv : ∀ k < q, ∀ y ∈ Set.Icc x (x + (sumTuple h : ℝ)),
      HasDerivAt (g k) (g (k + 1) y) y),
    ∃ ξ ∈ Set.Icc x (x + (sumTuple h : ℝ)),
      iterDiffR h (g 0) x = (∏ i : Fin q, (h i : ℝ)) * g q ξ
  | 0, _, _, g, x, _ =>
    ⟨x, ⟨le_refl _, by simp [sumTuple]⟩, by simp [iterDiffR]⟩
  | k + 1, h, hh, g, x, hderiv => by
    have hsum_eq : sumTuple h = h 0 + sumTuple (Fin.tail h) := by
      dsimp only [sumTuple]
      exact Fin.sum_univ_succ h
    let g' : ℕ → ℝ → ℝ := fun j y ↦ g j (y + (h 0 : ℝ)) - g j y
    have hderiv' : ∀ j < k, ∀ y ∈ Set.Icc x (x + (sumTuple (Fin.tail h) : ℝ)),
        HasDerivAt (g' j) (g' (j + 1) y) y := by
      intro j hj y hy
      have hy1 : y ∈ Set.Icc x (x + (sumTuple h : ℝ)) := by
        refine ⟨hy.1, ?_⟩
        rw [hsum_eq]; push_cast; linarith [hy.2]
      have hy2 : y + (h 0 : ℝ) ∈ Set.Icc x (x + (sumTuple h : ℝ)) := by
        refine ⟨by linarith [hy.1, Nat.cast_nonneg (α := ℝ) (h 0)], ?_⟩
        rw [hsum_eq]; push_cast; linarith [hy.2]
      have hd1 : HasDerivAt (fun t ↦ g j (t + (h 0 : ℝ))) (g (j + 1) (y + (h 0 : ℝ))) y := by
        have h1 := HasDerivAt.comp y (hderiv j (by omega) (y + (h 0 : ℝ)) hy2)
          ((hasDerivAt_id y).add_const (h 0 : ℝ))
        simpa [Function.comp_def] using h1
      exact hd1.sub (hderiv j (by omega) y hy1)
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := iterDiffR_eq_mvt (Fin.tail h) (fun i ↦ hh i.succ) g' x hderiv'
    have h0pos : (0 : ℝ) < (h 0 : ℝ) := by exact_mod_cast hh 0
    have hlt : ξ₁ < ξ₁ + (h 0 : ℝ) := by linarith
    have hcont : ContinuousOn (g k) (Set.Icc ξ₁ (ξ₁ + (h 0 : ℝ))) := by
      intro y hy
      have hym : y ∈ Set.Icc x (x + (sumTuple h : ℝ)) := by
        refine ⟨by linarith [hξ₁_mem.1, hy.1], ?_⟩
        rw [hsum_eq]; push_cast; linarith [hξ₁_mem.2, hy.2]
      exact (hderiv k (by omega) y hym).continuousAt.continuousWithinAt
    have hd_k : ∀ y ∈ Set.Ioo ξ₁ (ξ₁ + (h 0 : ℝ)), HasDerivAt (g k) (g (k + 1) y) y := by
      intro y hy
      have hym : y ∈ Set.Icc x (x + (sumTuple h : ℝ)) := by
        refine ⟨by linarith [hξ₁_mem.1, hy.1], ?_⟩
        rw [hsum_eq]; push_cast; linarith [hξ₁_mem.2, hy.2]
      exact hderiv k (by omega) y hym
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_slope⟩ := exists_hasDerivAt_eq_slope (g k) (g (k + 1)) hlt hcont hd_k
    have hdiff : g k (ξ₁ + (h 0 : ℝ)) - g k ξ₁ = (h 0 : ℝ) * g (k + 1) ξ₂ := by
      have hsub : ξ₁ + (h 0 : ℝ) - ξ₁ = (h 0 : ℝ) := by ring
      rw [hsub] at hξ₂_slope
      have := congrArg (fun v ↦ (h 0 : ℝ) * v) hξ₂_slope
      field_simp [h0pos.ne'] at this
      linarith
    refine ⟨ξ₂, ?_, ?_⟩
    · refine ⟨by linarith [hξ₁_mem.1, hξ₂_mem.1], ?_⟩
      rw [hsum_eq]; push_cast; linarith [hξ₁_mem.2, hξ₂_mem.2]
    · simp only [iterDiffR]
      rw [hξ₁_eq]
      dsimp only [g']
      rw [hdiff, Fin.prod_univ_succ]
      change (∏ i : Fin k, (h i.succ : ℝ)) * ((h 0 : ℝ) * g (k + 1) ξ₂) =
        (h 0 : ℝ) * (∏ i : Fin k, (h i.succ : ℝ)) * g (k + 1) ξ₂
      ring

noncomputable def derivLog (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * (k.factorial : ℝ) / x ^ (k + 1)

noncomputable def logChain : ℕ → ℝ → ℝ
  | 0 => Real.log
  | k + 1 => derivLog k

lemma hasDerivAt_logChain (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (logChain k) (logChain (k + 1) x) x := by
  cases k with
  | zero =>
    dsimp only [logChain, derivLog]
    simpa using Real.hasDerivAt_log hx.ne'
  | succ j =>
    dsimp only [logChain, derivLog]
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * x ^ j) x :=
      hasDerivAt_pow (j + 1) x
    have hinv := hpow.inv (pow_ne_zero (j + 1) hx.ne')
    have hmul := hinv.const_mul ((-1 : ℝ) ^ j * (j.factorial : ℝ))
    have hfn : (fun y : ℝ ↦ (-1 : ℝ) ^ j * (j.factorial : ℝ) * (fun t : ℝ ↦ t ^ (j + 1))⁻¹ y) =
        derivLog j := by
      funext t; simp [derivLog, div_eq_mul_inv]
    rw [hfn] at hmul
    refine hmul.congr_deriv ?_
    rw [Nat.factorial_succ]
    push_cast
    rw [pow_succ, pow_succ]
    field_simp [hx.ne']
    ring

lemma harmonic_le_one_add_log (m : ℕ) (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Ico 1 (m + 1), (1 / (k : ℝ)) ≤ 1 + Real.log (m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top (by omega)]
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
      rw [Real.log_div hkpos.ne' hk1pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [hk1pos.ne']
        ring
      linarith
    linarith


/-! ### Block 5b: Weyl + Kusmin-Landau applied to `log` and dyadic Dirichlet blocks -/

noncomputable def fLog (t : ℝ) (n : ℕ) : ℝ :=
  -(t / (2 * Real.pi)) * Real.log (n : ℝ)

lemma iterDiff_eq_iterDiffR : ∀ {q : ℕ} (h : Fin q → ℕ) (f : ℝ → ℝ) (n : ℕ),
    iterDiff h (fun k ↦ f (k : ℝ)) n = iterDiffR h f (n : ℝ)
  | 0, _, _, _ => rfl
  | _ + 1, h, f, n => by
    simp only [iterDiff, iterDiffR]
    have hfun : (fun k : ℕ ↦ f ((k + h 0 : ℕ) : ℝ) - f (k : ℝ)) =
        (fun k : ℕ ↦ (fun x : ℝ ↦ f (x + (h 0 : ℝ)) - f x) (k : ℝ)) := by
      funext k; push_cast; rfl
    rw [hfun]
    exact iterDiff_eq_iterDiffR (Fin.tail h) (fun x ↦ f (x + (h 0 : ℝ)) - f x) n

lemma norm_sum_eC_neg (s : Finset ℕ) (g : ℕ → ℝ) :
    ‖∑ n ∈ s, eC (-g n)‖ = ‖∑ n ∈ s, eC (g n)‖ := by
  have hconj : ∀ n, eC (-g n) = (starRingEnd ℂ) (eC (g n)) := by
    intro n
    dsimp only [eC]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  simp_rw [hconj, ← map_sum, Complex.norm_conj]

lemma norm_sum_eC_iterDiff_fLog_le {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 8 ≤ t)
    {N K H : ℕ} (hN : 1 ≤ N) (hKN : K ≤ 2 * N) (hH : 4 ≤ H)
    (hqH : q * H + 2 ≤ N)
    (hH_up : (H : ℝ) ^ q * t * (q.factorial : ℝ) / (2 * Real.pi * (N : ℝ) ^ (q + 1)) ≤ 1 / 2)
    (h : Fin q → Fin (H - 1)) :
    ‖∑ n ∈ Finset.Ico N (K - sumTuple (fun i ↦ (h i : ℕ) + 1)),
      eC (iterDiff (fun i ↦ (h i : ℕ) + 1) (fLog t) n)‖ ≤
      2 * Real.pi * (3 * (N : ℝ)) ^ (q + 1) /
        (t * (q.factorial : ℝ) * ∏ i : Fin q, ((h i : ℕ) + 1 : ℝ)) := by
  let h' : Fin q → ℕ := fun i ↦ (h i : ℕ) + 1
  let b' : ℕ := K - sumTuple h'
  have hh'_pos : ∀ i, 0 < h' i := fun i ↦ Nat.succ_pos _
  have hh'_le : ∀ i, h' i ≤ H := fun i ↦ by
    dsimp only [h']
    have := (h i).isLt
    omega
  have hsum_le : sumTuple h' ≤ q * H := by
    dsimp only [sumTuple]
    calc ∑ i : Fin q, h' i ≤ ∑ _i : Fin q, H := Finset.sum_le_sum fun i _ ↦ hh'_le i
      _ = q * H := by simp
  have hprod_pos : (0 : ℝ) < ∏ i : Fin q, (h' i : ℝ) :=
    Finset.prod_pos fun i _ ↦ by exact_mod_cast hh'_pos i
  have hprod_le : ∏ i : Fin q, (h' i : ℝ) ≤ (H : ℝ) ^ q := by
    calc ∏ i : Fin q, (h' i : ℝ) ≤ ∏ _i : Fin q, (H : ℝ) := by
          apply Finset.prod_le_prod (fun i _ ↦ by positivity)
          intro i _; exact_mod_cast hh'_le i
      _ = (H : ℝ) ^ q := by simp
  let lam : ℝ := t * (q.factorial : ℝ) * (∏ i : Fin q, (h' i : ℝ)) /
    (2 * Real.pi * (3 * (N : ℝ)) ^ (q + 1))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfact_pos : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hpi : 0 < Real.pi := Real.pi_pos
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    positivity
  have hlam_le : lam ≤ 1 / 2 := by
    dsimp only [lam]
    have h1 : t * (q.factorial : ℝ) * (∏ i : Fin q, (h' i : ℝ)) /
          (2 * Real.pi * (3 * (N : ℝ)) ^ (q + 1)) ≤
        t * (q.factorial : ℝ) * (H : ℝ) ^ q / (2 * Real.pi * (N : ℝ) ^ (q + 1)) := by
      have hden_le : 2 * Real.pi * (N : ℝ) ^ (q + 1) ≤ 2 * Real.pi * (3 * (N : ℝ)) ^ (q + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ hNpos.le (by linarith) _
      have hnum_le : t * (q.factorial : ℝ) * (∏ i : Fin q, (h' i : ℝ)) ≤
          t * (q.factorial : ℝ) * (H : ℝ) ^ q :=
        mul_le_mul_of_nonneg_left hprod_le (by positivity)
      calc t * (q.factorial : ℝ) * (∏ i : Fin q, (h' i : ℝ)) /
              (2 * Real.pi * (3 * (N : ℝ)) ^ (q + 1))
          ≤ t * (q.factorial : ℝ) * (H : ℝ) ^ q /
              (2 * Real.pi * (3 * (N : ℝ)) ^ (q + 1)) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
        _ ≤ t * (q.factorial : ℝ) * (H : ℝ) ^ q / (2 * Real.pi * (N : ℝ) ^ (q + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have hcomm : t * (q.factorial : ℝ) * (H : ℝ) ^ q / (2 * Real.pi * (N : ℝ) ^ (q + 1)) =
        (H : ℝ) ^ q * t * (q.factorial : ℝ) / (2 * Real.pi * (N : ℝ) ^ (q + 1)) := by ring
    linarith
  let g : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ (q + 1) * iterDiff h' (fLog t) n
  have hnorm_g : ‖∑ n ∈ Finset.Ico N b', eC (iterDiff h' (fLog t) n)‖ =
      ‖∑ n ∈ Finset.Ico N b', eC (g n)‖ := by
    rcases Nat.even_or_odd (q + 1) with hev | hodd
    · have hsign : (-1 : ℝ) ^ (q + 1) = 1 := hev.neg_one_pow
      congr 1; apply Finset.sum_congr rfl; intro n _; simp [g, hsign]
    · have hsign : (-1 : ℝ) ^ (q + 1) = -1 := hodd.neg_one_pow
      have hgeq : ∀ n, g n = -iterDiff h' (fLog t) n := fun n ↦ by simp [g, hsign]
      simp_rw [hgeq, norm_sum_eC_neg]
  rw [hnorm_g]
  have hfLog_eq : fLog t = fun k : ℕ ↦ (fun x : ℝ ↦ -(t / (2 * Real.pi)) * Real.log x) (k : ℝ) := rfl
  have hrange : ∀ n, N ≤ n → n < b' → lam ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ 1 - lam := by
    intro n hn1 hn2
    have hdiff_eq : g (n + 1) - g n =
        ((-1 : ℝ) ^ (q + 1) * (-(t / (2 * Real.pi)))) *
          iterDiffR (Fin.snoc (α := fun _ ↦ ℕ) h' 1) Real.log (n : ℝ) := by
      dsimp only [g]
      have h1 := iterDiff_eq_iterDiffR h' (fun x ↦ -(t / (2 * Real.pi)) * Real.log x) (n + 1)
      have h0 := iterDiff_eq_iterDiffR h' (fun x ↦ -(t / (2 * Real.pi)) * Real.log x) n
      rw [hfLog_eq, h1, h0, iterDiffR_const_mul, iterDiffR_snoc]
      push_cast
      ring
    have hsnoc_pos : ∀ i : Fin (q + 1), 0 < Fin.snoc (α := fun _ ↦ ℕ) h' 1 i := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp
      · intro j; simp [hh'_pos j]
    have hsum1 : sumTuple (Fin.snoc (α := fun _ ↦ ℕ) h' 1) = sumTuple h' + 1 := sumTuple_snoc h' 1
    have hderiv : ∀ k < q + 1, ∀ y ∈ Set.Icc (n : ℝ) ((n : ℝ) + (sumTuple (Fin.snoc (α := fun _ ↦ ℕ) h' 1) : ℝ)),
        HasDerivAt (logChain k) (logChain (k + 1) y) y := by
      intro k _ y hy
      have hypos : 0 < y := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        linarith [hy.1]
      exact hasDerivAt_logChain k hypos
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := iterDiffR_eq_mvt (Fin.snoc (α := fun _ ↦ ℕ) h' 1) hsnoc_pos logChain (n : ℝ) hderiv
    have hξpos : 0 < ξ := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      linarith [hξ_mem.1]
    have hprod1 : ∏ i : Fin (q + 1), (Fin.snoc (α := fun _ ↦ ℕ) h' 1 i : ℝ) =
        ∏ i : Fin q, (h' i : ℝ) := by
      rw [Fin.prod_univ_castSucc]
      simp
    have hval : g (n + 1) - g n =
        t * (q.factorial : ℝ) * (∏ i : Fin q, (h' i : ℝ)) / (2 * Real.pi * ξ ^ (q + 1)) := by
      rw [hdiff_eq, show Real.log = logChain 0 from rfl, hξ_eq, hprod1]
      dsimp only [logChain, derivLog]
      have hneg : (-1 : ℝ) ^ (q + 1) * (-1) * (-1 : ℝ) ^ q = 1 := by
        calc (-1 : ℝ) ^ (q + 1) * (-1) * (-1 : ℝ) ^ q
            = (-1 : ℝ) ^ (q + 1 + 1 + q) := by rw [pow_succ, pow_add]; ring
          _ = (-1 : ℝ) ^ (2 * (q + 1)) := by congr 1; omega
          _ = ((-1 : ℝ) ^ 2) ^ (q + 1) := by rw [pow_mul]
          _ = 1 := by norm_num
      have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
      have hξpow_ne : ξ ^ (q + 1) ≠ 0 := by positivity
      calc (-1 : ℝ) ^ (q + 1) * -(t / (2 * Real.pi)) *
            ((∏ i : Fin q, (h' i : ℝ)) * ((-1 : ℝ) ^ q * (q.factorial : ℝ) / ξ ^ (q + 1)))
          = ((-1 : ℝ) ^ (q + 1) * (-1) * (-1 : ℝ) ^ q) *
            (t * (q.factorial : ℝ) * (∏ i : Fin q, (h' i : ℝ)) / (2 * Real.pi * ξ ^ (q + 1))) := by
              field_simp [hpi_ne, hξpow_ne]
        _ = t * (q.factorial : ℝ) * (∏ i : Fin q, (h' i : ℝ)) / (2 * Real.pi * ξ ^ (q + 1)) := by
              rw [hneg, one_mul]
    have hξ_lo : (N : ℝ) ≤ ξ := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      linarith [hξ_mem.1]
    have hξ_hi : ξ ≤ 3 * (N : ℝ) := by
      have h1 : n + sumTuple h' + 1 ≤ 3 * N := by omega
      have h2 : (n : ℝ) + (sumTuple (Fin.snoc (α := fun _ ↦ ℕ) h' 1) : ℝ) ≤ 3 * (N : ℝ) := by
        rw [hsum1]; exact_mod_cast h1
      linarith [hξ_mem.2]
    rw [hval]
    constructor
    · dsimp only [lam]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ hξpos.le hξ_hi _
    · have hle_half : t * (q.factorial : ℝ) * (∏ i : Fin q, (h' i : ℝ)) / (2 * Real.pi * ξ ^ (q + 1)) ≤ 1 / 2 := by
        calc t * (q.factorial : ℝ) * (∏ i : Fin q, (h' i : ℝ)) / (2 * Real.pi * ξ ^ (q + 1))
            ≤ t * (q.factorial : ℝ) * (H : ℝ) ^ q / (2 * Real.pi * (N : ℝ) ^ (q + 1)) := by
              have h1 : t * (q.factorial : ℝ) * (∏ i : Fin q, (h' i : ℝ)) ≤
                  t * (q.factorial : ℝ) * (H : ℝ) ^ q :=
                mul_le_mul_of_nonneg_left hprod_le (by positivity)
              have h2 : 2 * Real.pi * (N : ℝ) ^ (q + 1) ≤ 2 * Real.pi * ξ ^ (q + 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNpos.le hξ_lo _) (by positivity)
              exact (div_le_div_of_nonneg_right h1 (by positivity)).trans
                (div_le_div_of_nonneg_left (by positivity) (by positivity) h2)
          _ = (H : ℝ) ^ q * t * (q.factorial : ℝ) / (2 * Real.pi * (N : ℝ) ^ (q + 1)) := by ring
          _ ≤ 1 / 2 := hH_up
      linarith
  have hanti : ∀ n, N ≤ n → n + 1 < b' → g (n + 2) - g (n + 1) ≤ g (n + 1) - g n := by
    intro n hn1 _
    let h1 := Fin.snoc (α := fun _ ↦ ℕ) h' 1
    let h2 := Fin.snoc (α := fun _ ↦ ℕ) h1 1
    have hdiff2 : (g (n + 2) - g (n + 1)) - (g (n + 1) - g n) =
        ((-1 : ℝ) ^ (q + 1) * (-(t / (2 * Real.pi)))) * iterDiffR h2 Real.log (n : ℝ) := by
      dsimp only [g, h2, h1]
      have h2' := iterDiff_eq_iterDiffR h' (fun x ↦ -(t / (2 * Real.pi)) * Real.log x) (n + 2)
      have h1' := iterDiff_eq_iterDiffR h' (fun x ↦ -(t / (2 * Real.pi)) * Real.log x) (n + 1)
      have h0' := iterDiff_eq_iterDiffR h' (fun x ↦ -(t / (2 * Real.pi)) * Real.log x) n
      rw [hfLog_eq, h2', h1', h0', iterDiffR_const_mul, iterDiffR_snoc, iterDiffR_snoc]
      push_cast
      have hcast2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
      rw [hcast2]
      ring
    have hh2_pos : ∀ i : Fin (q + 2), 0 < h2 i := by
      intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [h2]
      · intro j
        simp only [h2, Fin.snoc_castSucc]
        refine Fin.lastCases ?_ ?_ j
        · simp [h1]
        · intro k; simp [h1, hh'_pos k]
    have hderiv : ∀ k < q + 2, ∀ y ∈ Set.Icc (n : ℝ) ((n : ℝ) + (sumTuple h2 : ℝ)),
        HasDerivAt (logChain k) (logChain (k + 1) y) y := by
      intro k _ y hy
      have hypos : 0 < y := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        linarith [hy.1]
      exact hasDerivAt_logChain k hypos
    obtain ⟨η, hη_mem, hη_eq⟩ := iterDiffR_eq_mvt h2 hh2_pos logChain (n : ℝ) hderiv
    have hη_pos : 0 < η := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      linarith [hη_mem.1]
    have hprod2_nn : 0 ≤ ∏ i : Fin (q + 2), (h2 i : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hval2 : (g (n + 2) - g (n + 1)) - (g (n + 1) - g n) =
        -(t * ((q + 1).factorial : ℝ) * (∏ i : Fin (q + 2), (h2 i : ℝ)) /
          (2 * Real.pi * η ^ (q + 2))) := by
      rw [hdiff2, show Real.log = logChain 0 from rfl, hη_eq]
      dsimp only [logChain, derivLog]
      have hneg : (-1 : ℝ) ^ (q + 1) * (-1 : ℝ) ^ (q + 1) = 1 := by
        rw [← mul_pow]; norm_num
      have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
      have hη_ne : η ^ (q + 2) ≠ 0 := by positivity
      calc (-1 : ℝ) ^ (q + 1) * -(t / (2 * Real.pi)) *
            ((∏ i : Fin (q + 2), (h2 i : ℝ)) * ((-1 : ℝ) ^ (q + 1) * ((q + 1).factorial : ℝ) / η ^ (q + 2)))
          = -(((-1 : ℝ) ^ (q + 1) * (-1 : ℝ) ^ (q + 1)) *
            (t * ((q + 1).factorial : ℝ) * (∏ i : Fin (q + 2), (h2 i : ℝ)) / (2 * Real.pi * η ^ (q + 2)))) := by
              field_simp [hpi_ne, hη_ne]
        _ = -(t * ((q + 1).factorial : ℝ) * (∏ i : Fin (q + 2), (h2 i : ℝ)) / (2 * Real.pi * η ^ (q + 2))) := by
              rw [hneg, one_mul]
    have hnonpos : (g (n + 2) - g (n + 1)) - (g (n + 1) - g n) ≤ 0 := by
      rw [hval2]
      have : 0 ≤ t * ((q + 1).factorial : ℝ) * (∏ i : Fin (q + 2), (h2 i : ℝ)) /
          (2 * Real.pi * η ^ (q + 2)) := by positivity
      linarith
    linarith
  have hKL := kusmin_landau hlam_pos hlam_le hrange hanti
  have hinv : 1 / lam = 2 * Real.pi * (3 * (N : ℝ)) ^ (q + 1) /
      (t * (q.factorial : ℝ) * ∏ i : Fin q, ((h i : ℕ) + 1 : ℝ)) := by
    dsimp only [lam, h']
    rw [one_div_div]
    push_cast
    rfl
  linarith

private lemma prod_inv_sum_pow (q m : ℕ) :
    ∑ h : Fin q → Fin m, (∏ i : Fin q, (1 / ((h i : ℕ) + 1 : ℝ))) =
      (∑ d : Fin m, (1 / ((d : ℕ) + 1 : ℝ))) ^ q := by
  rw [← Fintype.prod_sum (fun (_ : Fin q) (d : Fin m) ↦ (1 / ((d : ℕ) + 1 : ℝ)))]
  simp

private lemma nat_add_one_le_two_pow (q : ℕ) (hq : 2 ≤ q) : q + 1 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

private lemma six_mul_le_four_pow_two_pow (q : ℕ) (hq : 2 ≤ q) :
    (6 * (q : ℝ)) ^ (1 / (2 : ℝ) ^ q) ≤ 4 := by
  have hnat : 6 * q ≤ 4 ^ (2 ^ q) := by
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : 4 ^ (2 ^ (k + 1)) = (4 ^ (2 ^ k)) * (4 ^ (2 ^ k)) := by
        rw [← pow_add, pow_succ]; ring_nf
      have hge : 12 ≤ 4 ^ (2 ^ k) := by omega
      rw [h1]
      nlinarith
  have h2q : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hle : (6 * (q : ℝ)) ≤ (4 : ℝ) ^ (2 ^ q) := by exact_mod_cast hnat
  calc (6 * (q : ℝ)) ^ (1 / (2 : ℝ) ^ q)
      ≤ ((4 : ℝ) ^ (2 ^ q)) ^ (1 / (2 : ℝ) ^ q) :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)
    _ = ((4 : ℝ) ^ ((2 ^ q : ℕ) : ℝ)) ^ (1 / (2 : ℝ) ^ q) := by rw [Real.rpow_natCast]
    _ = (4 : ℝ) ^ ((((2 ^ q : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ q)) := by
        rw [← Real.rpow_mul (by norm_num)]
    _ = 4 := by
        push_cast
        rw [mul_one_div_cancel h2q.ne', Real.rpow_one]

private lemma eight_mul_add_four_rpow_le (q : ℕ) (hq : 2 ≤ q) :
    (8 * (q : ℝ) + 4) ^ (1 / (2 : ℝ) ^ q) ≤ 4 := by
  have hnat : 8 * q + 4 ≤ 4 ^ (2 ^ q) := by
    induction q, hq using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have h1 : 4 ^ (2 ^ (k + 1)) = (4 ^ (2 ^ k)) * (4 ^ (2 ^ k)) := by
        rw [← pow_add, pow_succ]; ring_nf
      have hge : 20 ≤ 4 ^ (2 ^ k) := by omega
      rw [h1]
      nlinarith
  have h2q : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hle : (8 * (q : ℝ) + 4) ≤ (4 : ℝ) ^ (2 ^ q) := by exact_mod_cast hnat
  calc (8 * (q : ℝ) + 4) ^ (1 / (2 : ℝ) ^ q)
      ≤ ((4 : ℝ) ^ (2 ^ q)) ^ (1 / (2 : ℝ) ^ q) :=
        Real.rpow_le_rpow (by positivity) hle (by positivity)
    _ = ((4 : ℝ) ^ ((2 ^ q : ℕ) : ℝ)) ^ (1 / (2 : ℝ) ^ q) := by rw [Real.rpow_natCast]
    _ = (4 : ℝ) ^ ((((2 ^ q : ℕ) : ℝ)) * (1 / (2 : ℝ) ^ q)) := by
        rw [← Real.rpow_mul (by norm_num)]
    _ = 4 := by
        push_cast
        rw [mul_one_div_cancel h2q.ne', Real.rpow_one]

lemma weyl_log_exp_sum {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 8 ≤ t)
    {N K H : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K) (hKN : K ≤ 2 * N) (hH : 4 ≤ H)
    (hqH : q * H + 2 ≤ N)
    (hH_up : (H : ℝ) ^ q * t * (q.factorial : ℝ) / (2 * Real.pi * (N : ℝ) ^ (q + 1)) ≤ 1 / 2) :
    (1 / (N : ℝ)) * ‖∑ n ∈ Finset.Ico N K, eC (fLog t n)‖ ≤
      4 * (q : ℝ) * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) +
        48 * (1 + Real.log (H : ℝ)) *
          ((N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) ^ (1 / (2 : ℝ) ^ q) := by
  have hHN : H ≤ N := by nlinarith
  have hiter := weyl_iterated q (H := H) (N := N) (a := N) (b := K) (by omega) hN hHN (by omega) (fLog t)
  have hHm1_pos : (0 : ℝ) < ((H - 1 : ℕ) : ℝ) := by
    have : 1 ≤ H - 1 := by omega
    exact_mod_cast this
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfact_pos : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hpi : 0 < Real.pi := Real.pi_pos
  have hharm : ∑ d : Fin (H - 1), (1 / ((d : ℕ) + 1 : ℝ)) ≤ 1 + Real.log (H : ℝ) := by
    have hbij : ∑ d : Fin (H - 1), (1 / ((d : ℕ) + 1 : ℝ)) =
        ∑ k ∈ Finset.Ico 1 H, (1 / (k : ℝ)) := by
      refine Finset.sum_bij (fun d _ ↦ (d : ℕ) + 1) ?_ ?_ ?_ ?_
      · intro d _; rw [Finset.mem_Ico]; have := d.isLt; omega
      · intro d₁ _ d₂ _ h; ext; omega
      · intro k hk; rw [Finset.mem_Ico] at hk; refine ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by simp; omega⟩
      · intro d _; push_cast; rfl
    rw [hbij]
    have h1 := harmonic_le_one_add_log (H - 1) (by omega)
    have hsub : H - 1 + 1 = H := by omega
    rw [hsub] at h1
    have hlog_le : Real.log ((H - 1 : ℕ) : ℝ) ≤ Real.log (H : ℝ) :=
      Real.log_le_log hHm1_pos (by exact_mod_cast Nat.sub_le H 1)
    linarith
  have havg_le : weylAvg q H N N K (fLog t) ≤
      (2 * Real.pi * (3 : ℝ) ^ (q + 1) * (2 : ℝ) ^ q * (1 + Real.log (H : ℝ)) ^ q) *
        ((N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) := by
    dsimp only [weylAvg]
    have hsum_le : ∑ h : Fin q → Fin (H - 1),
          (1 / (N : ℝ)) *
            ‖∑ n ∈ Finset.Ico N (K - sumTuple (fun i ↦ (h i : ℕ) + 1)),
              eC (iterDiff (fun i ↦ (h i : ℕ) + 1) (fLog t) n)‖ ≤
        (2 * Real.pi * (3 : ℝ) ^ (q + 1) * (N : ℝ) ^ q / (t * (q.factorial : ℝ))) *
          ∑ h : Fin q → Fin (H - 1), (∏ i : Fin q, (1 / ((h i : ℕ) + 1 : ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro h _
      have hkl := norm_sum_eC_iterDiff_fLog_le hq ht hN hKN hH hqH hH_up h
      have hmul := mul_le_mul_of_nonneg_left hkl (by positivity : 0 ≤ 1 / (N : ℝ))
      have hrhs : (1 / (N : ℝ)) * (2 * Real.pi * (3 * (N : ℝ)) ^ (q + 1) /
            (t * (q.factorial : ℝ) * ∏ i : Fin q, ((h i : ℕ) + 1 : ℝ))) =
          (2 * Real.pi * (3 : ℝ) ^ (q + 1) * (N : ℝ) ^ q / (t * (q.factorial : ℝ))) *
            (∏ i : Fin q, (1 / ((h i : ℕ) + 1 : ℝ))) := by
        rw [mul_pow, pow_succ (N : ℝ), Finset.prod_div_distrib, Finset.prod_const_one]
        have hprod_ne : (∏ i : Fin q, ((h i : ℕ) + 1 : ℝ)) ≠ 0 :=
          (Finset.prod_pos fun i _ ↦ by positivity).ne'
        field_simp [hNpos.ne', hfact_pos.ne', hprod_ne]
      linarith
    rw [prod_inv_sum_pow] at hsum_le
    have hpow_harm : (∑ d : Fin (H - 1), (1 / ((d : ℕ) + 1 : ℝ))) ^ q ≤ (1 + Real.log (H : ℝ)) ^ q :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity) hharm q
    have hHm1_ge : (H : ℝ) / 2 ≤ ((H - 1 : ℕ) : ℝ) := by
      have : H ≤ 2 * (H - 1) := by omega
      have hcast : (H : ℝ) ≤ 2 * ((H - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hinv_Hm1 : 1 / ((H - 1 : ℕ) : ℝ) ^ q ≤ (2 : ℝ) ^ q / (H : ℝ) ^ q := by
      have h1 : (H : ℝ) ^ q / (2 : ℝ) ^ q ≤ ((H - 1 : ℕ) : ℝ) ^ q := by
        rw [← div_pow]
        exact pow_le_pow_left₀ (by positivity) hHm1_ge q
      rw [div_le_div_iff₀ (pow_pos hHm1_pos q) (pow_pos hHpos q)]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ q)] at h1
      linarith
    calc (1 / ((H - 1 : ℕ) : ℝ) ^ q) *
          ∑ h : Fin q → Fin (H - 1),
            (1 / (N : ℝ)) *
              ‖∑ n ∈ Finset.Ico N (K - sumTuple (fun i ↦ (h i : ℕ) + 1)),
                eC (iterDiff (fun i ↦ (h i : ℕ) + 1) (fLog t) n)‖
        ≤ (1 / ((H - 1 : ℕ) : ℝ) ^ q) *
            ((2 * Real.pi * (3 : ℝ) ^ (q + 1) * (N : ℝ) ^ q / (t * (q.factorial : ℝ))) *
              (1 + Real.log (H : ℝ)) ^ q) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hsum_le.trans (mul_le_mul_of_nonneg_left hpow_harm (by positivity))
      _ ≤ ((2 : ℝ) ^ q / (H : ℝ) ^ q) *
            ((2 * Real.pi * (3 : ℝ) ^ (q + 1) * (N : ℝ) ^ q / (t * (q.factorial : ℝ))) *
              (1 + Real.log (H : ℝ)) ^ q) := by
          apply mul_le_mul_of_nonneg_right hinv_Hm1
          have hlog_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))
          positivity
      _ = (2 * Real.pi * (3 : ℝ) ^ (q + 1) * (2 : ℝ) ^ q * (1 + Real.log (H : ℝ)) ^ q) *
            ((N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) := by
          field_simp [hHpos.ne', hfact_pos.ne']
  -- Raise havg_le to power 1 / 2^q and bound constants
  have hlogH_nn : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ H by omega))
  have hq1_le : ((q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast nat_add_one_le_two_pow q hq
  have hq_le : (q : ℝ) ≤ (2 : ℝ) ^ q := by push_cast at hq1_le; linarith
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have h2q_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ q := by
    have : 4 ≤ 2 ^ q := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    exact_mod_cast this
  have hc_2pi : (2 * Real.pi) ^ (1 / (2 : ℝ) ^ q) ≤ 2 := by
    have h2pi_le : 2 * Real.pi ≤ 16 := by linarith [Real.pi_lt_d2]
    have h1 : (2 * Real.pi) ^ (1 / (2 : ℝ) ^ q) ≤ (16 : ℝ) ^ (1 / (2 : ℝ) ^ q) :=
      Real.rpow_le_rpow (by positivity) h2pi_le (by positivity)
    have h2 : (16 : ℝ) ^ (1 / (2 : ℝ) ^ q) ≤ (16 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (one_div_le_one_div_of_le (by norm_num) h2q_ge4)
    have h3 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  have hc_3 : ((3 : ℝ) ^ (q + 1)) ^ (1 / (2 : ℝ) ^ q) ≤ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    calc (3 : ℝ) ^ (((q + 1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ q))
        ≤ (3 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [mul_one_div, div_le_one h2q_pos]
          exact hq1_le
      _ = 3 := Real.rpow_one 3
  have hc_2 : ((2 : ℝ) ^ q) ^ (1 / (2 : ℝ) ^ q) ≤ 2 := by
    have hrewrite : ((2 : ℝ) ^ q) ^ (1 / (2 : ℝ) ^ q) = (2 : ℝ) ^ ((q : ℝ) * (1 / (2 : ℝ) ^ q)) := by
      have hbase : ((2 : ℝ) ^ q : ℝ) = (2 : ℝ) ^ (q : ℝ) := (Real.rpow_natCast (2 : ℝ) q).symm
      calc ((2 : ℝ) ^ q) ^ (1 / (2 : ℝ) ^ q)
          = ((2 : ℝ) ^ (q : ℝ)) ^ (1 / (2 : ℝ) ^ q) := by rw [hbase]
        _ = (2 : ℝ) ^ ((q : ℝ) * (1 / (2 : ℝ) ^ q)) := (Real.rpow_mul (by norm_num) _ _).symm
    rw [hrewrite]
    calc (2 : ℝ) ^ ((q : ℝ) * (1 / (2 : ℝ) ^ q))
        ≤ (2 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [mul_one_div, div_le_one h2q_pos]
          exact hq_le
      _ = 2 := Real.rpow_one 2
  have hc_log : ((1 + Real.log (H : ℝ)) ^ q) ^ (1 / (2 : ℝ) ^ q) ≤ 1 + Real.log (H : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    calc (1 + Real.log (H : ℝ)) ^ ((q : ℝ) * (1 / (2 : ℝ) ^ q))
        ≤ (1 + Real.log (H : ℝ)) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          rw [mul_one_div, div_le_one h2q_pos]
          exact hq_le
      _ = 1 + Real.log (H : ℝ) := Real.rpow_one _
  have hc_pref : (2 : ℝ) ^ (2 - 2 / (2 : ℝ) ^ q) ≤ 4 := by
    calc (2 : ℝ) ^ (2 - 2 / (2 : ℝ) ^ q)
        ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) h2q_pos])
      _ = 4 := by norm_num
  have hrpow := Real.rpow_le_rpow (weylAvg_nonneg q H N N K (fLog t)) havg_le (by positivity : 0 ≤ 1 / (2 : ℝ) ^ q)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)] at hrpow
  have hconst_prod : (2 * Real.pi) ^ (1 / (2 : ℝ) ^ q) *
      ((3 : ℝ) ^ (q + 1)) ^ (1 / (2 : ℝ) ^ q) *
      ((2 : ℝ) ^ q) ^ (1 / (2 : ℝ) ^ q) *
      ((1 + Real.log (H : ℝ)) ^ q) ^ (1 / (2 : ℝ) ^ q) ≤ 12 * (1 + Real.log (H : ℝ)) := by
    have h1 : (2 * Real.pi) ^ (1 / (2 : ℝ) ^ q) * ((3 : ℝ) ^ (q + 1)) ^ (1 / (2 : ℝ) ^ q) ≤ 6 := by
      have := mul_le_mul hc_2pi hc_3 (by positivity) (by norm_num)
      linarith
    have h2 : (2 * Real.pi) ^ (1 / (2 : ℝ) ^ q) * ((3 : ℝ) ^ (q + 1)) ^ (1 / (2 : ℝ) ^ q) *
        ((2 : ℝ) ^ q) ^ (1 / (2 : ℝ) ^ q) ≤ 12 := by
      have := mul_le_mul h1 hc_2 (by positivity) (by norm_num)
      linarith
    have h3 := mul_le_mul h2 hc_log (by positivity) (by norm_num)
    linarith
  have hterm2 : (2 : ℝ) ^ (2 - 2 / (2 : ℝ) ^ q) * (weylAvg q H N N K (fLog t)) ^ (1 / (2 : ℝ) ^ q) ≤
      48 * (1 + Real.log (H : ℝ)) *
        ((N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) ^ (1 / (2 : ℝ) ^ q) := by
    have h1 := mul_le_mul hc_pref hrpow (Real.rpow_nonneg (weylAvg_nonneg q H N N K (fLog t)) _) (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right hconst_prod
      (Real.rpow_nonneg (by positivity : 0 ≤ (N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) (1 / (2 : ℝ) ^ q))
    nlinarith
  linarith


lemma log_le_div_exp_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / Real.exp 1 := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx (Real.exp_pos 1))
  rw [Real.log_div hx.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
  linarith

lemma log_sq_le_three_fifths {L : ℝ} (hL1 : 1 ≤ L) : (Real.log L) ^ 2 ≤ (3 / 5 : ℝ) * L := by
  have hL : 0 < L := by linarith
  have hsqrt : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
  have hlog : Real.log L = 2 * Real.log (Real.sqrt L) := by
    rw [Real.log_sqrt hL.le]; ring
  have hle : Real.log (Real.sqrt L) ≤ Real.sqrt L / Real.exp 1 := log_le_div_exp_one hsqrt
  have hlog_nn : 0 ≤ Real.log (Real.sqrt L) :=
    Real.log_nonneg (by rw [Real.one_le_sqrt]; exact hL1)
  have hsq : (Real.log (Real.sqrt L)) ^ 2 ≤ (Real.sqrt L / Real.exp 1) ^ 2 :=
    pow_le_pow_left₀ hlog_nn hle 2
  rw [div_pow, Real.sq_sqrt hL.le] at hsq
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (7 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
  have h4 : 4 * (L / (Real.exp 1) ^ 2) ≤ (3 / 5 : ℝ) * L := by
    have h1 : 4 / (Real.exp 1) ^ 2 ≤ 3 / 5 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (Real.exp_pos 1)) (by norm_num)]
      nlinarith
    calc 4 * (L / (Real.exp 1) ^ 2) = (4 / (Real.exp 1) ^ 2) * L := by ring
      _ ≤ (3 / 5 : ℝ) * L := mul_le_mul_of_nonneg_right h1 hL.le
  rw [hlog]
  nlinarith

lemma factorial_le_pow (q : ℕ) : (q.factorial : ℝ) ≤ (q : ℝ) ^ q := by
  have hnat : q.factorial ≤ q ^ q := by
    induction q with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      apply Nat.mul_le_mul_left
      exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k)
  exact_mod_cast hnat

lemma pow_div_factorial_le_exp (q : ℕ) : (q : ℝ) ^ q / (q.factorial : ℝ) ≤ Real.exp (q : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) q) (q + 1)
  have hsingle : (q : ℝ) ^ q / (q.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (q + 1), (q : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (q : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self q))
  exact hsingle.trans h

lemma three_lt_log_twenty_six : (3 : ℝ) < Real.log 26 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  have h1 : (Real.exp 1) ^ 3 < (28 / 10 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
  norm_num at h1
  linarith

lemma one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

lemma two_lt_log_eight : (2 : ℝ) < Real.log 8 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he : Real.exp 1 < 28 / 10 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  nlinarith [Real.exp_pos 1]

lemma log_50000_lt_eleven : Real.log 50000 < 11 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : Real.exp (11 : ℝ) = (Real.exp 1) ^ 11 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  have h1 : (27 / 10 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  norm_num at h1
  linarith

lemma log_2000_lt_eight : Real.log 2000 < 8 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : Real.exp (8 : ℝ) = (Real.exp 1) ^ 8 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  have h1 : (27 / 10 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  norm_num at h1
  linarith

lemma exp_two_thirds_gt_sixteen_sq {u : ℝ} (hu : 26 ≤ u) :
    16 * u ^ 2 < Real.exp (2 * u / 3) := by
  have hpos : 0 ≤ u / 3 := by linarith
  have hsum := Real.sum_le_exp_of_nonneg hpos 4
  have hterm : (u / 3) ^ 3 / 6 ≤ Real.exp (u / 3) := by
    have hsingle : (u / 3) ^ 3 / ((3 : ℕ).factorial : ℝ) ≤
        ∑ i ∈ Finset.range 4, (u / 3) ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ (u / 3) ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by norm_num))
    norm_num [Nat.factorial] at hsingle
    linarith
  have hsq : ((u / 3) ^ 3 / 6) ^ 2 ≤ (Real.exp (u / 3)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hterm 2
  have hexp : (Real.exp (u / 3)) ^ 2 = Real.exp (2 * u / 3) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp] at hsq
  have hu2 : 676 ≤ u ^ 2 := by nlinarith
  have hu4 : 456976 ≤ u ^ 4 := by
    have : u ^ 4 = (u ^ 2) ^ 2 := by ring
    nlinarith
  have hpoly : 16 * u ^ 2 < ((u / 3) ^ 3 / 6) ^ 2 := by
    have h1 : ((u / 3) ^ 3 / 6) ^ 2 = u ^ 2 * u ^ 4 / 26244 := by ring
    rw [h1]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 26244)]
    nlinarith
  linarith

lemma sum_Ico_dyadic {E : Type*} [AddCommMonoid E] (g : ℕ → E) (M K : ℕ) (hK : K ≤ 2 ^ M) :
    ∑ n ∈ Finset.Ico 1 K, g n =
      ∑ m ∈ Finset.range M, ∑ n ∈ Finset.Ico (2 ^ m) (min (2 ^ (m + 1)) K), g n := by
  induction M generalizing K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    have hle : K ≤ 1 := by simpa using hK
    rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  | succ M ih =>
    rw [Finset.sum_range_succ]
    by_cases hle : K ≤ 2 ^ M
    · rw [ih K hle]
      have hempty : Finset.Ico (2 ^ M) (min (2 ^ (M + 1)) K) = ∅ := by
        rw [Finset.Ico_eq_empty_iff]
        omega
      rw [hempty, Finset.sum_empty, add_zero]
    · have hgt : 2 ^ M < K := not_le.mp hle
      have hmin : min (2 ^ (M + 1)) K = K := min_eq_right hK
      have h1_le : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by norm_num)
      rw [hmin, ← Finset.sum_Ico_consecutive g h1_le hgt.le, ih (2 ^ M) (le_refl _)]
      congr 1
      apply Finset.sum_congr rfl
      intro m hm
      rw [Finset.mem_range] at hm
      have hpow : 2 ^ (m + 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) hm
      have hm1 : min (2 ^ (m + 1)) (2 ^ M) = 2 ^ (m + 1) := min_eq_left hpow
      have hm2 : min (2 ^ (m + 1)) K = 2 ^ (m + 1) := min_eq_left (hpow.trans hgt.le)
      rw [hm1, hm2]

lemma q_choice_bounds {L : ℝ} (hL3 : 3 < L) :
    let LL := Real.log L
    let target := L / (16 * LL ^ 2)
    let q : ℕ := if target ≤ 4 then 2 else Nat.floor (Real.log target / Real.log 2)
    2 ≤ q ∧
      ((2 : ℝ) ^ q ≤ max 4 target) ∧
      (LL / 9 ≤ (q : ℝ) + 1) ∧
      ((q : ℝ) ≤ L) := by
  intro LL target q
  have hLL1 : 1 < LL := one_lt_log_three.trans (Real.log_lt_log (by norm_num) hL3)
  have hLL_pos : 0 < LL := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    split_ifs with h
    · exact le_refl 2
    · have hgt : 4 < target := not_le.mp h
      rw [Nat.le_floor_iff (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)]
      rw [le_div_iff₀ hlog2_pos]
      have h4 : (2 : ℝ) * Real.log 2 = Real.log 4 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      push_cast
      rw [h4]
      exact (Real.log_lt_log (by norm_num) hgt).le
  have h2q_le : (2 : ℝ) ^ q ≤ max 4 target := by
    dsimp only [q]
    split_ifs with h
    · norm_num
    · have hgt : 4 < target := not_le.mp h
      have hfloor_le : ((Nat.floor (Real.log target / Real.log 2) : ℕ) : ℝ) ≤
          Real.log target / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le)
      have hmul : ((Nat.floor (Real.log target / Real.log 2) : ℕ) : ℝ) * Real.log 2 ≤
          Real.log target := (le_div_iff₀ hlog2_pos).mp hfloor_le
      have hexp : Real.exp (((Nat.floor (Real.log target / Real.log 2) : ℕ) : ℝ) * Real.log 2) ≤
          Real.exp (Real.log target) := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log (by linarith)] at hexp
      have hpow : Real.exp (((Nat.floor (Real.log target / Real.log 2) : ℕ) : ℝ) * Real.log 2) =
          (2 : ℝ) ^ Nat.floor (Real.log target / Real.log 2) := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [hpow] at hexp
      exact hexp.trans (le_max_right 4 target)
  have hq_lower : LL / 9 ≤ (q : ℝ) + 1 := by
    by_cases hLL26 : LL ≤ 26
    · have hq_cast : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
      linarith
    · have hLL_gt : 26 < LL := not_le.mp hLL26
      have hexp_L : Real.exp LL = L := Real.exp_log (by linarith)
      have hgt16 : 16 * LL ^ 2 < Real.exp (2 * LL / 3) := exp_two_thirds_gt_sixteen_sq hLL_gt.le
      have htarget_gt : Real.exp (LL / 3) < target := by
        dsimp only [target]
        rw [lt_div_iff₀ (by positivity)]
        have hmul : Real.exp (LL / 3) * (16 * LL ^ 2) < Real.exp (LL / 3) * Real.exp (2 * LL / 3) :=
          mul_lt_mul_of_pos_left hgt16 (Real.exp_pos _)
        have hadd : Real.exp (LL / 3) * Real.exp (2 * LL / 3) = L := by
          rw [← Real.exp_add, show LL / 3 + 2 * LL / 3 = LL by ring, hexp_L]
        linarith
      have htarget_gt4 : 4 < target := by
        have h4lt : (4 : ℝ) < Real.exp (LL / 3) := by
          have h1 : (1 : ℝ) + LL / 3 ≤ Real.exp (LL / 3) := by
            have := Real.add_one_le_exp (LL / 3)
            linarith
          linarith
        linarith
      have hq_eq : q = Nat.floor (Real.log target / Real.log 2) := by
        dsimp only [q]
        rw [if_neg (not_le.mpr htarget_gt4)]
      have hlt_floor : Real.log target / Real.log 2 < (q : ℝ) + 1 := by
        rw [hq_eq]
        exact Nat.lt_floor_add_one _
      have hlog_target : LL / 3 < Real.log target := by
        rwa [Real.lt_log_iff_exp_lt (by linarith)]
      have hdiv_gt : LL / 3 < Real.log target / Real.log 2 := by
        rw [lt_div_iff₀ hlog2_pos]
        nlinarith
      linarith
  have hq_le_L : (q : ℝ) ≤ L := by
    have hq_le_2q : (q : ℝ) ≤ (2 : ℝ) ^ q := by
      have : q ≤ 2 ^ q := Nat.lt_two_pow_self.le
      exact_mod_cast this
    have hmax_le : max 4 target ≤ max 4 L := by
      apply max_le_max_left
      dsimp only [target]
      rw [div_le_iff₀ (by positivity)]
      have h16 : (1 : ℝ) ≤ 16 * LL ^ 2 := by nlinarith
      nlinarith
    by_cases hL4 : L ≤ 4
    · have ht_le4 : target ≤ 4 := by
        dsimp only [target]
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hq_eq2 : q = 2 := by dsimp only [q]; rw [if_pos ht_le4]
      rw [hq_eq2]; norm_num; linarith
    · have : max 4 L = L := max_eq_right (not_le.mp hL4).le
      linarith [h2q_le.trans (hmax_le.trans_eq this)]
  exact ⟨hq2, h2q_le, hq_lower, hq_le_L⟩

private lemma fact_rpow_le_two {q : ℕ} (hq : 2 ≤ q) :
    (q.factorial : ℝ) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) ≤ 4 := by
  have hfact_pos : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  calc (q.factorial : ℝ) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))
      ≤ ((q : ℝ) ^ q) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) :=
        Real.rpow_le_rpow hfact_pos.le (factorial_le_pow q) (by positivity)
    _ = ((q : ℝ) ^ (q : ℝ)) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by rw [Real.rpow_natCast]
    _ = (q : ℝ) ^ ((q : ℝ) * (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))) := by
        rw [← Real.rpow_mul hq_pos.le]
    _ ≤ (q : ℝ) ^ (1 / (2 : ℝ) ^ q) := by
        apply Real.rpow_le_rpow_of_exponent_le hq_ge1
        rw [mul_one_div, div_le_div_iff₀ (by positivity) h2q_pos]
        nlinarith only [hq_pos, h2q_pos]
    _ ≤ (6 * (q : ℝ)) ^ (1 / (2 : ℝ) ^ q) :=
        Real.rpow_le_rpow hq_pos.le (by linarith) (by positivity)
    _ ≤ 4 := six_mul_le_four_pow_two_pow q hq

private lemma weyl_block_subcase2a {q N H : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 8 ≤ t) (hN : 1 ≤ N) (hH : 4 ≤ H)
    (hlogt_gt2 : 2 < Real.log t) (h1logH : 1 + Real.log (H : ℝ) ≤ 3 * Real.log t)
    (hN_gt_N0 : ((4 : ℝ) ^ q * t * (q.factorial : ℝ) / Real.pi) ^ (1 / ((q : ℝ) + 1)) < (N : ℝ))
    (hH_ge : (Real.pi * (N : ℝ) ^ (q + 1) / (t * (q.factorial : ℝ))) ^ (1 / (q : ℝ)) / 2 ≤ (H : ℝ)) :
    (N : ℝ) ^ (1 / (2 : ℝ) ^ q) *
      (4 * (q : ℝ) * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) +
        48 * (1 + Real.log (H : ℝ)) *
          ((N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) ^ (1 / (2 : ℝ) ^ q)) ≤
      6000 * (q : ℝ) * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have htpos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hfact_pos : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_gt1 : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have h2q_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ q := by
    have : 4 ≤ 2 ^ q := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    exact_mod_cast this
  have hq_le_2q : (q : ℝ) ≤ (2 : ℝ) ^ q := by
    have h1 : ((q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast nat_add_one_le_two_pow q hq
    push_cast at h1; linarith
  have htpow_ge1 : 1 ≤ t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) :=
    Real.one_le_rpow ht1 (by positivity)
  let X1 : ℝ := (Real.pi * (N : ℝ) ^ (q + 1) / (t * (q.factorial : ℝ))) ^ (1 / (q : ℝ))
  have hX1_pos : 0 < X1 := Real.rpow_pos_of_pos (by positivity) _
  have hH_inv : (H : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) ≤ (X1 / 2) ^ (-(1 / (2 : ℝ) ^ q)) := by
    rw [Real.rpow_neg hHpos.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hH_ge (by positivity))
  have hX1_inv : (X1 / 2) ^ (-(1 / (2 : ℝ) ^ q)) =
      (2 : ℝ) ^ (1 / (2 : ℝ) ^ q) *
        (t * (q.factorial : ℝ) / Real.pi) ^ (1 / ((q : ℝ) * (2 : ℝ) ^ q)) *
        (N : ℝ) ^ (-(((q : ℝ) + 1) / ((q : ℝ) * (2 : ℝ) ^ q))) := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
      Real.div_rpow (by norm_num) hX1_pos.le, div_eq_mul_inv]
    dsimp only [X1]
    rw [← Real.rpow_mul (by positivity), one_div_mul_one_div,
      ← Real.inv_rpow (by positivity), inv_div]
    have hsplit : t * (q.factorial : ℝ) / (Real.pi * (N : ℝ) ^ (q + 1)) =
        (t * (q.factorial : ℝ) / Real.pi) * ((N : ℝ) ^ (q + 1))⁻¹ := by ring
    rw [hsplit, Real.mul_rpow (by positivity) (by positivity),
      Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
      ← Real.rpow_natCast (N : ℝ) (q + 1), ← Real.rpow_mul hNpos.le]
    push_cast
    have he2 : ((q : ℝ) + 1) * -(1 / ((q : ℝ) * (2 : ℝ) ^ q)) =
        -(((q : ℝ) + 1) / ((q : ℝ) * (2 : ℝ) ^ q)) := by ring
    rw [he2]
    ring
  have hcombN : (N : ℝ) ^ (1 / (2 : ℝ) ^ q) *
      (N : ℝ) ^ (-(((q : ℝ) + 1) / ((q : ℝ) * (2 : ℝ) ^ q))) =
      (N : ℝ) ^ (-(1 / ((q : ℝ) * (2 : ℝ) ^ q))) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    field_simp [hqpos.ne', h2q_pos.ne']
    ring
  have hN_inv : (N : ℝ) ^ (-(1 / ((q : ℝ) * (2 : ℝ) ^ q))) ≤
      (t * (q.factorial : ℝ) / Real.pi) ^ (-(1 / ((q : ℝ) * ((q : ℝ) + 1) * (2 : ℝ) ^ q))) := by
    have hN0_ge : (t * (q.factorial : ℝ) / Real.pi) ^ (1 / ((q : ℝ) + 1)) ≤
        ((4 : ℝ) ^ q * t * (q.factorial : ℝ) / Real.pi) ^ (1 / ((q : ℝ) + 1)) := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      apply div_le_div_of_nonneg_right _ hpi.le
      have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ q := one_le_pow₀ (by norm_num)
      have htf : 0 < t * (q.factorial : ℝ) := mul_pos htpos hfact_pos
      nlinarith only [h4ge1, htf]
    have hleN : (t * (q.factorial : ℝ) / Real.pi) ^ (1 / ((q : ℝ) + 1)) ≤ (N : ℝ) :=
      hN0_ge.trans hN_gt_N0.le
    rw [Real.rpow_neg hNpos.le, Real.rpow_neg (by positivity)]
    have hpow_eq : ((t * (q.factorial : ℝ) / Real.pi) ^ (1 / ((q : ℝ) + 1))) ^ (1 / ((q : ℝ) * (2 : ℝ) ^ q)) =
        (t * (q.factorial : ℝ) / Real.pi) ^ (1 / ((q : ℝ) * ((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_one_div]
      congr 2; ring
    rw [← hpow_eq]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) hleN (by positivity))
  have hbase_comb : (t * (q.factorial : ℝ) / Real.pi) ^ (1 / ((q : ℝ) * (2 : ℝ) ^ q)) *
      (t * (q.factorial : ℝ) / Real.pi) ^ (-(1 / ((q : ℝ) * ((q : ℝ) + 1) * (2 : ℝ) ^ q))) =
      (t * (q.factorial : ℝ) / Real.pi) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    have hq1_ne : ((q : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hqpos.ne', hq1_ne, h2q_pos.ne']
    ring
  have hbase_le : (t * (q.factorial : ℝ) / Real.pi) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) ≤
      4 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
    have h1 : t * (q.factorial : ℝ) / Real.pi ≤ t * (q.factorial : ℝ) :=
      div_le_self (by positivity) hpi_gt1.le
    calc (t * (q.factorial : ℝ) / Real.pi) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))
        ≤ (t * (q.factorial : ℝ)) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) *
            (q.factorial : ℝ) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) :=
          Real.mul_rpow htpos.le hfact_pos.le
      _ ≤ t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) * 4 :=
          mul_le_mul_of_nonneg_left (fact_rpow_le_two hq) (by positivity)
      _ = 4 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by ring
  have h2pow_le : (2 : ℝ) ^ (1 / (2 : ℝ) ^ q) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / (2 : ℝ) ^ q) ≤ (2 : ℝ) ^ (1 : ℝ) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          rw [div_le_one h2q_pos]; linarith
      _ = 2 := Real.rpow_one 2
  have hT1 : (N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (4 * (q : ℝ) * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ q))) ≤
      128 * (q : ℝ) * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
    calc (N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (4 * (q : ℝ) * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ q)))
        ≤ (N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (4 * (q : ℝ) * (X1 / 2) ^ (-(1 / (2 : ℝ) ^ q))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_inv (by positivity)) (by positivity)
      _ = 4 * (q : ℝ) * (2 : ℝ) ^ (1 / (2 : ℝ) ^ q) *
            ((t * (q.factorial : ℝ) / Real.pi) ^ (1 / ((q : ℝ) * (2 : ℝ) ^ q)) *
              ((N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (N : ℝ) ^ (-(((q : ℝ) + 1) / ((q : ℝ) * (2 : ℝ) ^ q))))) := by
          rw [hX1_inv]; ring
      _ = 4 * (q : ℝ) * (2 : ℝ) ^ (1 / (2 : ℝ) ^ q) *
            ((t * (q.factorial : ℝ) / Real.pi) ^ (1 / ((q : ℝ) * (2 : ℝ) ^ q)) *
              (N : ℝ) ^ (-(1 / ((q : ℝ) * (2 : ℝ) ^ q)))) := by rw [hcombN]
      _ ≤ 4 * (q : ℝ) * 2 *
            ((t * (q.factorial : ℝ) / Real.pi) ^ (1 / ((q : ℝ) * (2 : ℝ) ^ q)) *
              (t * (q.factorial : ℝ) / Real.pi) ^ (-(1 / ((q : ℝ) * ((q : ℝ) + 1) * (2 : ℝ) ^ q)))) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left h2pow_le (by positivity)
          · exact mul_le_mul_of_nonneg_left hN_inv (by positivity)
          · positivity
          · positivity
      _ = 8 * (q : ℝ) * (t * (q.factorial : ℝ) / Real.pi) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
          rw [hbase_comb]; ring
      _ ≤ 8 * (q : ℝ) * (4 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))) :=
          mul_le_mul_of_nonneg_left hbase_le (by positivity)
      _ ≤ 128 * (q : ℝ) * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
          have : 0 ≤ (q : ℝ) * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by positivity
          linarith
  have hT2 : (N : ℝ) ^ (1 / (2 : ℝ) ^ q) *
      (48 * (1 + Real.log (H : ℝ)) *
        ((N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) ^ (1 / (2 : ℝ) ^ q)) ≤
      288 * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
    have hHq_ge : (Real.pi * (N : ℝ) ^ (q + 1)) / ((2 : ℝ) ^ q * t * (q.factorial : ℝ)) ≤ (H : ℝ) ^ q := by
      have h1 : (X1 / 2) ^ q ≤ (H : ℝ) ^ q := pow_le_pow_left₀ (by positivity) hH_ge q
      have hX1q : X1 ^ q = Real.pi * (N : ℝ) ^ (q + 1) / (t * (q.factorial : ℝ)) := by
        dsimp only [X1]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hqpos.ne', Real.rpow_one]
      rw [div_pow, hX1q] at h1
      have heq : Real.pi * (N : ℝ) ^ (q + 1) / (t * (q.factorial : ℝ)) / (2 : ℝ) ^ q =
          Real.pi * (N : ℝ) ^ (q + 1) / ((2 : ℝ) ^ q * t * (q.factorial : ℝ)) := by ring
      linarith
    have hfrac_le : (N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ)) ≤ (2 : ℝ) ^ q / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hNpos]
      have hmul := mul_le_mul_of_nonneg_right hHq_ge (by positivity : 0 ≤ t * (q.factorial : ℝ))
      have hrhs : Real.pi * (N : ℝ) ^ (q + 1) / ((2 : ℝ) ^ q * t * (q.factorial : ℝ)) *
          (t * (q.factorial : ℝ)) = Real.pi * (N : ℝ) ^ (q + 1) / (2 : ℝ) ^ q := by
        field_simp [h2q_pos.ne', htpos.ne', hfact_pos.ne']
      rw [hrhs] at hmul
      have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ (2 : ℝ) ^ q)
      rw [mul_div_cancel₀ _ h2q_pos.ne'] at hmul2
      have hpiN : (N : ℝ) ^ q * (N : ℝ) ≤ Real.pi * (N : ℝ) ^ (q + 1) := by
        rw [pow_succ]
        have hNq1 : 0 < (N : ℝ) ^ q * (N : ℝ) := by positivity
        nlinarith only [hpi_gt1, hNq1]
      linarith
    have hrpow_le : ((N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) ^ (1 / (2 : ℝ) ^ q) ≤
        2 * (N : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hfrac_le (by positivity : 0 ≤ 1 / (2 : ℝ) ^ q)
      have hrhs_eq : ((2 : ℝ) ^ q / (N : ℝ)) ^ (1 / (2 : ℝ) ^ q) =
          ((2 : ℝ) ^ q) ^ (1 / (2 : ℝ) ^ q) * (N : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) := by
        rw [Real.div_rpow (by positivity) hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
      rw [hrhs_eq] at h1
      have hc2 : ((2 : ℝ) ^ q) ^ (1 / (2 : ℝ) ^ q) ≤ 2 := by
        have hbase : ((2 : ℝ) ^ q : ℝ) = (2 : ℝ) ^ (q : ℝ) := (Real.rpow_natCast (2 : ℝ) q).symm
        have hr : ((2 : ℝ) ^ q) ^ (1 / (2 : ℝ) ^ q) = (2 : ℝ) ^ ((q : ℝ) * (1 / (2 : ℝ) ^ q)) := by
          calc ((2 : ℝ) ^ q) ^ (1 / (2 : ℝ) ^ q)
              = ((2 : ℝ) ^ (q : ℝ)) ^ (1 / (2 : ℝ) ^ q) := by rw [hbase]
            _ = (2 : ℝ) ^ ((q : ℝ) * (1 / (2 : ℝ) ^ q)) := (Real.rpow_mul (by norm_num) _ _).symm
        rw [hr]
        calc (2 : ℝ) ^ ((q : ℝ) * (1 / (2 : ℝ) ^ q))
            ≤ (2 : ℝ) ^ (1 : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              rw [mul_one_div, div_le_one h2q_pos]; exact hq_le_2q
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right hc2 (by positivity))
    have hcancel : (N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (N : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) = 1 := by
      rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]
    calc (N : ℝ) ^ (1 / (2 : ℝ) ^ q) *
          (48 * (1 + Real.log (H : ℝ)) *
            ((N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) ^ (1 / (2 : ℝ) ^ q))
        ≤ (N : ℝ) ^ (1 / (2 : ℝ) ^ q) *
          (48 * (3 * Real.log t) * (2 * (N : ℝ) ^ (-(1 / (2 : ℝ) ^ q)))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul (by linarith) hrpow_le (by positivity) (by linarith)
      _ = 288 * Real.log t * ((N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (N : ℝ) ^ (-(1 / (2 : ℝ) ^ q))) := by ring
      _ = 288 * Real.log t := by rw [hcancel, mul_one]
      _ ≤ 288 * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
          nlinarith only [hlogt_gt2, htpow_ge1]
  rw [mul_add]
  have hcoeff : 128 * (q : ℝ) + 288 * Real.log t ≤ 6000 * (q : ℝ) * Real.log t := by
    nlinarith only [hq2r, hlogt_gt2]
  have hsum := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)))
  linarith

private lemma weyl_block_subcase2b {q N H : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 8 ≤ t) (hN : 1 ≤ N) (hH : 4 ≤ H)
    (hlogt_gt2 : 2 < Real.log t) (h1logH : 1 + Real.log (H : ℝ) ≤ 3 * Real.log t)
    (hN_le : (N : ℝ) ≤ 2 * t ^ (1 + 1 / ((q : ℝ) + 1)))
    (hH_ge : (N : ℝ) / (6 * (q : ℝ)) ≤ (H : ℝ)) :
    (N : ℝ) ^ (1 / (2 : ℝ) ^ q) *
      (4 * (q : ℝ) * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) +
        48 * (1 + Real.log (H : ℝ)) *
          ((N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) ^ (1 / (2 : ℝ) ^ q)) ≤
      6000 * (q : ℝ) * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have htpos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hfact_pos : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have h2q_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ q := by
    have : 4 ≤ 2 ^ q := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    exact_mod_cast this
  have hq_le_2q : (q : ℝ) ≤ (2 : ℝ) ^ q := by
    have h1 : ((q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast nat_add_one_le_two_pow q hq
    push_cast at h1; linarith
  have htpow_ge1 : 1 ≤ t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) :=
    Real.one_le_rpow ht1 (by positivity)
  have hT1 : (N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (4 * (q : ℝ) * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ q))) ≤
      16 * (q : ℝ) * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
    have hH_inv : (H : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) ≤ ((N : ℝ) / (6 * (q : ℝ))) ^ (-(1 / (2 : ℝ) ^ q)) := by
      rw [Real.rpow_neg hHpos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) hH_ge (by positivity))
    have hdiv : ((N : ℝ) / (6 * (q : ℝ))) ^ (-(1 / (2 : ℝ) ^ q)) =
        (6 * (q : ℝ)) ^ (1 / (2 : ℝ) ^ q) * (N : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) := by
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div,
        Real.div_rpow (by positivity) hNpos.le, div_eq_mul_inv, ← Real.rpow_neg hNpos.le]
    have hcancel : (N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (N : ℝ) ^ (-(1 / (2 : ℝ) ^ q)) = 1 := by
      rw [← Real.rpow_add hNpos, add_neg_cancel, Real.rpow_zero]
    calc (N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (4 * (q : ℝ) * (H : ℝ) ^ (-(1 / (2 : ℝ) ^ q)))
        ≤ (N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (4 * (q : ℝ) * ((6 * (q : ℝ)) ^ (1 / (2 : ℝ) ^ q) * (N : ℝ) ^ (-(1 / (2 : ℝ) ^ q)))) := by
          rw [← hdiv]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hH_inv (by positivity)) (by positivity)
      _ = 4 * (q : ℝ) * (6 * (q : ℝ)) ^ (1 / (2 : ℝ) ^ q) *
            ((N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (N : ℝ) ^ (-(1 / (2 : ℝ) ^ q))) := by ring
      _ = 4 * (q : ℝ) * (6 * (q : ℝ)) ^ (1 / (2 : ℝ) ^ q) := by rw [hcancel, mul_one]
      _ ≤ 4 * (q : ℝ) * 4 := mul_le_mul_of_nonneg_left (six_mul_le_four_pow_two_pow q hq) (by positivity)
      _ ≤ 16 * (q : ℝ) * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by nlinarith only [hqpos, htpow_ge1]
  have hT2 : (N : ℝ) ^ (1 / (2 : ℝ) ^ q) *
      (48 * (1 + Real.log (H : ℝ)) *
        ((N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) ^ (1 / (2 : ℝ) ^ q)) ≤
      5200 * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
    have hHq_ge : (N : ℝ) ^ q / (6 * (q : ℝ)) ^ q ≤ (H : ℝ) ^ q := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (by positivity) hH_ge q
    have hfrac_le : (N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ)) ≤
        (6 * Real.exp 1) ^ q / t := by
      have h1 : (N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ)) ≤
          (6 * (q : ℝ)) ^ q / (t * (q.factorial : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hHq_ge (by positivity : 0 ≤ (6 * (q : ℝ)) ^ q * t * (q.factorial : ℝ))
        have hsimp : (N : ℝ) ^ q / (6 * (q : ℝ)) ^ q * ((6 * (q : ℝ)) ^ q * t * (q.factorial : ℝ)) =
            (N : ℝ) ^ q * (t * (q.factorial : ℝ)) := by
          have hne : (6 * (q : ℝ)) ^ q ≠ 0 := by positivity
          field_simp [hne]
        rw [hsimp] at hmul
        linarith
      have h2 : (6 * (q : ℝ)) ^ q / (t * (q.factorial : ℝ)) ≤ (6 * Real.exp 1) ^ q / t := by
        have hexp := pow_div_factorial_le_exp q
        have hexp_eq : Real.exp (q : ℝ) = (Real.exp 1) ^ q := by
          rw [← Real.exp_nat_mul]; simp
        rw [hexp_eq] at hexp
        rw [mul_pow, mul_pow]
        have hmul := mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (6 : ℝ) ^ q)
        have hdiv := div_le_div_of_nonneg_right hmul htpos.le
        have hlhs : (6 : ℝ) ^ q * ((q : ℝ) ^ q / (q.factorial : ℝ)) / t =
            (6 : ℝ) ^ q * (q : ℝ) ^ q / (t * (q.factorial : ℝ)) := by ring
        linarith
      exact h1.trans h2
    have h6e : ((6 * Real.exp 1) ^ q) ^ (1 / (2 : ℝ) ^ q) ≤ 18 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hbase_ge1 : (1 : ℝ) ≤ 6 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hle1 : (6 * Real.exp 1) ^ ((q : ℝ) * (1 / (2 : ℝ) ^ q)) ≤ (6 * Real.exp 1) ^ (1 : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hbase_ge1
        rw [mul_one_div, div_le_one h2q_pos]; exact hq_le_2q
      rw [Real.rpow_one] at hle1
      have he3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    have hNt : ((N : ℝ) / t) ^ (1 / (2 : ℝ) ^ q) ≤ 2 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
      have hdiv : (N : ℝ) / t ≤ 2 * t ^ (1 / ((q : ℝ) + 1)) := by
        rw [div_le_iff₀ htpos]
        have hsplit : t ^ (1 + 1 / ((q : ℝ) + 1)) = t ^ (1 / ((q : ℝ) + 1)) * t := by
          rw [Real.rpow_add htpos, Real.rpow_one]; ring
        linarith
      have h1 := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / (2 : ℝ) ^ q)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul htpos.le, one_div_mul_one_div] at h1
      have h2le : (2 : ℝ) ^ (1 / (2 : ℝ) ^ q) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / (2 : ℝ) ^ q) ≤ (2 : ℝ) ^ (1 : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
              rw [div_le_one h2q_pos]; linarith
          _ = 2 := Real.rpow_one 2
      exact h1.trans (mul_le_mul_of_nonneg_right h2le (by positivity))
    have hrpow_le : (N : ℝ) ^ (1 / (2 : ℝ) ^ q) *
        ((N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) ^ (1 / (2 : ℝ) ^ q) ≤
        36 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
      have h1 := Real.rpow_le_rpow (by positivity) hfrac_le (by positivity : 0 ≤ 1 / (2 : ℝ) ^ q)
      rw [Real.div_rpow (by positivity) htpos.le] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hNpos.le (1 / (2 : ℝ) ^ q))
      have hrearr : (N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (((6 * Real.exp 1) ^ q) ^ (1 / (2 : ℝ) ^ q) / t ^ (1 / (2 : ℝ) ^ q)) =
          ((6 * Real.exp 1) ^ q) ^ (1 / (2 : ℝ) ^ q) * ((N : ℝ) / t) ^ (1 / (2 : ℝ) ^ q) := by
        rw [Real.div_rpow hNpos.le htpos.le]; ring
      rw [hrearr] at h2
      have h3 := mul_le_mul h6e hNt (by positivity) (by norm_num)
      linarith
    calc (N : ℝ) ^ (1 / (2 : ℝ) ^ q) *
          (48 * (1 + Real.log (H : ℝ)) *
            ((N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) ^ (1 / (2 : ℝ) ^ q))
        = (48 * (1 + Real.log (H : ℝ))) *
            ((N : ℝ) ^ (1 / (2 : ℝ) ^ q) *
              ((N : ℝ) ^ q / ((H : ℝ) ^ q * t * (q.factorial : ℝ))) ^ (1 / (2 : ℝ) ^ q)) := by ring
      _ ≤ (48 * (3 * Real.log t)) * (36 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))) :=
          mul_le_mul (by linarith) hrpow_le (by positivity) (by linarith)
      _ = 5184 * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by ring
      _ ≤ 5200 * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
          have : 0 ≤ Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by positivity
          linarith
  rw [mul_add]
  have hcoeff : 16 * (q : ℝ) + 5200 * Real.log t ≤ 6000 * (q : ℝ) * Real.log t := by
    nlinarith only [hq2r, hlogt_gt2]
  have hsum := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)))
  linarith

lemma weyl_block_scaled_le {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 8 ≤ t)
    {N K : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K) (hKN : K ≤ 2 * N)
    (hN_le : (N : ℝ) ≤ 2 * t ^ (1 + 1 / ((q : ℝ) + 1))) :
    (N : ℝ) ^ (1 / (2 : ℝ) ^ q) * ((1 / (N : ℝ)) * ‖∑ n ∈ Finset.Ico N K, eC (fLog t n)‖) ≤
      6000 * (q : ℝ) * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htpos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hfact_pos : (0 : ℝ) < (q.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos q
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpi_gt1 : 1 < Real.pi := by linarith [Real.pi_gt_three]
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hlogt_gt2 : 2 < Real.log t := two_lt_log_eight.trans_le (Real.log_le_log (by norm_num) ht)
  have htpow_ge1 : 1 ≤ t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) :=
    Real.one_le_rpow ht1 (by positivity)
  let N0 : ℝ := ((4 : ℝ) ^ q * t * (q.factorial : ℝ) / Real.pi) ^ (1 / ((q : ℝ) + 1))
  have hN0_pos : 0 < N0 := Real.rpow_pos_of_pos (by positivity) _
  have hN0_rpow : N0 ^ (1 / (2 : ℝ) ^ q) ≤ 16 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
    dsimp only [N0]
    rw [← Real.rpow_mul (by positivity), one_div_mul_one_div]
    have hbase : (4 : ℝ) ^ q * t * (q.factorial : ℝ) / Real.pi ≤ (4 : ℝ) ^ q * t * (q.factorial : ℝ) :=
      div_le_self (by positivity) hpi_gt1.le
    have h1 := Real.rpow_le_rpow (by positivity) hbase (by positivity : 0 ≤ 1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))
    rw [Real.mul_rpow (by positivity) hfact_pos.le, Real.mul_rpow (by positivity) htpos.le] at h1
    have h4q : ((4 : ℝ) ^ q) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) ≤ 4 := by
      rw [← Real.rpow_natCast (4 : ℝ) q, ← Real.rpow_mul (by norm_num)]
      calc (4 : ℝ) ^ ((q : ℝ) * (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)))
          ≤ (4 : ℝ) ^ (1 : ℝ) := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            rw [mul_one_div, div_le_one (by positivity)]
            have h1' : (q : ℝ) ≤ (2 : ℝ) ^ q := by
              have := nat_add_one_le_two_pow q hq
              have hcast : ((q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast this
              push_cast at hcast; linarith
            nlinarith only [hqpos, h1', h2q_pos]
        _ = 4 := Real.rpow_one 4
    have hfact_le : (q.factorial : ℝ) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) ≤ 4 :=
      fact_rpow_le_two hq
    have hprod : ((4 : ℝ) ^ q) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) *
        t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) *
        (q.factorial : ℝ) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) ≤
        4 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) * 4 := by
      have ha := mul_le_mul_of_nonneg_right h4q (by positivity : 0 ≤ t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)))
      exact mul_le_mul ha hfact_le (by positivity) (by positivity)
    linarith
  by_cases hsmall : (N : ℝ) ≤ max N0 (8 * (q : ℝ) + 4)
  · have htriv : (1 / (N : ℝ)) * ‖∑ n ∈ Finset.Ico N K, eC (fLog t n)‖ ≤ 1 := by
      have hnorm : ‖∑ n ∈ Finset.Ico N K, eC (fLog t n)‖ ≤ (N : ℝ) := by
        calc ‖∑ n ∈ Finset.Ico N K, eC (fLog t n)‖
            ≤ ∑ n ∈ Finset.Ico N K, ‖eC (fLog t n)‖ := norm_sum_le _ _
          _ = ((Finset.Ico N K).card : ℝ) := by simp [norm_eC]
          _ ≤ (N : ℝ) := by rw [Nat.card_Ico]; exact_mod_cast (show K - N ≤ N by omega)
      have hmul := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 1 / (N : ℝ))
      rwa [one_div_mul_cancel hNpos.ne'] at hmul
    have hNpow : (N : ℝ) ^ (1 / (2 : ℝ) ^ q) ≤ 16 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
      rcases le_max_iff.mp hsmall with h1 | h2
      · exact (Real.rpow_le_rpow hNpos.le h1 (by positivity)).trans hN0_rpow
      · calc (N : ℝ) ^ (1 / (2 : ℝ) ^ q)
            ≤ (8 * (q : ℝ) + 4) ^ (1 / (2 : ℝ) ^ q) := Real.rpow_le_rpow hNpos.le h2 (by positivity)
          _ ≤ 4 := eight_mul_add_four_rpow_le q hq
          _ ≤ 16 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by linarith
    have hprod := mul_le_mul_of_nonneg_left htriv (Real.rpow_nonneg hNpos.le (1 / (2 : ℝ) ^ q))
    rw [mul_one] at hprod
    have hbig : 16 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) ≤
        6000 * (q : ℝ) * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith only [hq2r, hlogt_gt2]
    exact hprod.trans (hNpow.trans hbig)
  · have hgt : max N0 (8 * (q : ℝ) + 4) < (N : ℝ) := not_le.mp hsmall
    have hN_gt_N0 : N0 < (N : ℝ) := (le_max_left _ _).trans_lt hgt
    have hN_gt_8q : 8 * (q : ℝ) + 4 < (N : ℝ) := (le_max_right _ _).trans_lt hgt
    let X1 : ℝ := (Real.pi * (N : ℝ) ^ (q + 1) / (t * (q.factorial : ℝ))) ^ (1 / (q : ℝ))
    let X2 : ℝ := ((N : ℝ) - 2) / (2 * (q : ℝ))
    let X : ℝ := min X1 X2
    have hX1_gt4 : 4 < X1 := by
      have hpow : N0 ^ ((q : ℝ) + 1) < (N : ℝ) ^ ((q : ℝ) + 1) :=
        Real.rpow_lt_rpow hN0_pos.le hN_gt_N0 (by positivity)
      have hN0_pow : N0 ^ ((q : ℝ) + 1) = (4 : ℝ) ^ q * t * (q.factorial : ℝ) / Real.pi := by
        dsimp only [N0]
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity : ((q : ℝ) + 1) ≠ 0),
          Real.rpow_one]
      rw [hN0_pow, show ((q : ℝ) + 1) = ((q + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast] at hpow
      have hratio : (4 : ℝ) ^ q < Real.pi * (N : ℝ) ^ (q + 1) / (t * (q.factorial : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        rw [div_lt_iff₀ hpi] at hpow
        linarith
      have h4_eq : (4 : ℝ) = ((4 : ℝ) ^ q) ^ (1 / (q : ℝ)) := by
        rw [← Real.rpow_natCast (4 : ℝ) q, ← Real.rpow_mul (by norm_num),
          mul_one_div_cancel hqpos.ne', Real.rpow_one]
      rw [h4_eq]
      exact Real.rpow_lt_rpow (by positivity) hratio (by positivity)
    have hX2_gt4 : 4 < X2 := by
      dsimp only [X2]; rw [lt_div_iff₀ (by positivity)]; linarith
    have hX_gt4 : 4 < X := lt_min hX1_gt4 hX2_gt4
    let H : ℕ := Nat.floor X
    have hH4 : 4 ≤ H := Nat.le_floor hX_gt4.le
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hH_le_X : (H : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hH_ge_halfX : X / 2 ≤ (H : ℝ) := by
      have h1 : X - 1 < (H : ℝ) := Nat.sub_one_lt_floor X
      linarith
    have hqH : q * H + 2 ≤ N := by
      have h1 : (H : ℝ) ≤ X2 := hH_le_X.trans (min_le_right _ _)
      dsimp only [X2] at h1
      rw [le_div_iff₀ (by positivity)] at h1
      have h2 : ((q * H + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    have hH_up : (H : ℝ) ^ q * t * (q.factorial : ℝ) / (2 * Real.pi * (N : ℝ) ^ (q + 1)) ≤ 1 / 2 := by
      have h1 : (H : ℝ) ≤ X1 := hH_le_X.trans (min_le_left _ _)
      have h2 : (H : ℝ) ^ q ≤ X1 ^ q := pow_le_pow_left₀ hHpos.le h1 q
      have hX1q : X1 ^ q = Real.pi * (N : ℝ) ^ (q + 1) / (t * (q.factorial : ℝ)) := by
        dsimp only [X1]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hqpos.ne', Real.rpow_one]
      rw [hX1q, le_div_iff₀ (by positivity)] at h2
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hweyl := weyl_log_exp_sum hq ht hN hNK hKN hH4 hqH hH_up
    have hmulN := mul_le_mul_of_nonneg_left hweyl (Real.rpow_nonneg hNpos.le (1 / (2 : ℝ) ^ q))
    have h1logH : 1 + Real.log (H : ℝ) ≤ 3 * Real.log t := by
      have hH_le_N : (H : ℝ) ≤ (N : ℝ) := by
        have : H ≤ N := by nlinarith
        exact_mod_cast this
      have hN_le_t2 : (N : ℝ) ≤ 2 * t ^ (4 / 3 : ℝ) := by
        calc (N : ℝ) ≤ 2 * t ^ (1 + 1 / ((q : ℝ) + 1)) := hN_le
          _ ≤ 2 * t ^ (4 / 3 : ℝ) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply Real.rpow_le_rpow_of_exponent_le ht1
              have hinv : 1 / ((q : ℝ) + 1) ≤ 1 / 3 :=
                one_div_le_one_div_of_le (by norm_num) (by linarith)
              linarith
      have hlogH : Real.log (H : ℝ) ≤ Real.log (2 * t ^ (4 / 3 : ℝ)) :=
        Real.log_le_log hHpos (hH_le_N.trans hN_le_t2)
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos htpos _).ne',
        Real.log_rpow htpos] at hlogH
      have hlog2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      linarith
    by_cases hcase : X1 ≤ X2
    · have hH_ge : X1 / 2 ≤ (H : ℝ) := by
        have hXeq : X = X1 := min_eq_left hcase
        linarith
      exact hmulN.trans (weyl_block_subcase2a hq ht hN hH4 hlogt_gt2 h1logH hN_gt_N0 hH_ge)
    · have hX2_lt : X2 < X1 := not_le.mp hcase
      have hXeq : X = X2 := min_eq_right hX2_lt.le
      have hX2_ge : (N : ℝ) / (3 * (q : ℝ)) ≤ X2 := by
        dsimp only [X2]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [hN_gt_8q, hq2r]
      have hH_ge : (N : ℝ) / (6 * (q : ℝ)) ≤ (H : ℝ) := by
        have h1 : X2 / 2 ≤ (H : ℝ) := by linarith
        have h2 : (N : ℝ) / (6 * (q : ℝ)) = (N : ℝ) / (3 * (q : ℝ)) / 2 := by ring
        linarith
      exact hmulN.trans (weyl_block_subcase2b hq ht hN hH4 hlogt_gt2 h1logH hN_le hH_ge)

/- ### Section 7: Truncated Euler-Maclaurin and Littlewood's growth bound for `riemannZeta` -/

private lemma cTerm_eval (k : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    s * cTerm k s =
      (((k + 1 : ℝ) : ℂ) ^ (1 - s) - ((k + 2 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) -
        ((k + 2 : ℝ) : ℂ) ^ (-s) := by
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have hsubne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have h1sne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  let a : ℝ := (k + 1 : ℝ)
  let F : ℝ → ℂ := fun x ↦ -((x : ℂ) ^ (1 - s)) / (s - 1) + (a : ℂ) * (x : ℂ) ^ (-s) / s
  let f : ℝ → ℂ := fun x ↦ ((x - a : ℝ) : ℂ) / (x : ℂ) ^ (s + 1)
  have hle : (k + 1 : ℝ) ≤ (k + 2 : ℝ) := by linarith
  have hderiv : ∀ x ∈ uIcc (k + 1 : ℝ) (k + 2 : ℝ), HasDerivAt F (f x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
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
    have hF := ((hp1.neg).div_const (s - 1)).add (((hp2.const_mul (a : ℂ)).div_const s))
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
  have hcont : ContinuousOn f (uIcc (k + 1 : ℝ) (k + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine ContinuousOn.div (by fun_prop) ?_ ?_
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (s + 1) (Or.inr ?_)
      exact (show (0 : ℝ) < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]).ne'
    · intro x hx h0
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
      have hn0 : ‖(x : ℂ) ^ (s + 1)‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hck : cTerm k s = F (k + 2 : ℝ) - F (k + 1 : ℝ) := hftc
  rw [hck]
  dsimp only [F, a]
  have h1ne : ((k + 1 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < (k + 1 : ℝ)).ne'
  have h2ne : ((k + 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < (k + 2 : ℝ)).ne'
  have hp1 : ((k + 1 : ℝ) : ℂ) ^ (1 - s) = ((k + 1 : ℝ) : ℂ) * ((k + 1 : ℝ) : ℂ) ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ h1ne, Complex.cpow_one]
  have hp2 : ((k + 2 : ℝ) : ℂ) ^ (1 - s) = ((k + 2 : ℝ) : ℂ) * ((k + 2 : ℝ) : ℂ) ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ h2ne, Complex.cpow_one]
  rw [hp1, hp2]
  push_cast
  field_simp [hsne, hsubne]
  ring

private lemma summable_cTerm {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n : ℕ ↦ cTerm n s) := by
  have hmaj := hasSum_majTerm hs
  exact Summable.of_norm <|
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cTerm_le hs (le_refl _)) hmaj.summable

private lemma riemannZeta_eq_finSum_add_tail (M : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Finset.Ico 1 (M + 2), ((n : ℝ) : ℂ) ^ (-s)) +
        ((M + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) -
        s * ∑' k : ℕ, cTerm (k + M) s := by
  have hsubne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  induction M with
  | zero =>
    rw [riemannZeta_eq_eulerMaclaurin hs hs1]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.sum_singleton]
    simp only [Nat.cast_one, Complex.ofReal_one, Complex.one_cpow, Nat.cast_zero, zero_add,
      add_zero]
    dsimp only [cTermTSum]
    field_simp [hsubne]
    ring
  | succ M ih =>
    rw [ih]
    have hshift_sum : Summable (fun k : ℕ ↦ cTerm (k + M) s) :=
      (summable_nat_add_iff M).mpr (summable_cTerm hs)
    have hsplit : ∑' k : ℕ, cTerm (k + M) s =
        cTerm M s + ∑' k : ℕ, cTerm (k + (M + 1)) s := by
      have h := hshift_sum.tsum_eq_zero_add
      simpa only [zero_add, Nat.add_assoc, Nat.add_comm 1 M] using h
    rw [hsplit, mul_add, cTerm_eval M hs hs1]
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ M + 2)]
    push_cast
    have hcast2 : ((M : ℂ) + 1 + 1) = (M : ℂ) + 2 := by ring
    rw [hcast2]
    ring

private lemma norm_cTerm_tail_le (M : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖∑' k : ℕ, cTerm (k + M) s‖ ≤ (1 / (2 * s.re)) * (M + 1 : ℝ) ^ (-s.re) := by
  have hmaj := hasSum_majTerm hs
  have hpart : ∀ n : ℕ, ∑ k ∈ Finset.range n, majTerm s.re k =
      (1 / (2 * s.re)) * (1 - (n + 1 : ℝ) ^ (-s.re)) := by
    intro n
    induction n with
    | zero => simp [majTerm]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [majTerm]
      push_cast
      ring
  have hmaj_shift : Summable (fun k : ℕ ↦ majTerm s.re (k + M)) :=
    (summable_nat_add_iff M).mpr hmaj.summable
  have hnorm_le : ∀ k : ℕ, ‖cTerm (k + M) s‖ ≤ majTerm s.re (k + M) :=
    fun k ↦ norm_cTerm_le hs (le_refl _) (k + M)
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖cTerm (k + M) s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm_le hmaj_shift
  have hsplit := hmaj.summable.sum_add_tsum_nat_add M
  rw [hmaj.tsum_eq, hpart M] at hsplit
  have hmaj_tsum : ∑' k : ℕ, majTerm s.re (k + M) = (1 / (2 * s.re)) * (M + 1 : ℝ) ^ (-s.re) := by
    linarith
  calc ‖∑' k : ℕ, cTerm (k + M) s‖
      ≤ ∑' k : ℕ, ‖cTerm (k + M) s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, majTerm s.re (k + M) := hnorm_sum.tsum_le_tsum hnorm_le hmaj_shift
    _ = (1 / (2 * s.re)) * (M + 1 : ℝ) ^ (-s.re) := hmaj_tsum

private lemma nat_cpow_neg_eq_mul_eC {n : ℕ} (hn : 1 ≤ n) (σ t : ℝ) :
    ((n : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * eC (fLog t n) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hncne : ((n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnpos.ne'
  rw [Complex.cpow_def_of_ne_zero hncne, ← Complex.ofReal_log hnpos.le]
  dsimp only [eC, fLog]
  rw [Real.rpow_def_of_pos hnpos, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hcancel : 2 * Real.pi * (-(t / (2 * Real.pi)) * Real.log (n : ℝ)) =
      -(t * Real.log (n : ℝ)) := by
    field_simp [hpi]
  rw [hcancel]
  push_cast
  ring

private lemma dyadic_dirichlet_block_le {q : ℕ} (hq : 2 ≤ q) {σ t : ℝ}
    (hσ : 1 - 1 / (2 : ℝ) ^ q ≤ σ) (ht : 8 ≤ t)
    {N K : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K) (hKN : K ≤ 2 * N)
    (hN_le : (N : ℝ) ≤ 2 * t ^ (1 + 1 / ((q : ℝ) + 1))) :
    ‖∑ n ∈ Finset.Ico N K, ((n : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      6000 * (q : ℝ) * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hσpos : 0 < σ := by
    have h2q : (4 : ℝ) ≤ (2 : ℝ) ^ q := by
      have : 4 ≤ 2 ^ q := by calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
      exact_mod_cast this
    have hinv : 1 / (2 : ℝ) ^ q ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h2q
    linarith
  have hcongr : ∑ n ∈ Finset.Ico N K, ((n : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) =
      ∑ n ∈ Finset.Ico N K, (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * eC (fLog t n) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [Finset.mem_Ico] at hn
    exact nat_cpow_neg_eq_mul_eC (by omega) σ t
  rw [hcongr]
  let B : ℝ := 6000 * (q : ℝ) * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) *
    (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ q)
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have habel := norm_sum_Ico_mul_le hNK (w := fun n ↦ (n : ℝ) ^ (-σ))
    (z := fun n ↦ eC (fLog t n)) hB_nn
    (fun n hn _ ↦ Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (fun n hn _ ↦ by
      have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      rw [Real.rpow_neg hnp.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hnp _)
        (Real.rpow_le_rpow hnp.le (by push_cast; linarith) hσpos.le))
    (fun k hk1 hk2 ↦ by
      have hsc := weyl_block_scaled_le hq ht hN hk1 (hk2.trans hKN) hN_le
      have hmul := mul_le_mul_of_nonneg_right hsc (Real.rpow_nonneg hNpos.le (1 - 1 / (2 : ℝ) ^ q))
      have hpow_eq : (N : ℝ) ^ (1 / (2 : ℝ) ^ q) * ((1 / (N : ℝ)) * ‖∑ j ∈ Finset.Ico N k, eC (fLog t j)‖) *
          (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ q) = ‖∑ j ∈ Finset.Ico N k, eC (fLog t j)‖ := by
        have hadd : (N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ q) = (N : ℝ) := by
          rw [← Real.rpow_add hNpos, show 1 / (2 : ℝ) ^ q + (1 - 1 / (2 : ℝ) ^ q) = 1 by ring,
            Real.rpow_one]
        calc (N : ℝ) ^ (1 / (2 : ℝ) ^ q) * ((1 / (N : ℝ)) * ‖∑ j ∈ Finset.Ico N k, eC (fLog t j)‖) *
              (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ q)
            = ((N : ℝ) ^ (1 / (2 : ℝ) ^ q) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ q)) *
                (1 / (N : ℝ)) * ‖∑ j ∈ Finset.Ico N k, eC (fLog t j)‖ := by ring
          _ = (N : ℝ) * (1 / (N : ℝ)) * ‖∑ j ∈ Finset.Ico N k, eC (fLog t j)‖ := by rw [hadd]
          _ = ‖∑ j ∈ Finset.Ico N k, eC (fLog t j)‖ := by rw [mul_one_div_cancel hNpos.ne', one_mul]
      linarith)
  have hN_cancel : (N : ℝ) ^ (-σ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ q) ≤ 1 := by
    rw [← Real.rpow_add hNpos]
    calc (N : ℝ) ^ (-σ + (1 - 1 / (2 : ℝ) ^ q))
        ≤ (N : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
      _ = 1 := Real.rpow_zero _
  calc ‖∑ n ∈ Finset.Ico N K, (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * eC (fLog t n)‖
      ≤ (N : ℝ) ^ (-σ) * B := habel
    _ = (6000 * (q : ℝ) * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))) *
          ((N : ℝ) ^ (-σ) * (N : ℝ) ^ (1 - 1 / (2 : ℝ) ^ q)) := by dsimp only [B]; ring
    _ ≤ (6000 * (q : ℝ) * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))) * 1 :=
        mul_le_mul_of_nonneg_left hN_cancel (by positivity)
    _ = 6000 * (q : ℝ) * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := mul_one _

private lemma nat_add_two_le_two_pow (q : ℕ) (hq : 2 ≤ q) : q + 2 ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    rw [pow_succ]
    omega

lemma norm_riemannZeta_littlewood_le {q : ℕ} (hq : 2 ≤ q) {z : ℂ}
    (hre_lo : 1 - 1 / (2 : ℝ) ^ q ≤ z.re) (hre_hi : z.re ≤ 2) (him : 8 ≤ z.im) :
    ‖riemannZeta z‖ ≤ 25000 * (q : ℝ) * (Real.log z.im) ^ 2 *
      z.im ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
  let σ : ℝ := z.re
  let t : ℝ := z.im
  have htpos : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have h2q_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ q := by
    have : 4 ≤ 2 ^ q := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    exact_mod_cast this
  have hσ_ge : 3 / 4 ≤ σ := by
    have hinv : 1 / (2 : ℝ) ^ q ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h2q_ge4
    dsimp only [σ]; linarith
  have hσpos : 0 < σ := by linarith
  have hz1 : z ≠ 1 := by
    intro h1; have := congrArg Complex.im h1; simp at this; linarith
  have hlogt_gt2 : 2 < Real.log t := two_lt_log_eight.trans_le (Real.log_le_log (by norm_num) him)
  have hq2r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have htpow_ge1 : 1 ≤ t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) :=
    Real.one_le_rpow ht1 (by positivity)
  let X : ℝ := t ^ (1 + 1 / ((q : ℝ) + 1))
  have hX_ge8 : 8 ≤ X := by
    dsimp only [X]
    have hinv_nn : 0 ≤ 1 / ((q : ℝ) + 1) := by positivity
    calc (8 : ℝ) ≤ t := him
      _ = t ^ (1 : ℝ) := (Real.rpow_one t).symm
      _ ≤ t ^ (1 + 1 / ((q : ℝ) + 1)) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  let N1 : ℕ := Nat.ceil X
  have hX_le_N1 : X ≤ (N1 : ℝ) := Nat.le_ceil X
  have hN1_ge8 : 8 ≤ N1 := by
    have h8r : (8 : ℝ) ≤ (N1 : ℝ) := hX_ge8.trans hX_le_N1
    exact_mod_cast h8r
  have hN1_le : (N1 : ℝ) ≤ 2 * X := by
    have h1 : (N1 : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hEM := riemannZeta_eq_finSum_add_tail (N1 - 1) hσpos hz1
  have hsub1 : ((N1 - 1 : ℕ) : ℝ) + 1 = (N1 : ℝ) := by
    have : N1 - 1 + 1 = N1 := by omega
    exact_mod_cast this
  have hsub2 : N1 - 1 + 2 = N1 + 1 := by omega
  rw [hsub1, hsub2] at hEM
  -- Bound the tail <= 4
  have htail1 : ‖((N1 : ℝ) : ℂ) ^ (1 - z) / (z - 1)‖ ≤ 2 := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (show 0 < N1 by omega))]
    have hre1 : (1 - z).re = 1 - σ := by simp [σ]
    rw [hre1]
    have hden : t ≤ ‖z - 1‖ := by
      have h1 := Complex.abs_im_le_norm (z - 1)
      have him1 : (z - 1).im = t := by simp [t]
      rw [him1, abs_of_pos htpos] at h1
      exact h1
    have hnum : (N1 : ℝ) ^ (1 - σ) ≤ 2 * t := by
      have hN1_ge1 : (1 : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast (show 1 ≤ N1 by omega)
      have h1 : (N1 : ℝ) ^ (1 - σ) ≤ (N1 : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN1_ge1 (by linarith)
      have hX_le_t2 : X ≤ t ^ (4 / 3 : ℝ) := by
        dsimp only [X]
        apply Real.rpow_le_rpow_of_exponent_le ht1
        have : 1 / ((q : ℝ) + 1) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have h2 : (N1 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 * t ^ (4 / 3 : ℝ)) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul htpos.le] at h2
      have h2pow : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have htpow : t ^ ((4 / 3 : ℝ) * (1 / 4)) ≤ t := by
        calc t ^ ((4 / 3 : ℝ) * (1 / 4)) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
          _ = t := Real.rpow_one t
      have hprod := mul_le_mul h2pow htpow (by positivity) (by norm_num)
      linarith
    calc (N1 : ℝ) ^ (1 - σ) / ‖z - 1‖
        ≤ (2 * t) / t := by
          exact (div_le_div_of_nonneg_right hnum (by linarith)).trans
            (div_le_div_of_nonneg_left (by positivity) htpos hden)
      _ = 2 := by field_simp [htpos.ne']
  have htail2 : ‖z * ∑' k : ℕ, cTerm (k + (N1 - 1)) z‖ ≤ 2 := by
    rw [norm_mul]
    have ht_le := norm_cTerm_tail_le (N1 - 1) hσpos
    rw [hsub1] at ht_le
    have hz_le : ‖z‖ ≤ t + 2 := by
      have h1 : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos hσpos, abs_of_pos htpos] at h1
      linarith
    have hN1_pow : (N1 : ℝ) ^ (-σ) ≤ 1 / t := by
      have h1 : (N1 : ℝ) ^ (-σ) ≤ X ^ (-σ) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg (by linarith)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
          (Real.rpow_le_rpow (by linarith) hX_le_N1 hσpos.le)
      have hX_pow : X ^ (-σ) = t ^ (-(σ * (1 + 1 / ((q : ℝ) + 1)))) := by
        dsimp only [X]
        rw [← Real.rpow_mul htpos.le]
        congr 1; ring
      have hexp_ge1 : 1 ≤ σ * (1 + 1 / ((q : ℝ) + 1)) := by
        have hq2_le : q + 2 ≤ 2 ^ q := nat_add_two_le_two_pow q hq
        have hq2r_le : (q : ℝ) + 2 ≤ (2 : ℝ) ^ q := by exact_mod_cast hq2_le
        have hprod_ge : 1 ≤ (1 - 1 / (2 : ℝ) ^ q) * (1 + 1 / ((q : ℝ) + 1)) := by
          have h2qp : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
          have hq1p : (0 : ℝ) < (q : ℝ) + 1 := by positivity
          have heq : (1 - 1 / (2 : ℝ) ^ q) * (1 + 1 / ((q : ℝ) + 1)) - 1 =
              ((2 : ℝ) ^ q - ((q : ℝ) + 2)) / (((q : ℝ) + 1) * (2 : ℝ) ^ q) := by
            field_simp [h2qp.ne', hq1p.ne']
            ring
          have hnn : 0 ≤ ((2 : ℝ) ^ q - ((q : ℝ) + 2)) / (((q : ℝ) + 1) * (2 : ℝ) ^ q) :=
            div_nonneg (by linarith) (by positivity)
          linarith
        have hmono : (1 - 1 / (2 : ℝ) ^ q) * (1 + 1 / ((q : ℝ) + 1)) ≤ σ * (1 + 1 / ((q : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hre_lo (by positivity)
        linarith
      have h2 : t ^ (-(σ * (1 + 1 / ((q : ℝ) + 1)))) ≤ t ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
      rw [Real.rpow_neg_one, ← one_div] at h2
      linarith
    have hinv_2σ : 1 / (2 * σ) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hprod1 : (1 / (2 * σ)) * (N1 : ℝ) ^ (-σ) ≤ (2 / 3) * (1 / t) :=
      mul_le_mul hinv_2σ hN1_pow (by positivity) (by norm_num)
    have hprod2 : ‖z‖ * ‖∑' k : ℕ, cTerm (k + (N1 - 1)) z‖ ≤ (t + 2) * ((2 / 3) * (1 / t)) :=
      mul_le_mul hz_le (ht_le.trans hprod1) (norm_nonneg _) (by positivity)
    have hfinal : (t + 2) * ((2 / 3) * (1 / t)) ≤ 2 := by
      have heq : (t + 2) * ((2 / 3) * (1 / t)) = (2 * (t + 2)) / (3 * t) := by ring
      rw [heq, div_le_iff₀ (by positivity)]
      linarith
    linarith
  -- Bound the finite sum via dyadic decomposition
  let M : ℕ := Nat.ceil (3 * Real.log t)
  have hM_le : (M : ℝ) ≤ 4 * Real.log t := by
    have h1 : (M : ℝ) < 3 * Real.log t + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hN1_lt_2M : N1 + 1 ≤ 2 ^ M := by
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hM_ge : 3 * Real.log t ≤ (M : ℝ) := Nat.le_ceil _
    have hexp_ge : 2 * Real.log t ≤ (M : ℝ) * Real.log 2 := by nlinarith
    have ht2_le : t ^ (2 : ℕ) ≤ (2 : ℝ) ^ M := by
      have h1 : Real.exp (2 * Real.log t) ≤ Real.exp ((M : ℝ) * Real.log 2) :=
        Real.exp_le_exp.mpr hexp_ge
      have hl : Real.exp (2 * Real.log t) = t ^ (2 : ℕ) := by
        rw [show (2 : ℝ) * Real.log t = ((2 : ℕ) : ℝ) * Real.log t by norm_num,
          Real.exp_nat_mul, Real.exp_log htpos]
      have hr : Real.exp ((M : ℝ) * Real.log 2) = (2 : ℝ) ^ M := by
        rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      linarith
    have hN1_le_t2 : ((N1 + 1 : ℕ) : ℝ) ≤ t ^ (2 : ℕ) := by
      have hX_le : X ≤ t ^ (4 / 3 : ℝ) := by
        dsimp only [X]
        apply Real.rpow_le_rpow_of_exponent_le ht1
        have : 1 / ((q : ℝ) + 1) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hN1_add : ((N1 + 1 : ℕ) : ℝ) ≤ 3 * t ^ (4 / 3 : ℝ) := by
        push_cast; linarith
      have ht23 : (4 : ℝ) ≤ t ^ (2 / 3 : ℝ) := by
        have h8 : (8 : ℝ) ^ (2 / 3 : ℝ) = 4 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [← h8]
        exact Real.rpow_le_rpow (by norm_num) him (by norm_num)
      have hmul : 3 * t ^ (4 / 3 : ℝ) ≤ t ^ (2 / 3 : ℝ) * t ^ (4 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hprod : t ^ (2 / 3 : ℝ) * t ^ (4 / 3 : ℝ) = t ^ (2 : ℕ) := by
        rw [← Real.rpow_add htpos, show (2 / 3 : ℝ) + 4 / 3 = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]
      linarith
    have hcast : ((N1 + 1 : ℕ) : ℝ) ≤ ((2 ^ M : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact hN1_le_t2.trans ht2_le
    exact_mod_cast hcast
  have hpart_le : ‖∑ n ∈ Finset.Ico 1 (N1 + 1), ((n : ℝ) : ℂ) ^ (-z)‖ ≤
      24000 * (q : ℝ) * (Real.log t) ^ 2 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
    have hz_eq : z = (σ : ℂ) + (t : ℂ) * Complex.I := (Complex.re_add_im z).symm
    rw [sum_Ico_dyadic _ M (N1 + 1) hN1_lt_2M]
    calc ‖∑ m ∈ Finset.range M, ∑ n ∈ Finset.Ico (2 ^ m) (min (2 ^ (m + 1)) (N1 + 1)), ((n : ℝ) : ℂ) ^ (-z)‖
        ≤ ∑ m ∈ Finset.range M,
            ‖∑ n ∈ Finset.Ico (2 ^ m) (min (2 ^ (m + 1)) (N1 + 1)), ((n : ℝ) : ℂ) ^ (-z)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range M,
            (6000 * (q : ℝ) * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))) := by
          apply Finset.sum_le_sum
          intro m _
          by_cases hm : 2 ^ m ≤ N1
          · rw [hz_eq]
            have h2m_pos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
            have h2m_le : ((2 ^ m : ℕ) : ℝ) ≤ 2 * t ^ (1 + 1 / ((q : ℝ) + 1)) := by
              have h1 : ((2 ^ m : ℕ) : ℝ) ≤ (N1 : ℝ) := by exact_mod_cast hm
              exact h1.trans hN1_le
            have hmin_ge : 2 ^ m ≤ min (2 ^ (m + 1)) (N1 + 1) := by
              rw [le_min_iff]; constructor
              · exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ m)
              · omega
            have hmin_le : min (2 ^ (m + 1)) (N1 + 1) ≤ 2 * 2 ^ m := by
              calc min (2 ^ (m + 1)) (N1 + 1) ≤ 2 ^ (m + 1) := min_le_left _ _
                _ = 2 * 2 ^ m := by rw [pow_succ']
            exact dyadic_dirichlet_block_le hq hre_lo him h2m_pos hmin_ge hmin_le h2m_le
          · have hempty : Finset.Ico (2 ^ m) (min (2 ^ (m + 1)) (N1 + 1)) = ∅ := by
              rw [Finset.Ico_eq_empty_iff]; omega
            rw [hempty, Finset.sum_empty, norm_zero]
            positivity
      _ = (M : ℝ) * (6000 * (q : ℝ) * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))) := by
          simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (4 * Real.log t) * (6000 * (q : ℝ) * Real.log t * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = 24000 * (q : ℝ) * (Real.log t) ^ 2 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by ring
  rw [hEM]
  have htri1 := norm_sub_le
    ((∑ n ∈ Finset.Ico 1 (N1 + 1), ((n : ℝ) : ℂ) ^ (-z)) + ((N1 : ℝ) : ℂ) ^ (1 - z) / (z - 1))
    (z * ∑' k : ℕ, cTerm (k + (N1 - 1)) z)
  have htri2 := norm_add_le
    (∑ n ∈ Finset.Ico 1 (N1 + 1), ((n : ℝ) : ℂ) ^ (-z))
    (((N1 : ℝ) : ℂ) ^ (1 - z) / (z - 1))
  have h4le : (4 : ℝ) ≤ 1000 * (q : ℝ) * (Real.log t) ^ 2 * t ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := by
    have hlog2 : 4 ≤ (Real.log t) ^ 2 := by nlinarith
    have hqlog : 8 ≤ (q : ℝ) * (Real.log t) ^ 2 := by nlinarith
    nlinarith
  linarith

private lemma littlewood_final_contradiction {t δ : ℝ} (ht10 : 10 < t)
    {q : ℕ} (hq2 : 2 ≤ q)
    (h2q_le : (2 : ℝ) ^ q ≤ max 4 (Real.log (t + 16) / (16 * (Real.log (Real.log (t + 16))) ^ 2)))
    (hq_lower : Real.log (Real.log (t + 16)) / 9 ≤ (q : ℝ) + 1)
    (hq_le_L : (q : ℝ) ≤ Real.log (t + 16))
    (hδ0 : 0 < δ)
    (hδ_le : δ ≤ Real.log (Real.log (t + 16)) / (20000 * Real.log (t + 16)))
    {M1 M2 : ℝ}
    (hM1_eq : M1 = 2 * (25000 * (q : ℝ) * (Real.log (t + 1)) ^ 2 *
      (t + 1) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))) /
      (Real.log (Real.log (t + 16)) / (2000 * Real.log (t + 16))))
    (hM2_eq : M2 = 2 * (25000 * (q : ℝ) * (Real.log (2 * t + 1)) ^ 2 *
      (2 * t + 1) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))) /
      (Real.log (Real.log (t + 16)) / (2000 * Real.log (t + 16))))
    (hcomb : 4 / (Real.log (Real.log (t + 16)) / (2000 * Real.log (t + 16)) + δ) ≤
      3 / (Real.log (Real.log (t + 16)) / (2000 * Real.log (t + 16))) + 48 +
        4 * (Real.log (Real.log (t + 16)) / (2000 * Real.log (t + 16)) + δ) / (1 / (2 : ℝ) ^ q) ^ 2 +
        (8 * Real.log M1 + 2 * Real.log M2) / (1 / (2 : ℝ) ^ q)) : False := by
  set L : ℝ := Real.log (t + 16)
  set LL : ℝ := Real.log L
  set ε : ℝ := LL / (2000 * L)
  set target : ℝ := L / (16 * LL ^ 2)
  set R : ℝ := 1 / (2 : ℝ) ^ q
  have hL_gt3 : (3 : ℝ) < L :=
    three_lt_log_twenty_six.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hL_pos : 0 < L := by linarith
  have hLL_gt1 : (1 : ℝ) < LL := one_lt_log_three.trans (Real.log_lt_log (by norm_num) hL_gt3)
  have hLL_pos : 0 < LL := by linarith
  have hLL_lt_L : LL < L := by
    have h1 := log_le_div_exp_one hL_pos
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : L / Real.exp 1 < L := by rw [div_lt_iff₀ (Real.exp_pos 1)]; nlinarith only [hL_pos, he]
    linarith only [h1, h2]
  have hL_div_LL_ge1 : (1 : ℝ) ≤ L / LL := (one_le_div hLL_pos).mpr hLL_lt_L.le
  have hε0 : 0 < ε := div_pos hLL_pos (by positivity)
  have hεδ_pos : 0 < ε + δ := by linarith only [hε0, hδ0]
  have hεδ_le : ε + δ ≤ (11 / 20000) * (LL / L) := by
    have h1 : LL / (2000 * L) + LL / (20000 * L) = (11 / 20000) * (LL / L) := by
      field_simp [hL_pos.ne']; ring
    linarith only [hδ_le, h1]
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  have hlog_t1_pos : 0 < Real.log (t + 1) := Real.log_pos (by linarith only [ht10])
  have hlog_2t1_pos : 0 < Real.log (2 * t + 1) := Real.log_pos (by linarith only [ht10])
  have hlog_2t1_le : Real.log (2 * t + 1) ≤ 2 * L := by
    have h1 : Real.log (2 * t + 1) ≤ Real.log (2 * (t + 16)) :=
      Real.log_le_log (by linarith only [ht10]) (by linarith only [ht10])
    rw [Real.log_mul (by norm_num) (by linarith only [ht10])] at h1
    linarith only [h1, hlog2_lt1, hL_gt3]
  have hM1_pos : 0 < M1 := by
    rw [hM1_eq]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    positivity
  have hM1_le_M2 : M1 ≤ M2 := by
    rw [hM1_eq, hM2_eq]
    apply div_le_div_of_nonneg_right _ hε0.le
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hlog_le : Real.log (t + 1) ≤ Real.log (2 * t + 1) :=
      Real.log_le_log (by linarith only [ht10]) (by linarith only [ht10])
    have hsq : (Real.log (t + 1)) ^ 2 ≤ (Real.log (2 * t + 1)) ^ 2 :=
      pow_le_pow_left₀ hlog_t1_pos.le hlog_le 2
    have hrpow : (t + 1) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) ≤
        (2 * t + 1) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) :=
      Real.rpow_le_rpow (by linarith only [ht10]) (by linarith only [ht10]) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hrpow (by positivity) (by positivity)
  have hlogM2_le : Real.log M2 ≤ 25 * LL + 2 * L / (((q : ℝ) + 1) * (2 : ℝ) ^ q) := by
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hM2' : M2 = 50000 * (q : ℝ) * (Real.log (2 * t + 1)) ^ 2 *
        (2 * t + 1) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) / ε := by
      rw [hM2_eq]; ring
    rw [hM2', Real.log_div (by positivity) hε0.ne',
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hq_pos.ne',
      Real.log_pow, Real.log_rpow (by linarith only [ht10])]
    have hlog_q : Real.log (q : ℝ) ≤ LL := Real.log_le_log hq_pos hq_le_L
    have hlog_log : Real.log (Real.log (2 * t + 1)) ≤ 1 + LL := by
      have h1 : Real.log (Real.log (2 * t + 1)) ≤ Real.log (2 * L) :=
        Real.log_le_log hlog_2t1_pos hlog_2t1_le
      rw [Real.log_mul (by norm_num) hL_pos.ne'] at h1
      linarith only [h1, hlog2_lt1]
    have hlog_eps : -Real.log ε ≤ 8 + LL := by
      have hε_def : Real.log ε = Real.log LL - (Real.log 2000 + Real.log L) := by
        dsimp only [ε]
        rw [Real.log_div hLL_pos.ne' (by positivity), Real.log_mul (by norm_num) hL_pos.ne']
      have hlogLL_nn : 0 ≤ Real.log LL := Real.log_nonneg hLL_gt1.le
      linarith only [hε_def, hlogLL_nn, log_2000_lt_eight]
    have hmain_term : (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) * Real.log (2 * t + 1) ≤
        2 * L / (((q : ℝ) + 1) * (2 : ℝ) ^ q) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hlog_2t1_le (by positivity)
    push_cast
    linarith only [log_50000_lt_eleven, hlog_q, hlog_log, hlog_eps, hmain_term, hLL_gt1]
  have hlogM1_le : Real.log M1 ≤ 25 * LL + 2 * L / (((q : ℝ) + 1) * (2 : ℝ) ^ q) :=
    (Real.log_le_log hM1_pos hM1_le_M2).trans hlogM2_le
  have hdivR : (8 * Real.log M1 + 2 * Real.log M2) / R ≤
      250 * (2 : ℝ) ^ q * LL + 20 * L / ((q : ℝ) + 1) := by
    have halg10 : 8 * (2 * L / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) +
        2 * (2 * L / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) =
        20 * L / (((q : ℝ) + 1) * (2 : ℝ) ^ q) := by ring
    have hsum10 : 8 * Real.log M1 + 2 * Real.log M2 ≤
        250 * LL + 20 * L / (((q : ℝ) + 1) * (2 : ℝ) ^ q) := by
      linarith only [hlogM1_le, hlogM2_le, halg10]
    have hdiv_eq : (8 * Real.log M1 + 2 * Real.log M2) / R =
        (8 * Real.log M1 + 2 * Real.log M2) * (2 : ℝ) ^ q := by
      dsimp only [R]; rw [div_div_eq_mul_div, div_one]
    rw [hdiv_eq]
    have hmul := mul_le_mul_of_nonneg_right hsum10 h2q_pos.le
    have hrhs : (250 * LL + 20 * L / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) * (2 : ℝ) ^ q =
        250 * (2 : ℝ) ^ q * LL + 20 * L / ((q : ℝ) + 1) := by
      have hq1_ne : ((q : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hq1_ne, h2q_pos.ne']
    linarith only [hmul, hrhs]
  have h20L : 20 * L / ((q : ℝ) + 1) ≤ 180 * (L / LL) := by
    have h1 : 20 * L / ((q : ℝ) + 1) ≤ 20 * L / (LL / 9) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hq_lower
    have h2 : 20 * L / (LL / 9) = 180 * (L / LL) := by field_simp [hLL_pos.ne']; ring
    linarith only [h1, h2]
  have h250_and_R2 : 4 * (ε + δ) / R ^ 2 + 250 * (2 : ℝ) ^ q * LL ≤ 601 * (L / LL) := by
    have hR2_eq : 4 * (ε + δ) / R ^ 2 = 4 * (ε + δ) * ((2 : ℝ) ^ q) ^ 2 := by
      dsimp only [R]; rw [one_div_pow, div_div_eq_mul_div, div_one]
    rw [hR2_eq]
    rcases le_max_iff.mp h2q_le with h4 | ht_le
    · have hsq4 : ((2 : ℝ) ^ q) ^ 2 ≤ 16 := by nlinarith only [h4, h2q_pos]
      have hLL_div : LL / L < 1 := (div_lt_one hL_pos).mpr hLL_lt_L
      have htermR2 : 4 * (ε + δ) * ((2 : ℝ) ^ q) ^ 2 ≤ 1 * (L / LL) := by
        have h2 : ε + δ ≤ 11 / 20000 := by nlinarith only [hεδ_le, hLL_div]
        nlinarith only [h2, hsq4, hεδ_pos, hL_div_LL_ge1]
      have hterm250 : 250 * (2 : ℝ) ^ q * LL ≤ 600 * (L / LL) := by
        have h1 : 250 * (2 : ℝ) ^ q * LL ≤ 1000 * LL := by nlinarith only [h4, hLL_pos]
        have hsq := log_sq_le_three_fifths (by linarith only [hL_gt3] : (1 : ℝ) ≤ L)
        have h2 : 1000 * LL ≤ 600 * (L / LL) := by
          rw [mul_div_assoc', le_div_iff₀ hLL_pos]
          nlinarith only [hsq]
        linarith only [h1, h2]
      linarith only [htermR2, hterm250]
    · have htermR2 : 4 * (ε + δ) * ((2 : ℝ) ^ q) ^ 2 ≤ 1 * (L / LL) := by
        have hsq : ((2 : ℝ) ^ q) ^ 2 ≤ target ^ 2 := pow_le_pow_left₀ h2q_pos.le ht_le 2
        have h1 : 4 * (ε + δ) * ((2 : ℝ) ^ q) ^ 2 ≤ 4 * ((11 / 20000) * (LL / L)) * target ^ 2 :=
          mul_le_mul (by linarith only [hεδ_le]) hsq (sq_nonneg _) (by positivity)
        have hsimp : 4 * ((11 / 20000 : ℝ) * (LL / L)) * target ^ 2 =
            (11 / 1280000 : ℝ) * (L / LL) / LL ^ 2 := by
          dsimp only [target]; field_simp [hL_pos.ne', hLL_pos.ne']; ring
        rw [hsimp] at h1
        have hLL2_ge1 : (1 : ℝ) ≤ LL ^ 2 := by nlinarith only [hLL_gt1]
        have h2 : (11 / 1280000 : ℝ) * (L / LL) / LL ^ 2 ≤ (11 / 1280000 : ℝ) * (L / LL) :=
          div_le_self (by positivity) hLL2_ge1
        linarith only [h1, h2, hL_div_LL_ge1]
      have hterm250 : 250 * (2 : ℝ) ^ q * LL ≤ 16 * (L / LL) := by
        have h1 : 250 * (2 : ℝ) ^ q * LL ≤ 250 * target * LL := by
          have := mul_le_mul_of_nonneg_left ht_le (by norm_num : (0 : ℝ) ≤ 250)
          exact mul_le_mul_of_nonneg_right this hLL_pos.le
        have hsimp : 250 * target * LL = (250 / 16 : ℝ) * (L / LL) := by
          dsimp only [target]; field_simp [hL_pos.ne', hLL_pos.ne']
        linarith only [h1, hsimp, hL_div_LL_ge1]
      linarith only [htermR2, hterm250, hL_div_LL_ge1]
  have h3eps : 3 / ε = 6000 * (L / LL) := by
    dsimp only [ε]; field_simp [hL_pos.ne', hLL_pos.ne']; ring
  have hlhs_ge : (80000 / 11 : ℝ) * (L / LL) ≤ 4 / (ε + δ) := by
    have h1 : 4 / ((11 / 20000) * (LL / L)) ≤ 4 / (ε + δ) :=
      div_le_div_of_nonneg_left (by norm_num) hεδ_pos hεδ_le
    have h2 : 4 / ((11 / 20000) * (LL / L)) = (80000 / 11 : ℝ) * (L / LL) := by
      field_simp [hL_pos.ne', hLL_pos.ne']; ring
    linarith only [h1, h2]
  linarith only [hcomb, hdivR, h20L, h250_and_R2, h3eps, hlhs_ge, hL_div_LL_ge1]

end OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  open OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2 in
  intro s hs_gt hs_lt him_gt hnear hs0
  let t : ℝ := s.im
  let L : ℝ := Real.log (t + 16)
  let LL : ℝ := Real.log L
  let δ : ℝ := 1 - s.re
  let ε : ℝ := LL / (2000 * L)
  have hL_gt3 : (3 : ℝ) < L :=
    three_lt_log_twenty_six.trans_le (Real.log_le_log (by norm_num) (by dsimp only [t]; linarith))
  have hL_pos : 0 < L := by linarith
  have hLL_gt1 : (1 : ℝ) < LL := one_lt_log_three.trans (Real.log_lt_log (by norm_num) hL_gt3)
  have hLL_pos : 0 < LL := by linarith
  have hLL_lt_L : LL < L := by
    have h1 := log_le_div_exp_one hL_pos
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h2 : L / Real.exp 1 < L := by rw [div_lt_iff₀ (Real.exp_pos 1)]; nlinarith
    linarith
  have hL_div_LL_ge1 : (1 : ℝ) ≤ L / LL := (one_le_div hLL_pos).mpr hLL_lt_L.le
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ LL / (20000 * L) := by dsimp only [δ, t, L, LL]; linarith
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε_lt_half : ε < 1 / 2 := by
    dsimp only [ε]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hεδ_pos : 0 < ε + δ := by linarith
  have hεδ_le : ε + δ ≤ (11 / 20000) * (LL / L) := by
    have h1 : LL / (2000 * L) + LL / (20000 * L) = (11 / 20000) * (LL / L) := by
      field_simp [hL_pos.ne']; ring
    linarith
  -- Choose q from q_choice_bounds
  let target : ℝ := L / (16 * LL ^ 2)
  let q : ℕ := if target ≤ 4 then 2 else Nat.floor (Real.log target / Real.log 2)
  obtain ⟨hq2, h2q_le, hq_lower, hq_le_L⟩ := q_choice_bounds hL_gt3
  change 2 ≤ q at hq2
  change (2 : ℝ) ^ q ≤ max 4 target at h2q_le
  change LL / 9 ≤ (q : ℝ) + 1 at hq_lower
  change (q : ℝ) ≤ L at hq_le_L
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have h2q_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ q := by
    have : 4 ≤ 2 ^ q := by calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq2
    exact_mod_cast this
  let R : ℝ := 1 / (2 : ℝ) ^ q
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR_le_quarter : R ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h2q_ge4
  have hεδ_lt_R : ε + δ < R := by
    have h1 : (11 / 20000) * (LL / L) * (2 : ℝ) ^ q < 1 := by
      rcases le_max_iff.mp h2q_le with h4 | ht_le
      · have hLL_div : LL / L < 1 := (div_lt_one hL_pos).mpr hLL_lt_L
        nlinarith
      · have hmul := mul_le_mul_of_nonneg_left ht_le (by positivity : 0 ≤ (11 / 20000 : ℝ) * (LL / L))
        have hsimp : (11 / 20000 : ℝ) * (LL / L) * target = (11 / 320000 : ℝ) / LL := by
          dsimp only [target]; field_simp [hL_pos.ne', hLL_pos.ne']; ring
        have hlt1 : (11 / 320000 : ℝ) / LL < 1 := by rw [div_lt_one hLL_pos]; linarith
        linarith
    dsimp only [R]
    rw [lt_div_iff₀ h2q_pos]
    nlinarith only [hεδ_le, h1, h2q_pos]
  let σ : ℝ := 1 + ε
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith
  let s1 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let s2 : ℂ := (σ : ℂ) + (2 * t : ℂ) * Complex.I
  have hs1_eq : s1 = 1 + (ε : ℂ) + (t : ℂ) * Complex.I := by dsimp only [s1, σ]; push_cast; ring
  have hs2_eq : s2 = 1 + (ε : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
    dsimp only [s2, σ]; push_cast; ring
  have hpole : -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / ε + 16 := by
    have hσ_eq : (σ : ℂ) = 1 + (ε : ℂ) := by dsimp only [σ]; push_cast; ring
    rw [hσ_eq]
    exact neg_logDeriv_riemannZeta_real_le hε0 hε_lt_half.le
  -- Bound B1 and B2 via norm_riemannZeta_littlewood_le
  let B1 : ℝ := 25000 * (q : ℝ) * (Real.log (t + 1)) ^ 2 *
    (t + 1) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))
  let M1 : ℝ := 2 * B1 / ε
  let B2 : ℝ := 25000 * (q : ℝ) * (Real.log (2 * t + 1)) ^ 2 *
    (2 * t + 1) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q))
  let M2 : ℝ := 2 * B2 / ε
  have hlog_t1_pos : 0 < Real.log (t + 1) := Real.log_pos (by dsimp only [t]; linarith)
  have hlog_2t1_pos : 0 < Real.log (2 * t + 1) := Real.log_pos (by dsimp only [t]; linarith)
  have hB1_ge : 1 ≤ B1 := by
    dsimp only [B1]
    have hq1 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hl1 : (2 : ℝ) < Real.log (t + 1) := two_lt_log_eight.trans_le (Real.log_le_log (by norm_num) (by dsimp only [t]; linarith))
    have hp1 : 1 ≤ (t + 1) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := Real.one_le_rpow (by dsimp only [t]; linarith) (by positivity)
    have ha : (1 : ℝ) ≤ 25000 * (q : ℝ) := by linarith only [hq1]
    have hb : (1 : ℝ) ≤ (Real.log (t + 1)) ^ 2 := by nlinarith only [hl1]
    have hab : (1 : ℝ) ≤ 25000 * (q : ℝ) * (Real.log (t + 1)) ^ 2 := by nlinarith only [ha, hb]
    nlinarith only [hab, hp1]
  have hB2_ge : 1 ≤ B2 := by
    dsimp only [B2]
    have hq1 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    have hl1 : (2 : ℝ) < Real.log (2 * t + 1) := two_lt_log_eight.trans_le (Real.log_le_log (by norm_num) (by dsimp only [t]; linarith))
    have hp1 : 1 ≤ (2 * t + 1) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) := Real.one_le_rpow (by dsimp only [t]; linarith) (by positivity)
    have ha : (1 : ℝ) ≤ 25000 * (q : ℝ) := by linarith only [hq1]
    have hb : (1 : ℝ) ≤ (Real.log (2 * t + 1)) ^ 2 := by nlinarith only [hl1]
    have hab : (1 : ℝ) ≤ 25000 * (q : ℝ) * (Real.log (2 * t + 1)) ^ 2 := by nlinarith only [ha, hb]
    nlinarith only [hab, hp1]
  have hM1_gt1 : 1 < M1 := by
    dsimp only [M1]; rw [one_lt_div hε0]; linarith
  have hM2_gt1 : 1 < M2 := by
    dsimp only [M2]; rw [one_lt_div hε0]; linarith
  -- Landau at s1 with radius R
  let f1 : ℂ → ℂ := fun z ↦ riemannZeta (s1 + z)
  have hf1_an : AnalyticOnNhd ℂ f1 (Metric.closedBall 0 R) := by
    intro z hz
    have hdist : ‖z‖ ≤ R := by simpa using Metric.mem_closedBall.mp hz
    have him_z : (s1 + z).im ≥ 9 := by
      have h1 := Complex.abs_im_le_norm z
      have hs1_im : s1.im = t := by dsimp only [s1]; simp
      rw [Complex.add_im, hs1_im]
      linarith [(abs_le.mp (h1.trans hdist)).1]
    have hne1 : s1 + z ≠ 1 := by intro h1; rw [h1, Complex.one_im] at him_z; linarith
    exact (analyticOn_riemannZeta (s1 + z) hne1).comp (analyticAt_const.add analyticAt_id)
  have hf1_0 : f1 0 ≠ 0 := by
    dsimp only [f1]; rw [add_zero]
    exact riemannZeta_ne_zero_of_one_le_re (by dsimp only [s1]; simp; linarith)
  have hf1_B : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f1 z‖ ≤ B1 := by
    intro z hz
    have hdist : ‖z‖ ≤ R := by simpa using Metric.mem_closedBall.mp hz
    have hre_d := abs_le.mp ((Complex.abs_re_le_norm z).trans hdist)
    have him_d := abs_le.mp ((Complex.abs_im_le_norm z).trans hdist)
    have hs1_re : s1.re = 1 + ε := by dsimp only [s1, σ]; simp
    have hs1_im : s1.im = t := by dsimp only [s1]; simp
    have hz_re_lo : 1 - 1 / (2 : ℝ) ^ q ≤ (s1 + z).re := by
      rw [Complex.add_re, hs1_re]; dsimp only [R] at hre_d; linarith
    have hz_re_hi : (s1 + z).re ≤ 2 := by
      rw [Complex.add_re, hs1_re]; linarith
    have hz_im_lo : 8 ≤ (s1 + z).im := by
      rw [Complex.add_im, hs1_im]; dsimp only [t]; linarith
    have hz_im_hi : (s1 + z).im ≤ t + 1 := by
      rw [Complex.add_im, hs1_im]; linarith
    have hlw := norm_riemannZeta_littlewood_le hq2 hz_re_lo hz_re_hi hz_im_lo
    have hlog_mono : Real.log (s1 + z).im ≤ Real.log (t + 1) :=
      Real.log_le_log (by linarith) hz_im_hi
    have hlog_sq : (Real.log (s1 + z).im) ^ 2 ≤ (Real.log (t + 1)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_mono 2
    have hrpow_mono : (s1 + z).im ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) ≤
        (t + 1) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) :=
      Real.rpow_le_rpow (by linarith) hz_im_hi (by positivity)
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hlog_sq (by positivity : 0 ≤ 25000 * (q : ℝ)))
      hrpow_mono (by positivity) (by positivity)
    exact hlw.trans hprod
  have hBM1 : B1 / ‖f1 0‖ ≤ M1 := by
    have hlow : ε / 2 ≤ ‖f1 0‖ := by
      dsimp only [f1]; rw [add_zero, hs1_eq]
      exact norm_riemannZeta_ge_of_one_add hε0 hε_lt_half t
    have hdiv := div_le_div_of_nonneg_left (by linarith : 0 ≤ B1) (by positivity) hlow
    have heq : B1 / (ε / 2) = M1 := by dsimp only [M1]; field_simp [hε0.ne']
    linarith
  have hf1_zeros : ∀ u ∈ Metric.ball (0 : ℂ) R, f1 u = 0 → u.re ≤ 0 := by
    intro u _ hfu
    by_contra hgt
    have hge1 : 1 ≤ (s1 + u).re := by
      have hs1_re : s1.re = 1 + ε := by dsimp only [s1, σ]; simp
      rw [Complex.add_re, hs1_re]; linarith
    exact riemannZeta_ne_zero_of_one_le_re hge1 hfu
  have hlandau1 := (landau_neg_logDeriv_le hR_pos hM1_gt1 hf1_an hf1_0 hf1_B hBM1 hf1_zeros).2
  let u0 : ℂ := -((ε + δ : ℝ) : ℂ)
  have hu0_ball : u0 ∈ Metric.ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]; dsimp only [u0]
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεδ_pos]
    exact hεδ_lt_R
  have hs1_add_u0 : s1 + u0 = s := by
    apply Complex.ext
    · dsimp only [s1, u0, σ, δ]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, Complex.neg_re]
      ring
    · dsimp only [s1, u0, t]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.ofReal_re, Complex.I_im, mul_one, zero_add, Complex.neg_im, neg_zero, add_zero]
  have hf1_u0 : f1 u0 = 0 := by dsimp only [f1]; rw [hs1_add_u0]; exact hs0
  have hlogDeriv_f1 : logDeriv f1 0 = logDeriv riemannZeta s1 := by
    have h1 : f1 = riemannZeta ∘ fun z ↦ s1 + z := rfl
    rw [h1, logDeriv_comp]
    · simp
    · exact differentiableAt_riemannZeta (by
        intro h; have := congrArg Complex.im h; simp [s1, t] at this; linarith)
    · exact (differentiableAt_const s1).add differentiableAt_id
  have hbound1 : -(logDeriv riemannZeta s1).re ≤
      2 * Real.log M1 / R - (1 / (ε + δ) - (ε + δ) / R ^ 2) := by
    have h := hlandau1 u0 hu0_ball hf1_u0
    rw [hlogDeriv_f1] at h
    have hu0_re : -u0.re = ε + δ := by dsimp only [u0]; simp
    have hu0_norm : ‖u0‖ = ε + δ := by
      dsimp only [u0]; rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεδ_pos]
    rw [hu0_re, hu0_norm] at h
    have halg : (ε + δ) * (1 / (ε + δ) ^ 2 - 1 / R ^ 2) = 1 / (ε + δ) - (ε + δ) / R ^ 2 := by
      field_simp [hεδ_pos.ne', hR_pos.ne']
    linarith
  -- Landau at s2 with radius R
  let f2 : ℂ → ℂ := fun z ↦ riemannZeta (s2 + z)
  have hf2_an : AnalyticOnNhd ℂ f2 (Metric.closedBall 0 R) := by
    intro z hz
    have hdist : ‖z‖ ≤ R := by simpa using Metric.mem_closedBall.mp hz
    have him_z : (s2 + z).im ≥ 19 := by
      have h1 := Complex.abs_im_le_norm z
      have hs2_im : s2.im = 2 * t := by dsimp only [s2]; simp
      rw [Complex.add_im, hs2_im]
      linarith [(abs_le.mp (h1.trans hdist)).1]
    have hne1 : s2 + z ≠ 1 := by intro h1; rw [h1, Complex.one_im] at him_z; linarith
    exact (analyticOn_riemannZeta (s2 + z) hne1).comp (analyticAt_const.add analyticAt_id)
  have hf2_0 : f2 0 ≠ 0 := by
    dsimp only [f2]; rw [add_zero]
    exact riemannZeta_ne_zero_of_one_le_re (by dsimp only [s2]; simp; linarith)
  have hf2_B : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖f2 z‖ ≤ B2 := by
    intro z hz
    have hdist : ‖z‖ ≤ R := by simpa using Metric.mem_closedBall.mp hz
    have hre_d := abs_le.mp ((Complex.abs_re_le_norm z).trans hdist)
    have him_d := abs_le.mp ((Complex.abs_im_le_norm z).trans hdist)
    have hs2_re : s2.re = 1 + ε := by dsimp only [s2, σ]; simp
    have hs2_im : s2.im = 2 * t := by dsimp only [s2]; simp
    have hz_re_lo : 1 - 1 / (2 : ℝ) ^ q ≤ (s2 + z).re := by
      rw [Complex.add_re, hs2_re]; dsimp only [R] at hre_d; linarith
    have hz_re_hi : (s2 + z).re ≤ 2 := by
      rw [Complex.add_re, hs2_re]; linarith
    have hz_im_lo : 8 ≤ (s2 + z).im := by
      rw [Complex.add_im, hs2_im]; dsimp only [t]; linarith
    have hz_im_hi : (s2 + z).im ≤ 2 * t + 1 := by
      rw [Complex.add_im, hs2_im]; linarith
    have hlw := norm_riemannZeta_littlewood_le hq2 hz_re_lo hz_re_hi hz_im_lo
    have hlog_mono : Real.log (s2 + z).im ≤ Real.log (2 * t + 1) :=
      Real.log_le_log (by linarith) hz_im_hi
    have hlog_sq : (Real.log (s2 + z).im) ^ 2 ≤ (Real.log (2 * t + 1)) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_mono 2
    have hrpow_mono : (s2 + z).im ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) ≤
        (2 * t + 1) ^ (1 / (((q : ℝ) + 1) * (2 : ℝ) ^ q)) :=
      Real.rpow_le_rpow (by linarith) hz_im_hi (by positivity)
    have hprod := mul_le_mul (mul_le_mul_of_nonneg_left hlog_sq (by positivity : 0 ≤ 25000 * (q : ℝ)))
      hrpow_mono (by positivity) (by positivity)
    exact hlw.trans hprod
  have hBM2 : B2 / ‖f2 0‖ ≤ M2 := by
    have hlow : ε / 2 ≤ ‖f2 0‖ := by
      dsimp only [f2]; rw [add_zero, hs2_eq]
      exact norm_riemannZeta_ge_of_one_add hε0 hε_lt_half (2 * t)
    have hdiv := div_le_div_of_nonneg_left (by linarith : 0 ≤ B2) (by positivity) hlow
    have heq : B2 / (ε / 2) = M2 := by dsimp only [M2]; field_simp [hε0.ne']
    linarith
  have hf2_zeros : ∀ u ∈ Metric.ball (0 : ℂ) R, f2 u = 0 → u.re ≤ 0 := by
    intro u _ hfu
    by_contra hgt
    have hge1 : 1 ≤ (s2 + u).re := by
      have hs2_re : s2.re = 1 + ε := by dsimp only [s2, σ]; simp
      rw [Complex.add_re, hs2_re]; linarith
    exact riemannZeta_ne_zero_of_one_le_re hge1 hfu
  have hlogDeriv_f2 : logDeriv f2 0 = logDeriv riemannZeta s2 := by
    have h1 : f2 = riemannZeta ∘ fun z ↦ s2 + z := rfl
    rw [h1, logDeriv_comp]
    · simp
    · exact differentiableAt_riemannZeta (by
        intro h; have := congrArg Complex.im h; simp [s2, t] at this; linarith)
    · exact (differentiableAt_const s2).add differentiableAt_id
  have hbound2 : -(logDeriv riemannZeta s2).re ≤ 2 * Real.log M2 / R := by
    have h := (landau_neg_logDeriv_le hR_pos hM2_gt1 hf2_an hf2_0 hf2_B hBM2 hf2_zeros).1
    rwa [hlogDeriv_f2] at h
  -- Combine via 3-4-1
  have h341 := three_four_one_neg_logDeriv hσ_gt1 t
  have hcomb : 4 / (ε + δ) ≤
      3 / ε + 48 + 4 * (ε + δ) / R ^ 2 + (8 * Real.log M1 + 2 * Real.log M2) / R := by
    change 0 ≤ 3 * (-(logDeriv riemannZeta (σ : ℂ)).re) +
        4 * (-(logDeriv riemannZeta s1).re) + (-(logDeriv riemannZeta s2).re) at h341
    have h4div : 4 * (1 / (ε + δ)) = 4 / (ε + δ) := by ring
    have h3div : 3 * (1 / ε) = 3 / ε := by ring
    have h8div : 4 * (2 * Real.log M1 / R) + 2 * Real.log M2 / R =
        (8 * Real.log M1 + 2 * Real.log M2) / R := by ring
    have h4R : 4 * ((ε + δ) / R ^ 2) = 4 * (ε + δ) / R ^ 2 := by ring
    linarith only [h341, hpole, hbound1, hbound2, h4div, h3div, h8div, h4R]
  exact littlewood_final_contradiction him_gt hq2 h2q_le hq_lower hq_le_L hδ0 hδ_le rfl rfl hcomb
