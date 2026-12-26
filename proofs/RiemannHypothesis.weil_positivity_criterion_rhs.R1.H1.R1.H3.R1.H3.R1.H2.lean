import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1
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
Proof of `RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H3.R1.H2`.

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

namespace OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H2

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

/- ### Section 6: Elementary logarithm bounds -/

lemma three_halves_lt_log_seven : (3 / 2 : ℝ) < Real.log 7 := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h3 : Real.exp (3 : ℝ) < 49 := by
    have hpow : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [hpow]
    have hpos : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith [sq_nonneg (Real.exp 1)]
  have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 < 7 ^ 2 := by
    have h2 : (Real.exp (3 / 2 : ℝ)) ^ 2 = Real.exp (3 : ℝ) := by
      rw [sq, ← Real.exp_add]
      norm_num
    rw [h2]
    linarith
  have hlt : Real.exp (3 / 2 : ℝ) < 7 := by
    nlinarith [Real.exp_pos (3 / 2 : ℝ)]
  rwa [← Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 7)] at hlt

lemma log_1600_lt_eight : Real.log 1600 < 8 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : Real.exp (8 : ℝ) = (Real.exp 1) ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hpow]
  have h1 : (27 / 10 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  norm_num at h1
  linarith

lemma log_3200_lt_nine : Real.log 3200 < 9 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hpow : Real.exp (9 : ℝ) = (Real.exp 1) ^ 9 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hpow]
  have h1 : (27 / 10 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  norm_num at h1
  linarith

lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [Real.exp_one_gt_d9]

end OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1.H2 := by
  open OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H3_R1_H2 in
  intro s hs_gt hs_lt him_gt hnear hs0
  let t : ℝ := s.im
  let L : ℝ := Real.log (t + 2)
  let δ : ℝ := 1 - s.re
  let ε : ℝ := 1 / (400 * L)
  have hL_gt : (3 / 2 : ℝ) < L :=
    three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) (by dsimp only [t]; linarith))
  have hL_pos : 0 < L := by linarith
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ 1 / (5000 * L) := by dsimp only [δ, t, L]; linarith
  have hε0 : 0 < ε := by dsimp only [ε]; positivity
  have hε_lt_quarter : ε < 1 / 4 := by
    dsimp only [ε]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hε_lt_half : ε < 1 / 2 := by linarith
  have hεδ_le : ε + δ ≤ (27 / 10000) / L := by
    have h1 : ε + δ ≤ 1 / (400 * L) + 1 / (5000 * L) := by linarith
    have h2 : 1 / (400 * L) + 1 / (5000 * L) = (27 / 10000) / L := by
      field_simp [hL_pos.ne']
      ring
    linarith
  have hεδ_lt_quarter : ε + δ < 1 / 4 := by
    have h1 : (27 / 10000) / L < 1 / 4 := by
      rw [div_lt_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    linarith
  have hεδ_pos : 0 < ε + δ := by linarith
  let σ : ℝ := 1 + ε
  have hσ_gt1 : 1 < σ := by dsimp only [σ]; linarith
  let s1 : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  let s2 : ℂ := (σ : ℂ) + (2 * t : ℂ) * Complex.I
  have hs1_eq : s1 = 1 + (ε : ℂ) + (t : ℂ) * Complex.I := by dsimp only [s1, σ]; push_cast; ring
  have hs2_eq : s2 = 1 + (ε : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
    dsimp only [s2, σ]; push_cast; ring
  -- Pole bound at σ
  have hpole : -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / ε + 16 := by
    have hσ_eq : (σ : ℂ) = 1 + (ε : ℂ) := by dsimp only [σ]; push_cast; ring
    rw [hσ_eq]
    exact neg_logDeriv_riemannZeta_real_le hε0 hε_lt_half.le
  -- Landau bound at s1 = σ + t * I with R = 1 / 2
  let f1 : ℂ → ℂ := fun z ↦ riemannZeta (s1 + z)
  let B1 : ℝ := 2 * (t + 4)
  let M1 : ℝ := 4 * (t + 4) / ε
  have hf1_an : AnalyticOnNhd ℂ f1 (Metric.closedBall 0 (1 / 2)) := by
    intro z hz
    have hdist : ‖z‖ ≤ 1 / 2 := by simpa using Metric.mem_closedBall.mp hz
    have him_z : (s1 + z).im ≥ 9 / 2 := by
      have h1 := Complex.abs_im_le_norm z
      have hs1_im : s1.im = t := by dsimp only [s1]; simp
      rw [Complex.add_im, hs1_im]
      linarith [(abs_le.mp (h1.trans hdist)).1]
    have hne1 : s1 + z ≠ 1 := by
      intro h1
      rw [h1, Complex.one_im] at him_z
      linarith
    exact (analyticOn_riemannZeta (s1 + z) hne1).comp (analyticAt_const.add analyticAt_id)
  have hf1_0 : f1 0 ≠ 0 := by
    dsimp only [f1]
    rw [add_zero]
    exact riemannZeta_ne_zero_of_one_le_re (by dsimp only [s1]; simp; linarith)
  have hf1_B : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖f1 z‖ ≤ B1 := by
    intro z hz
    have hdist : ‖z‖ ≤ 1 / 2 := by simpa using Metric.mem_closedBall.mp hz
    have hre_d := abs_le.mp ((Complex.abs_re_le_norm z).trans hdist)
    have him_d := abs_le.mp ((Complex.abs_im_le_norm z).trans hdist)
    have hs1_re : s1.re = 1 + ε := by dsimp only [s1, σ]; simp
    have hs1_im : s1.im = t := by dsimp only [s1]; simp
    have hlin := norm_riemannZeta_linear_le (z := s1 + z)
      (by rw [Complex.add_re, hs1_re]; linarith)
      (by rw [Complex.add_re, hs1_re]; linarith)
      (by rw [Complex.add_im, hs1_im]; linarith)
    dsimp only [f1, B1]
    rw [Complex.add_im, hs1_im] at hlin
    linarith
  have hM1_gt1 : 1 < M1 := by
    dsimp only [M1]
    rw [one_lt_div hε0]
    linarith
  have hBM1 : B1 / ‖f1 0‖ ≤ M1 := by
    have hlow : ε / 2 ≤ ‖f1 0‖ := by
      dsimp only [f1]
      rw [add_zero, hs1_eq]
      exact norm_riemannZeta_ge_of_one_add hε0 hε_lt_half t
    have hdiv : B1 / ‖f1 0‖ ≤ B1 / (ε / 2) :=
      div_le_div_of_nonneg_left (by dsimp only [B1]; linarith) (by positivity) hlow
    have heq : B1 / (ε / 2) = M1 := by dsimp only [B1, M1]; field_simp [hε0.ne']; ring
    linarith
  have hf1_zeros : ∀ u ∈ Metric.ball (0 : ℂ) (1 / 2), f1 u = 0 → u.re ≤ 0 := by
    intro u _ hfu
    by_contra hgt
    have hge1 : 1 ≤ (s1 + u).re := by
      have hs1_re : s1.re = 1 + ε := by dsimp only [s1, σ]; simp
      rw [Complex.add_re, hs1_re]
      linarith
    exact riemannZeta_ne_zero_of_one_le_re hge1 hfu
  have hlandau1 := (landau_neg_logDeriv_le (by norm_num : (0 : ℝ) < 1 / 2) hM1_gt1
    hf1_an hf1_0 hf1_B hBM1 hf1_zeros).2
  let u0 : ℂ := -((ε + δ : ℝ) : ℂ)
  have hu0_ball : u0 ∈ Metric.ball (0 : ℂ) (1 / 2) := by
    rw [mem_ball_zero_iff]
    dsimp only [u0]
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεδ_pos]
    linarith
  have hs1_add_u0 : s1 + u0 = s := by
    apply Complex.ext
    · dsimp only [s1, u0, σ, δ]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero, Complex.neg_re]
      ring
    · dsimp only [s1, u0, t]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero,
        Complex.ofReal_re, Complex.I_im, mul_one, zero_add, Complex.neg_im, neg_zero, add_zero]
  have hf1_u0 : f1 u0 = 0 := by
    dsimp only [f1]
    rw [hs1_add_u0]
    exact hs0
  have hlogDeriv_f1 : logDeriv f1 0 = logDeriv riemannZeta s1 := by
    have h1 : f1 = riemannZeta ∘ fun z ↦ s1 + z := rfl
    rw [h1, logDeriv_comp]
    · simp
    · exact differentiableAt_riemannZeta (by
        intro h
        have := congrArg Complex.im h
        simp only [add_zero, s1, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, mul_zero, Complex.ofReal_re, Complex.I_im, mul_one, zero_add,
          Complex.one_im] at this
        linarith)
    · exact (differentiableAt_const s1).add differentiableAt_id
  have hbound1 : -(logDeriv riemannZeta s1).re ≤
      4 * Real.log M1 - (1 / (ε + δ) - 4 * (ε + δ)) := by
    have h := hlandau1 u0 hu0_ball hf1_u0
    rw [hlogDeriv_f1] at h
    have hu0_re : -u0.re = ε + δ := by dsimp only [u0]; simp
    have hu0_norm : ‖u0‖ = ε + δ := by
      dsimp only [u0]
      rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hεδ_pos]
    rw [hu0_re, hu0_norm] at h
    have halg1 : 2 * Real.log M1 / (1 / 2) = 4 * Real.log M1 := by ring
    have halg2 : (ε + δ) * (1 / (ε + δ) ^ 2 - 1 / (1 / 2 : ℝ) ^ 2) =
        1 / (ε + δ) - 4 * (ε + δ) := by
      field_simp [hεδ_pos.ne']
      ring
    linarith
  -- Landau bound at s2 = σ + 2 * t * I with R = 1 / 2
  let f2 : ℂ → ℂ := fun z ↦ riemannZeta (s2 + z)
  let B2 : ℝ := 4 * (t + 4)
  let M2 : ℝ := 8 * (t + 4) / ε
  have hf2_an : AnalyticOnNhd ℂ f2 (Metric.closedBall 0 (1 / 2)) := by
    intro z hz
    have hdist : ‖z‖ ≤ 1 / 2 := by simpa using Metric.mem_closedBall.mp hz
    have him_z : (s2 + z).im ≥ 19 / 2 := by
      have h1 := Complex.abs_im_le_norm z
      have hs2_im : s2.im = 2 * t := by dsimp only [s2]; simp
      rw [Complex.add_im, hs2_im]
      linarith [(abs_le.mp (h1.trans hdist)).1]
    have hne1 : s2 + z ≠ 1 := by
      intro h1
      rw [h1, Complex.one_im] at him_z
      linarith
    exact (analyticOn_riemannZeta (s2 + z) hne1).comp (analyticAt_const.add analyticAt_id)
  have hf2_0 : f2 0 ≠ 0 := by
    dsimp only [f2]
    rw [add_zero]
    exact riemannZeta_ne_zero_of_one_le_re (by dsimp only [s2]; simp; linarith)
  have hf2_B : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 2), ‖f2 z‖ ≤ B2 := by
    intro z hz
    have hdist : ‖z‖ ≤ 1 / 2 := by simpa using Metric.mem_closedBall.mp hz
    have hre_d := abs_le.mp ((Complex.abs_re_le_norm z).trans hdist)
    have him_d := abs_le.mp ((Complex.abs_im_le_norm z).trans hdist)
    have hs2_re : s2.re = 1 + ε := by dsimp only [s2, σ]; simp
    have hs2_im : s2.im = 2 * t := by dsimp only [s2]; simp
    have hlin := norm_riemannZeta_linear_le (z := s2 + z)
      (by rw [Complex.add_re, hs2_re]; linarith)
      (by rw [Complex.add_re, hs2_re]; linarith)
      (by rw [Complex.add_im, hs2_im]; linarith)
    dsimp only [f2, B2]
    rw [Complex.add_im, hs2_im] at hlin
    linarith
  have hM2_gt1 : 1 < M2 := by
    dsimp only [M2]
    rw [one_lt_div hε0]
    linarith
  have hBM2 : B2 / ‖f2 0‖ ≤ M2 := by
    have hlow : ε / 2 ≤ ‖f2 0‖ := by
      dsimp only [f2]
      rw [add_zero, hs2_eq]
      exact norm_riemannZeta_ge_of_one_add hε0 hε_lt_half (2 * t)
    have hdiv : B2 / ‖f2 0‖ ≤ B2 / (ε / 2) :=
      div_le_div_of_nonneg_left (by dsimp only [B2]; linarith) (by positivity) hlow
    have heq : B2 / (ε / 2) = M2 := by dsimp only [B2, M2]; field_simp [hε0.ne']; ring
    linarith
  have hf2_zeros : ∀ u ∈ Metric.ball (0 : ℂ) (1 / 2), f2 u = 0 → u.re ≤ 0 := by
    intro u _ hfu
    by_contra hgt
    have hge1 : 1 ≤ (s2 + u).re := by
      have hs2_re : s2.re = 1 + ε := by dsimp only [s2, σ]; simp
      rw [Complex.add_re, hs2_re]
      linarith
    exact riemannZeta_ne_zero_of_one_le_re hge1 hfu
  have hlogDeriv_f2 : logDeriv f2 0 = logDeriv riemannZeta s2 := by
    have h1 : f2 = riemannZeta ∘ fun z ↦ s2 + z := rfl
    rw [h1, logDeriv_comp]
    · simp
    · exact differentiableAt_riemannZeta (by
        intro h
        have := congrArg Complex.im h
        simp [s2] at this
        linarith)
    · exact (differentiableAt_const s2).add differentiableAt_id
  have hbound2 : -(logDeriv riemannZeta s2).re ≤ 4 * Real.log M2 := by
    have h := (landau_neg_logDeriv_le (by norm_num : (0 : ℝ) < 1 / 2) hM2_gt1
      hf2_an hf2_0 hf2_B hBM2 hf2_zeros).1
    rw [hlogDeriv_f2] at h
    have halg : 2 * Real.log M2 / (1 / 2) = 4 * Real.log M2 := by ring
    linarith
  -- Combine via 3-4-1 inequality
  have h341 := three_four_one_neg_logDeriv hσ_gt1 t
  have hcomb : 4 / (ε + δ) ≤
      3 / ε + 48 + 16 * (ε + δ) + 16 * Real.log M1 + 4 * Real.log M2 := by
    change 0 ≤ 3 * (-(logDeriv riemannZeta (σ : ℂ)).re) +
        4 * (-(logDeriv riemannZeta s1).re) + (-(logDeriv riemannZeta s2).re) at h341
    have h4div : 4 * (1 / (ε + δ)) = 4 / (ε + δ) := by ring
    have h3div : 3 * (1 / ε) = 3 / ε := by ring
    linarith only [h341, hpole, hbound1, hbound2, h4div, h3div]
  -- Bound log M1 and log M2 in terms of L
  have hlog_t4 : Real.log (t + 4) < 1 + L := by
    have h1 : Real.log (t + 4) ≤ Real.log (2 * (t + 2)) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    dsimp only [L]
    linarith [log_two_lt_one]
  have hlog_L : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hL_pos
  have hlogM1 : Real.log M1 < 8 * L := by
    have hM1_eq : M1 = 1600 * (t + 4) * L := by
      dsimp only [M1, ε]
      field_simp [hL_pos.ne']
      ring
    rw [hM1_eq, Real.log_mul (by positivity) hL_pos.ne', Real.log_mul (by norm_num) (by linarith)]
    linarith [log_1600_lt_eight]
  have hlogM2 : Real.log M2 < 8 * L := by
    have hM2_eq : M2 = 3200 * (t + 4) * L := by
      dsimp only [M2, ε]
      field_simp [hL_pos.ne']
      ring
    rw [hM2_eq, Real.log_mul (by positivity) hL_pos.ne', Real.log_mul (by norm_num) (by linarith)]
    linarith [log_3200_lt_nine]
  have h3eps : 3 / ε = 1200 * L := by
    dsimp only [ε]
    field_simp [hL_pos.ne']
    ring
  have hrhs_lt : 3 / ε + 48 + 16 * (ε + δ) + 16 * Real.log M1 + 4 * Real.log M2 < 1400 * L := by
    linarith
  have hlhs_ge : (40000 / 27 : ℝ) * L ≤ 4 / (ε + δ) := by
    have h1 : 4 / ((27 / 10000) / L) ≤ 4 / (ε + δ) :=
      div_le_div_of_nonneg_left (by norm_num) hεδ_pos hεδ_le
    have h2 : 4 / ((27 / 10000) / L) = (40000 / 27 : ℝ) * L := by
      field_simp [hL_pos.ne']
      ring
    linarith
  linarith
