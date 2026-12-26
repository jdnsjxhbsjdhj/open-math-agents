import OMAReductions.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

-- Credit: @bigdegenenergy

/-!
Proof of `RiemannHypothesis.weil_positivity_criterion_rhs.R1.H1.R1.H3.R1.H2`.

We prove the explicit polylogarithmic zero-free region near `Re(s) = 1`:
for all `s : ℂ` with `1 / 2 < s.re < 1`, `5 / 2 < s.im`, and
`1 - 1 / (600000000 * (Real.log (s.im + 2)) ^ 9) ≤ s.re`, we have `riemannZeta s ≠ 0`.

Method:
1. Establish the Euler-Maclaurin continuation `riemannZeta s = s * (1 / (s - 1) - cTermTSum s)`
   and telescope `k` steps by integration by parts to obtain
   `riemannZeta s = (∑ n ∈ Finset.range (k + 1), ((n + 1 : ℝ) : ℂ) ^ (-s)) + ((k + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) - s * ∑' n, cTerm (n + k) s`.
2. Choosing `k = ⌊z.im⌋₊ + 1` on `1 / 2 ≤ z.re ≤ 2`, `2 ≤ z.im`, `1 - 1 / (2 * Real.log (z.im + 2)) ≤ z.re`,
   we bound the finite Dirichlet sum, pole term, and tail to obtain `‖riemannZeta z‖ ≤ 6 * Real.log (z.im + 2)`.
3. Cauchy's derivative estimate on the ball of radius `r = 1 / (3 * Real.log (c.im + 3))` yields
   `‖deriv riemannZeta c‖ ≤ 18 * (Real.log (c.im + 3)) ^ 2 ≤ 26 * (Real.log (c.im + 2)) ^ 2`
   for `1 - 1 / (6 * Real.log (c.im + 3)) ≤ c.re ≤ 3 / 2` and `5 / 2 < c.im`.
4. If `riemannZeta s = 0` with `ε = 1 - s.re` and `t = s.im > 5 / 2`, the mean value theorem gives
   `‖riemannZeta (1 + ε + I * t)‖ ≤ 52 * ε * (Real.log (t + 2)) ^ 2`, while
   `‖riemannZeta (1 + ε)‖ ≤ 2 / ε` and `‖riemannZeta (1 + ε + 2 * I * t)‖ ≤ 9 * Real.log (t + 2)`.
5. The 3-4-1 inequality (`DirichletCharacter.norm_LFunction_product_ge_one` for modulus `1`) gives
   `1 ≤ 526436352 * ε * (Real.log (t + 2)) ^ 9`, contradicting `ε ≤ 1 / (600000000 * (Real.log (t + 2)) ^ 9)`.
-/

namespace OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H2

open Real Complex MeasureTheory Filter Topology Set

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

private lemma hasSum_majTerm_shift (k : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    HasSum (fun n : ℕ ↦ majTerm σ (n + k)) ((1 / (2 * σ)) * (k + 1 : ℝ) ^ (-σ)) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ majTerm σ (n + k) := by
    intro n
    dsimp only [majTerm]
    apply mul_nonneg (by positivity)
    rw [sub_nonneg]
    have h1 : (0 : ℝ) < ((n + k : ℕ) + 1 : ℝ) := by positivity
    have h2 : ((n + k : ℕ) + 1 : ℝ) ≤ ((n + k : ℕ) + 2 : ℝ) := by linarith
    rw [Real.rpow_neg h1.le, Real.rpow_neg (by linarith)]
    exact inv_anti₀ (Real.rpow_pos_of_pos h1 _) (Real.rpow_le_rpow h1.le h2 hσ.le)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hsum : ∀ N : ℕ, ∑ n ∈ Finset.range N, majTerm σ (n + k) =
      (1 / (2 * σ)) * ((k + 1 : ℝ) ^ (-σ) - ((N + k : ℕ) + 1 : ℝ) ^ (-σ)) := by
    intro N
    induction N with
    | zero =>
      simp [majTerm]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp only [majTerm]
      push_cast
      have hcast : ((N : ℝ) + 1 + (k : ℝ) + 1) = ((N : ℝ) + (k : ℝ) + 2) := by ring
      rw [hcast]
      ring
  simp_rw [hsum]
  have htend : Tendsto (fun N : ℕ ↦ ((N + k : ℕ) + 1 : ℝ) ^ (-σ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ x ^ (-σ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hσ
    have h2 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + (k + 1 : ℝ))) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h3 : (fun N : ℕ ↦ ((N + k : ℕ) + 1 : ℝ) ^ (-σ)) =
        (fun N : ℕ ↦ ((N : ℝ) + (k + 1 : ℝ)) ^ (-σ)) := by
      funext N
      push_cast
      ring_nf
    rw [h3]
    exact h1.comp h2
  have h2 : Tendsto (fun N : ℕ ↦ (1 / (2 * σ)) * ((k + 1 : ℝ) ^ (-σ) - ((N + k : ℕ) + 1 : ℝ) ^ (-σ)))
      atTop (𝓝 ((1 / (2 * σ)) * ((k + 1 : ℝ) ^ (-σ) - 0))) :=
    (tendsto_const_nhds.sub htend).const_mul _
  simpa using h2

private lemma hasSum_majTerm {σ : ℝ} (hσ : 0 < σ) :
    HasSum (majTerm σ) (1 / (2 * σ)) := by
  simpa using hasSum_majTerm_shift 0 hσ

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

lemma norm_cTerm_tail_le (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖∑' n : ℕ, cTerm (n + k) s‖ ≤ (1 / (2 * s.re)) * (k + 1 : ℝ) ^ (-s.re) := by
  have hmaj := hasSum_majTerm_shift k hs
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖cTerm (n + k) s‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_cTerm_le hs le_rfl (n + k))
      hmaj.summable
  calc ‖∑' n : ℕ, cTerm (n + k) s‖
      ≤ ∑' n : ℕ, ‖cTerm (n + k) s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, majTerm s.re (n + k) :=
        hnorm_sum.tsum_le_tsum (fun n ↦ norm_cTerm_le hs le_rfl (n + k)) hmaj.summable
    _ = (1 / (2 * s.re)) * (k + 1 : ℝ) ^ (-s.re) := hmaj.tsum_eq

lemma norm_cTermTSum_le {s : ℂ} (hs : 0 < s.re) :
    ‖cTermTSum s‖ ≤ 1 / (2 * s.re) := by
  simpa [cTermTSum] using norm_cTerm_tail_le 0 hs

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

private lemma cTerm_step (k : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    -s * cTerm k s =
      ((k + 2 : ℝ) : ℂ) ^ (-s) + ((k + 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) -
      ((k + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) := by
  have hle : (k + 1 : ℝ) ≤ (k + 2 : ℝ) := by linarith
  have hsne : s ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hs
    exact lt_irrefl 0 hs
  have h1sne : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hs1ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  let H : ℝ → ℂ := fun x ↦
    ((x - (k + 1 : ℝ) : ℝ) : ℂ) * (x : ℂ) ^ (-s) + (x : ℂ) ^ (1 - s) / (s - 1)
  let h : ℝ → ℂ := fun x ↦ -s * (((x - (k + 1 : ℝ) : ℝ) : ℂ) / (x : ℂ) ^ (s + 1))
  have hderiv : ∀ x ∈ uIcc (k + 1 : ℝ) (k + 2 : ℝ), HasDerivAt H (h x) x := by
    intro x hx
    rw [uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
    have hxne : x ≠ 0 := hxpos.ne'
    have hu : HasDerivAt (fun t : ℝ ↦ ((t - (k + 1 : ℝ) : ℝ) : ℂ)) (1 : ℂ) x := by
      simpa using ((hasDerivAt_id x).sub_const (k + 1 : ℝ)).ofReal_comp
    have hp1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (-s * (x : ℂ) ^ (-(s + 1))) x := by
      have hd := hasDerivAt_ofReal_cpow_const hxne (r := -s) (neg_ne_zero.mpr hsne)
      convert hd using 2
      ring
    have hp2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (1 - s) / (s - 1)) (-(x : ℂ) ^ (-s)) x := by
      have hd := (hasDerivAt_ofReal_cpow_const hxne (r := 1 - s) h1sne).div_const (s - 1)
      refine hd.congr_deriv ?_
      have hexp : (1 - s) - 1 = -s := by ring
      rw [hexp]
      field_simp [hs1ne]
      ring
    have hH := (hu.mul hp1).add hp2
    refine hH.congr_deriv ?_
    dsimp only [h]
    rw [Complex.cpow_neg (x : ℂ) (s + 1), div_eq_mul_inv]
    ring
  have hcont : ContinuousOn h (uIcc (k + 1 : ℝ) (k + 2 : ℝ)) := by
    rw [uIcc_of_le hle]
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) ?_ ?_)
    · refine continuousOn_of_forall_continuousAt fun x hx ↦
        Complex.continuousAt_ofReal_cpow_const x (s + 1) (Or.inr ?_)
      exact (show (0 : ℝ) < x by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]).ne'
    · intro x hx h0
      have hxpos : 0 < x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
      have hn0 : ‖(x : ℂ) ^ (s + 1)‖ = 0 := by rw [h0, norm_zero]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hxpos] at hn0
      exact (Real.rpow_pos_of_pos hxpos _).ne' hn0
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hint : ∫ x : ℝ in (k + 1 : ℝ)..(k + 2 : ℝ), h x = -s * cTerm k s := by
    dsimp only [h, cTerm]
    exact intervalIntegral.integral_const_mul _ _
  have hHa : H (k + 1 : ℝ) = ((k + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) := by
    dsimp only [H]
    simp
  have hHb : H (k + 2 : ℝ) = ((k + 2 : ℝ) : ℂ) ^ (-s) + ((k + 2 : ℝ) : ℂ) ^ (1 - s) / (s - 1) := by
    dsimp only [H]
    have h1 : (k + 2 : ℝ) - (k + 1 : ℝ) = 1 := by ring
    rw [h1]
    simp
  rw [hint, hHa, hHb] at hftc
  exact hftc

lemma riemannZeta_eq_eulerMaclaurin_trunc (k : ℕ) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Finset.range (k + 1), ((n + 1 : ℝ) : ℂ) ^ (-s)) +
      ((k + 1 : ℝ) : ℂ) ^ (1 - s) / (s - 1) -
      s * ∑' n : ℕ, cTerm (n + k) s := by
  have hs1ne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  induction k with
  | zero =>
    rw [riemannZeta_eq_eulerMaclaurin hs hs1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add,
      Complex.ofReal_one, Complex.one_cpow, add_zero]
    change s * (1 / (s - 1) - cTermTSum s) = 1 + 1 / (s - 1) - s * cTermTSum s
    field_simp [hs1ne]
    ring
  | succ k ih =>
    rw [ih]
    have hsum_shift : Summable (fun n : ℕ ↦ cTerm (n + k) s) :=
      (summable_nat_add_iff k).mpr (summable_cTerm hs)
    have hsplit : (∑' n : ℕ, cTerm (n + k) s) = cTerm k s + ∑' n : ℕ, cTerm (n + (k + 1)) s := by
      have h1 := hsum_shift.tsum_eq_zero_add
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1
    rw [hsplit, Finset.sum_range_succ _ (k + 1)]
    have hstep := cTerm_step k hs hs1
    have hcast : (((k + 1 : ℕ) + 1 : ℝ) : ℂ) = ((k + 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast]
    linear_combination hstep

private lemma sum_inv_le_one_add_log (k : ℕ) :
    ∑ n ∈ Finset.range (k + 1), (1 / (n + 1 : ℝ)) ≤ 1 + Real.log (k + 1 : ℝ) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hk2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk1 hk2)
    rw [Real.log_div hk1.ne' hk2.ne'] at hlog
    have hsub : (k + 1 : ℝ) / (k + 2 : ℝ) - 1 = -(1 / (k + 2 : ℝ)) := by
      field_simp [hk2.ne']
      ring
    rw [hsub] at hlog
    have hcast : ((k + 1 : ℕ) + 1 : ℝ) = (k + 2 : ℝ) := by push_cast; ring
    rw [hcast]
    linarith

private lemma exp_half_le : Real.exp (1 / 2) ≤ 7 / 4 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
  nlinarith

private lemma four_thirds_lt_log_four : (4 / 3 : ℝ) < Real.log 4 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp4_lt : Real.exp 4 < 64 := by
    rw [h4]
    have h2 : Real.exp 1 ^ 2 < 8 := by nlinarith
    have h4' : Real.exp 1 ^ 4 = (Real.exp 1 ^ 2) ^ 2 := by ring
    rw [h4']
    nlinarith
  have hcube : Real.exp (4 / 3) ^ 3 = Real.exp 4 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hexp_pos : 0 < Real.exp (4 / 3) := Real.exp_pos _
  have hexp_lt : Real.exp (4 / 3) < 4 := by
    by_contra hge
    have h4le : (4 : ℝ) ≤ Real.exp (4 / 3) := not_lt.mp hge
    have h64 : (4 : ℝ) ^ 3 ≤ Real.exp (4 / 3) ^ 3 := pow_le_pow_left₀ (by norm_num) h4le 3
    norm_num at h64
    linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4)).mpr hexp_lt

private lemma log_add_three_le {t : ℝ} (ht : 5 / 2 < t) :
    Real.log (t + 3) ≤ (6 / 5) * Real.log (t + 2) := by
  have hu : 0 < t - 5 / 2 := by linarith
  have hpoly : (t + 2) ^ 6 - (t + 3) ^ 5 =
      (t - 5 / 2) ^ 6 + 26 * (t - 5 / 2) ^ 5 + 1105 / 4 * (t - 5 / 2) ^ 4 +
      1520 * (t - 5 / 2) ^ 3 + 71795 / 16 * (t - 5 / 2) ^ 2 +
      51971 / 8 * (t - 5 / 2) + 209339 / 64 := by ring
  have hle : (t + 3) ^ 5 ≤ (t + 2) ^ 6 := by
    have hpos : 0 < (t + 2) ^ 6 - (t + 3) ^ 5 := by rw [hpoly]; positivity
    linarith
  have hlog := Real.log_le_log (by positivity : 0 < (t + 3) ^ 5) hle
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma log_two_mul_add_two_le {t : ℝ} (ht : 5 / 2 < t) :
    Real.log (2 * t + 2) ≤ (3 / 2) * Real.log (t + 2) := by
  have hu : 0 < t - 5 / 2 := by linarith
  have hpoly : (t + 2) ^ 3 - (2 * t + 2) ^ 2 =
      (t - 5 / 2) ^ 3 + 19 / 2 * (t - 5 / 2) ^ 2 + 131 / 4 * (t - 5 / 2) + 337 / 8 := by ring
  have hle : (2 * t + 2) ^ 2 ≤ (t + 2) ^ 3 := by
    have hpos : 0 < (t + 2) ^ 3 - (2 * t + 2) ^ 2 := by rw [hpoly]; positivity
    linarith
  have hlog := Real.log_le_log (by positivity : 0 < (2 * t + 2) ^ 2) hle
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

lemma norm_riemannZeta_log_le {z : ℂ} (hre1 : 1 / 2 ≤ z.re) (hre2 : z.re ≤ 2)
    (him : 2 ≤ z.im) (hlog : 1 - 1 / (2 * Real.log (z.im + 2)) ≤ z.re) :
    ‖riemannZeta z‖ ≤ 6 * Real.log (z.im + 2) := by
  have hz_pos : 0 < z.re := by linarith
  have hz1 : z ≠ 1 := by
    intro h
    rw [h, Complex.one_im] at him
    linarith
  have hL_gt : (4 / 3 : ℝ) < Real.log (z.im + 2) :=
    four_thirds_lt_log_four.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hL_pos : 0 < Real.log (z.im + 2) := by linarith
  let k : ℕ := ⌊z.im⌋₊ + 1
  let M : ℝ := (k + 1 : ℝ)
  have hM_le : M ≤ z.im + 2 := by
    dsimp only [M, k]
    push_cast
    have hfl : (⌊z.im⌋₊ : ℝ) ≤ z.im := Nat.floor_le (by linarith)
    linarith
  have hM_gt : z.im + 1 < M := by
    dsimp only [M, k]
    push_cast
    have hfl : z.im < (⌊z.im⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one z.im
    linarith
  have hM_pos : 0 < M := by linarith
  have hM_ge1 : 1 ≤ M := by linarith
  have hM_pow : M ^ (1 - z.re) ≤ 7 / 4 := by
    rcases le_or_gt 1 z.re with hge1 | hlt1
    · have h1 : M ^ (1 - z.re) ≤ M ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hM_ge1 (by linarith)
      rw [Real.rpow_zero] at h1
      linarith
    · have hlogM_le : Real.log M ≤ Real.log (z.im + 2) := Real.log_le_log hM_pos hM_le
      have hlogM_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM_ge1
      have h1mz_le : 1 - z.re ≤ 1 / (2 * Real.log (z.im + 2)) := by linarith
      have hprod_le : Real.log M * (1 - z.re) ≤ 1 / 2 := by
        calc Real.log M * (1 - z.re)
            ≤ Real.log (z.im + 2) * (1 / (2 * Real.log (z.im + 2))) :=
              mul_le_mul hlogM_le h1mz_le (by linarith) hL_pos.le
          _ = 1 / 2 := by field_simp [hL_pos.ne']
      rw [Real.rpow_def_of_pos hM_pos]
      exact (Real.exp_le_exp.mpr hprod_le).trans exp_half_le
  rw [riemannZeta_eq_eulerMaclaurin_trunc k hz_pos hz1]
  have hterm1 : ‖∑ n ∈ Finset.range (k + 1), ((n + 1 : ℝ) : ℂ) ^ (-z)‖ ≤
      (7 / 4) * (1 + Real.log (z.im + 2)) := by
    have htri : ‖∑ n ∈ Finset.range (k + 1), ((n + 1 : ℝ) : ℂ) ^ (-z)‖ ≤
        ∑ n ∈ Finset.range (k + 1), ‖((n + 1 : ℝ) : ℂ) ^ (-z)‖ := norm_sum_le _ _
    have hpt : ∀ n ∈ Finset.range (k + 1),
        ‖((n + 1 : ℝ) : ℂ) ^ (-z)‖ ≤ (7 / 4) * (1 / (n + 1 : ℝ)) := by
      intro n hn
      have hn_lt : n < k + 1 := Finset.mem_range.mp hn
      have hn_le_M : (n + 1 : ℝ) ≤ M := by
        dsimp only [M]
        exact_mod_cast hn_lt
      have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hn_ge1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
      have hsplit : (n + 1 : ℝ) ^ (-z.re) = (n + 1 : ℝ) ^ (1 - z.re) * (1 / (n + 1 : ℝ)) := by
        have h1 : (n + 1 : ℝ) ^ (1 - z.re) = (n + 1 : ℝ) ^ (1 : ℝ) * (n + 1 : ℝ) ^ (-z.re) := by
          rw [← Real.rpow_add hn_pos]
          ring_nf
        rw [Real.rpow_one] at h1
        rw [h1]
        field_simp [hn_pos.ne']
      rw [hsplit]
      have hnpow : (n + 1 : ℝ) ^ (1 - z.re) ≤ 7 / 4 := by
        rcases le_or_gt 1 z.re with hge1 | hlt1
        · have h1 : (n + 1 : ℝ) ^ (1 - z.re) ≤ (n + 1 : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
          rw [Real.rpow_zero] at h1
          linarith
        · exact (Real.rpow_le_rpow hn_pos.le hn_le_M (by linarith)).trans hM_pow
      exact mul_le_mul_of_nonneg_right hnpow (by positivity)
    calc ‖∑ n ∈ Finset.range (k + 1), ((n + 1 : ℝ) : ℂ) ^ (-z)‖
        ≤ ∑ n ∈ Finset.range (k + 1), ‖((n + 1 : ℝ) : ℂ) ^ (-z)‖ := htri
      _ ≤ ∑ n ∈ Finset.range (k + 1), (7 / 4) * (1 / (n + 1 : ℝ)) := Finset.sum_le_sum hpt
      _ = (7 / 4) * ∑ n ∈ Finset.range (k + 1), (1 / (n + 1 : ℝ)) := by rw [← Finset.mul_sum]
      _ ≤ (7 / 4) * (1 + Real.log M) :=
          mul_le_mul_of_nonneg_left (sum_inv_le_one_add_log k) (by norm_num)
      _ ≤ (7 / 4) * (1 + Real.log (z.im + 2)) := by
          have : Real.log M ≤ Real.log (z.im + 2) := Real.log_le_log hM_pos hM_le
          linarith
  have hterm2 : ‖((k + 1 : ℝ) : ℂ) ^ (1 - z) / (z - 1)‖ ≤ 7 / 8 := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hM_pos]
    simp only [Complex.sub_re, Complex.one_re]
    have hzm1_ge : 2 ≤ ‖z - 1‖ := by
      have h1 := Complex.abs_im_le_norm (z - 1)
      simp only [Complex.sub_im, Complex.one_im, sub_zero, abs_of_pos (by linarith : 0 < z.im)] at h1
      linarith
    have hdiv : M ^ (1 - z.re) / ‖z - 1‖ ≤ (7 / 4) / 2 :=
      div_le_div₀ (by norm_num) hM_pow (by norm_num) hzm1_ge
    linarith
  have hterm3 : ‖z * ∑' n : ℕ, cTerm (n + k) z‖ ≤ 7 / 3 := by
    rw [norm_mul]
    have hnorm_z : ‖z‖ ≤ z.im + 2 := by
      have h1 := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_pos hz_pos, abs_of_pos (by linarith : 0 < z.im)] at h1
      linarith
    have htail := norm_cTerm_tail_le k hz_pos
    have hinv_re : 1 / (2 * z.re) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    have htail2 : ‖∑' n : ℕ, cTerm (n + k) z‖ ≤ M ^ (-z.re) := by
      calc ‖∑' n : ℕ, cTerm (n + k) z‖
          ≤ (1 / (2 * z.re)) * M ^ (-z.re) := htail
        _ ≤ 1 * M ^ (-z.re) :=
            mul_le_mul_of_nonneg_right hinv_re (Real.rpow_pos_of_pos hM_pos _).le
        _ = M ^ (-z.re) := one_mul _
    have hM_split : M ^ (-z.re) = M ^ (1 - z.re) / M := by
      have h1 : M ^ (1 - z.re) = M ^ (1 : ℝ) * M ^ (-z.re) := by
        rw [← Real.rpow_add hM_pos]
        ring_nf
      rw [Real.rpow_one] at h1
      rw [h1]
      field_simp [hM_pos.ne']
    have hrat : (z.im + 2) / M ≤ 4 / 3 := by
      rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    calc ‖z‖ * ‖∑' n : ℕ, cTerm (n + k) z‖
        ≤ (z.im + 2) * M ^ (-z.re) :=
          mul_le_mul hnorm_z htail2 (norm_nonneg _) (by linarith)
      _ = ((z.im + 2) / M) * M ^ (1 - z.re) := by
          rw [hM_split]
          ring
      _ ≤ (4 / 3) * (7 / 4) :=
          mul_le_mul hrat hM_pow (Real.rpow_pos_of_pos hM_pos _).le (by norm_num)
      _ = 7 / 3 := by norm_num
  have hcomb : ‖(∑ n ∈ Finset.range (k + 1), ((n + 1 : ℝ) : ℂ) ^ (-z)) +
      ((k + 1 : ℝ) : ℂ) ^ (1 - z) / (z - 1) - z * ∑' n : ℕ, cTerm (n + k) z‖ ≤
      (7 / 4) * (1 + Real.log (z.im + 2)) + 7 / 8 + 7 / 3 := by
    have h1 := norm_sub_le
      ((∑ n ∈ Finset.range (k + 1), ((n + 1 : ℝ) : ℂ) ^ (-z)) + ((k + 1 : ℝ) : ℂ) ^ (1 - z) / (z - 1))
      (z * ∑' n : ℕ, cTerm (n + k) z)
    have h2 := norm_add_le
      (∑ n ∈ Finset.range (k + 1), ((n + 1 : ℝ) : ℂ) ^ (-z))
      (((k + 1 : ℝ) : ℂ) ^ (1 - z) / (z - 1))
    linarith
  linarith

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

lemma norm_deriv_riemannZeta_log_le {c : ℂ} (hre1 : 1 - 1 / (6 * Real.log (c.im + 3)) ≤ c.re)
    (hre2 : c.re ≤ 3 / 2) (him : 5 / 2 < c.im) :
    ‖deriv riemannZeta c‖ ≤ 18 * (Real.log (c.im + 3)) ^ 2 := by
  have hL3_gt : (4 / 3 : ℝ) < Real.log (c.im + 3) :=
    four_thirds_lt_log_four.trans_le (Real.log_le_log (by norm_num) (by linarith))
  have hL3_pos : 0 < Real.log (c.im + 3) := by linarith
  let r : ℝ := 1 / (3 * Real.log (c.im + 3))
  have hr_pos : 0 < r := one_div_pos.mpr (by linarith)
  have hr_lt : r < 1 / 4 := by
    dsimp only [r]
    rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hclosed : ∀ z ∈ Metric.closedBall c r,
      1 / 2 ≤ z.re ∧ z.re ≤ 2 ∧ 2 ≤ z.im ∧
      1 - 1 / (2 * Real.log (z.im + 2)) ≤ z.re ∧ z.im + 2 ≤ c.im + 3 := by
    intro z hz
    have hdist : ‖z - c‖ ≤ r := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hz
    have hre_d : |z.re - c.re| ≤ r := by
      have h1 := Complex.abs_re_le_norm (z - c)
      simp only [Complex.sub_re] at h1
      exact h1.trans hdist
    have him_d : |z.im - c.im| ≤ r := by
      have h1 := Complex.abs_im_le_norm (z - c)
      simp only [Complex.sub_im] at h1
      exact h1.trans hdist
    obtain ⟨hre_l, hre_u⟩ := abs_le.mp hre_d
    obtain ⟨him_l, him_u⟩ := abs_le.mp him_d
    have hzim_ge : 2 ≤ z.im := by linarith
    have hzim_le : z.im + 2 ≤ c.im + 3 := by linarith
    have hLz_pos : 0 < Real.log (z.im + 2) :=
      (by norm_num : (0 : ℝ) < 4 / 3).trans
        (four_thirds_lt_log_four.trans_le (Real.log_le_log (by norm_num) (by linarith)))
    have hLz_le : Real.log (z.im + 2) ≤ Real.log (c.im + 3) :=
      Real.log_le_log (by linarith) hzim_le
    have hinv_le : 1 / (2 * Real.log (c.im + 3)) ≤ 1 / (2 * Real.log (z.im + 2)) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hcomb_r : 1 / (6 * Real.log (c.im + 3)) + r = 1 / (2 * Real.log (c.im + 3)) := by
      dsimp only [r]
      field_simp [hL3_pos.ne']
      ring
    have hzre_ge_L3 : 1 - 1 / (2 * Real.log (c.im + 3)) ≤ z.re := by linarith
    have hhalf_le : 1 / (2 * Real.log (c.im + 3)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
      linarith
    exact ⟨by linarith, by linarith, hzim_ge, by linarith, hzim_le⟩
  have hdiff_cl : ∀ z ∈ Metric.closedBall c r, DifferentiableAt ℂ riemannZeta z := by
    intro z hz
    have hz_im := (hclosed z hz).2.2.1
    refine differentiableAt_riemannZeta ?_
    intro h1
    rw [h1, Complex.one_im] at hz_im
    linarith
  have hd : DiffContOnCl ℂ riemannZeta (Metric.ball c r) := by
    refine ⟨?_, ?_⟩
    · intro z hz
      exact (hdiff_cl z (Metric.ball_subset_closedBall hz)).differentiableWithinAt
    · intro z hz
      exact (hdiff_cl z (Metric.closure_ball_subset_closedBall hz)).continuousAt.continuousWithinAt
  have hbound : ∀ z ∈ Metric.sphere c r, ‖riemannZeta z‖ ≤ 6 * Real.log (c.im + 3) := by
    intro z hz
    obtain ⟨hz_r1, hz_r2, hz_i1, hz_log, hz_i2⟩ := hclosed z (Metric.sphere_subset_closedBall hz)
    have h1 := norm_riemannZeta_log_le hz_r1 hz_r2 hz_i1 hz_log
    have h2 : Real.log (z.im + 2) ≤ Real.log (c.im + 3) :=
      Real.log_le_log (by linarith) hz_i2
    linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (R := r) (C := 6 * Real.log (c.im + 3)) hr_pos hd hbound
  have hdiv : (6 * Real.log (c.im + 3)) / r = 18 * (Real.log (c.im + 3)) ^ 2 := by
    dsimp only [r]
    field_simp [hL3_pos.ne']
    ring
  linarith

lemma norm_riemannZeta_product_ge_one {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    1 ≤ ‖riemannZeta (1 + (ε : ℂ))‖ ^ 3 *
        ‖riemannZeta (1 + (ε : ℂ) + Complex.I * (t : ℂ))‖ ^ 4 *
        ‖riemannZeta (1 + (ε : ℂ) + 2 * Complex.I * (t : ℂ))‖ := by
  let χ : DirichletCharacter ℂ 1 := 1
  have hprod := DirichletCharacter.norm_LFunction_product_ge_one χ hε t
  have h0 : DirichletCharacter.LFunctionTrivChar 1 (1 + (ε : ℂ)) =
      riemannZeta (1 + (ε : ℂ)) := by
    rw [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  have h1 : DirichletCharacter.LFunction χ (1 + (ε : ℂ) + Complex.I * (t : ℂ)) =
      riemannZeta (1 + (ε : ℂ) + Complex.I * (t : ℂ)) := by
    rw [DirichletCharacter.LFunction_modOne_eq]
  have h2 : DirichletCharacter.LFunction (χ ^ 2) (1 + (ε : ℂ) + 2 * Complex.I * (t : ℂ)) =
      riemannZeta (1 + (ε : ℂ) + 2 * Complex.I * (t : ℂ)) := by
    rw [DirichletCharacter.LFunction_modOne_eq]
  rw [h0, h1, h2, norm_mul, norm_mul, norm_pow, norm_pow] at hprod
  exact hprod

end OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1.H2 := by
  intro s hs_gt hs_lt him_gt hnear hs0
  let ε : ℝ := 1 - s.re
  let t : ℝ := s.im
  let L : ℝ := Real.log (t + 2)
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hε1 : ε < 1 / 2 := by dsimp only [ε]; linarith
  have hL_gt : (4 / 3 : ℝ) < L := by
    dsimp only [L, t]
    exact OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H2.four_thirds_lt_log_four.trans_le
      (Real.log_le_log (by norm_num) (by linarith))
  have hL_pos : 0 < L := by linarith
  have hε_le : ε ≤ 1 / (600000000 * L ^ 9) := by
    dsimp only [ε, t, L]
    linarith
  have hL3_le : Real.log (t + 3) ≤ (6 / 5) * L :=
    OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H2.log_add_three_le him_gt
  have hL3_pos : 0 < Real.log (t + 3) :=
    hL_pos.trans_le (Real.log_le_log (by dsimp only [t]; linarith) (by linarith))
  have hL9_ge : L ≤ L ^ 9 := by
    have hL1 : 1 ≤ L := by linarith
    have h1 : L ^ 1 ≤ L ^ 9 := pow_le_pow_right₀ hL1 (by norm_num)
    simpa using h1
  have hε_small : ε ≤ 1 / (6 * Real.log (t + 3)) := by
    refine hε_le.trans ?_
    refine one_div_le_one_div_of_le (by linarith) ?_
    nlinarith
  let S : Set ℂ := {z : ℂ | 1 - 1 / (6 * Real.log (t + 3)) ≤ z.re ∧ z.re ≤ 3 / 2 ∧ z.im = t}
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    simp only [S, Set.mem_setOf_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero] at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  let w : ℂ := 1 + (ε : ℂ) + Complex.I * (t : ℂ)
  have hsS : s ∈ S := ⟨by dsimp only [ε] at hε_small; linarith, by linarith, rfl⟩
  have hwS : w ∈ S := by
    have hw_re : w.re = 1 + ε := by dsimp only [w]; simp
    have hw_im : w.im = t := by dsimp only [w]; simp
    have hinv_pos : 0 < 1 / (6 * Real.log (t + 3)) := one_div_pos.mpr (by linarith)
    exact ⟨by linarith, by linarith, hw_im⟩
  have hS_diff : ∀ z ∈ S, DifferentiableAt ℂ riemannZeta z := by
    intro z hz
    refine differentiableAt_riemannZeta ?_
    intro h1
    have himz : z.im = t := hz.2.2
    rw [h1, Complex.one_im] at himz
    dsimp only [t] at himz
    linarith
  have hS_deriv : ∀ z ∈ S, ‖deriv riemannZeta z‖ ≤ 26 * L ^ 2 := by
    intro z hz
    have h1 :=
      OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H2.norm_deriv_riemannZeta_log_le
        (c := z) (by rw [hz.2.2]; exact hz.1) hz.2.1 (by rw [hz.2.2]; exact him_gt)
    rw [hz.2.2] at h1
    have hsq : (Real.log (t + 3)) ^ 2 ≤ ((6 / 5) * L) ^ 2 := by nlinarith
    nlinarith
  have hmvt := hS_conv.norm_image_sub_le_of_norm_deriv_le hS_diff hS_deriv hsS hwS
  rw [hs0, sub_zero] at hmvt
  have hws : w - s = ((2 * ε : ℝ) : ℂ) := by
    apply Complex.ext
    · dsimp only [w, ε]
      simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re,
        Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_im,
        mul_zero, sub_zero, add_zero]
      ring
    · dsimp only [w, t]
      simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.ofReal_im,
        Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, Complex.ofReal_re,
        one_mul, zero_add, add_zero]
      ring
  have hnorm_ws : ‖w - s‖ = 2 * ε := by
    rw [hws, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hw_le : ‖riemannZeta w‖ ≤ 52 * ε * L ^ 2 := by
    rw [hnorm_ws] at hmvt
    nlinarith
  have h1_le : ‖riemannZeta (1 + (ε : ℂ))‖ ≤ 2 / ε :=
    OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H2.norm_riemannZeta_one_add_le
      hε0 hε1
  let w2 : ℂ := 1 + (ε : ℂ) + 2 * Complex.I * (t : ℂ)
  have hw2_le : ‖riemannZeta w2‖ ≤ 9 * L := by
    have hw2_re : w2.re = 1 + ε := by dsimp only [w2]; simp
    have hw2_im : w2.im = 2 * t := by dsimp only [w2]; simp
    have hL2_pos : 0 < Real.log (2 * t + 2) :=
      Real.log_pos (by dsimp only [t]; linarith)
    have hlog_cond : 1 - 1 / (2 * Real.log (w2.im + 2)) ≤ w2.re := by
      rw [hw2_re, hw2_im]
      have hpos : 0 < 1 / (2 * Real.log (2 * t + 2)) := one_div_pos.mpr (by linarith)
      linarith
    have h1 :=
      OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H2.norm_riemannZeta_log_le
        (z := w2) (by rw [hw2_re]; linarith) (by rw [hw2_re]; linarith)
        (by rw [hw2_im]; dsimp only [t]; linarith) hlog_cond
    rw [hw2_im] at h1
    have h2 :=
      OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H2.log_two_mul_add_two_le
        him_gt
    dsimp only [L]
    linarith
  have hprod :=
    OMA.P_RiemannHypothesis_weil_positivity_criterion_rhs_R1_H1_R1_H3_R1_H2.norm_riemannZeta_product_ge_one
      hε0 t
  have hpow3 : ‖riemannZeta (1 + (ε : ℂ))‖ ^ 3 ≤ (2 / ε) ^ 3 :=
    pow_le_pow_left₀ (norm_nonneg _) h1_le 3
  have hpow4 : ‖riemannZeta w‖ ^ 4 ≤ (52 * ε * L ^ 2) ^ 4 :=
    pow_le_pow_left₀ (norm_nonneg _) hw_le 4
  have hmul12 : ‖riemannZeta (1 + (ε : ℂ))‖ ^ 3 * ‖riemannZeta w‖ ^ 4 ≤
      (2 / ε) ^ 3 * (52 * ε * L ^ 2) ^ 4 :=
    mul_le_mul hpow3 hpow4 (by positivity) (by positivity)
  have hmul123 : ‖riemannZeta (1 + (ε : ℂ))‖ ^ 3 * ‖riemannZeta w‖ ^ 4 * ‖riemannZeta w2‖ ≤
      (2 / ε) ^ 3 * (52 * ε * L ^ 2) ^ 4 * (9 * L) :=
    mul_le_mul hmul12 hw2_le (norm_nonneg _) (by positivity)
  have hprod' : 1 ≤ (2 / ε) ^ 3 * (52 * ε * L ^ 2) ^ 4 * (9 * L) :=
    hprod.trans hmul123
  have halg : (2 / ε) ^ 3 * (52 * ε * L ^ 2) ^ 4 * (9 * L) =
      526436352 * ε * L ^ 9 := by
    field_simp [hε0.ne']
    ring
  rw [halg] at hprod'
  have hden_pos : 0 < 600000000 * L ^ 9 := by positivity
  have hε_mul : ε * (600000000 * L ^ 9) ≤ 1 := by
    rwa [le_div_iff₀ hden_pos] at hε_le
  nlinarith
