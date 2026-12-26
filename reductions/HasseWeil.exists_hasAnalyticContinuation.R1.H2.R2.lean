import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R1

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

-- Reduction HasseWeil.exists_hasAnalyticContinuation.R1.H2.R2 of step HasseWeil.exists_hasAnalyticContinuation.R1.H2
-- Credit: @JuanARoig

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2

open Metric Filter Topology

-- Absolute convergence at a single point controls the closed right half-plane.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) 2

-- Cancellation estimate for finite Gaussian-weighted Dirichlet polynomials.
-- The bound may depend on the curve and disk but must be independent of N.
-- Neither convergence nor a candidate continuation on the left is assumed.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    ∀ z : ℂ, ∃ C : ℝ, ∀ (N : ℕ) (s : ℂ), dist s z < 1 → s.re < 2 →
      ‖∑ n ∈ Finset.range N, (Real.exp (-((n : ℝ)^2) / N) : ℂ) *
        LSeries.term (fun m : ℕ => (E.LFunction m : ℂ)) s n‖ ≤ C

-- A single ultrafilter selects compatible pointwise limits. Schwarz estimates
-- upgrade this to local uniform convergence and hence holomorphy.
theorem entire_of_bounded_approx (f : ℂ → ℂ) (F : ℕ → ℂ → ℂ)
    (hd : ∀ n, Differentiable ℂ (F n))
    (hb : ∀ z : ℂ, ∃ C : ℝ, ∀ n w, dist w z < 1 → ‖F n w‖ ≤ C)
    (hr : ∀ z : ℂ, 2 < z.re → Tendsto (fun n => F n z) atTop (𝓝 (f z))) :
    ∃ L : ℂ → ℂ, (∀ z, AnalyticAt ℂ L z) ∧ ∀ z : ℂ, 2 < z.re → L z = f z := by
  obtain ⟨u,hu⟩ := exists_ultrafilter_le (atTop : Filter ℕ)
  have pt (z : ℂ) : ∃ l, Tendsto (fun n => F n z) (u : Filter ℕ) (𝓝 l) := by
    obtain ⟨C,hC⟩ := hb z
    have hm : closedBall (0 : ℂ) C ∈ u.map (fun n => F n z) := by
      apply Ultrafilter.mem_map.mpr
      apply Filter.Eventually.of_forall
      intro n
      change F n z ∈ closedBall (0 : ℂ) C
      simpa using hC n z (by simp)
    obtain ⟨l,_,hl⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds' _ hm
    exact ⟨l,hl⟩
  choose L hL using pt
  have loc : TendstoLocallyUniformly F L (u : Filter ℕ) := by
    refine Metric.tendstoLocallyUniformly_iff.mpr ?_
    intro ε hε z
    obtain ⟨C,hC⟩ := hb z
    have lip (n : ℕ) (w : ℂ) (hw : w ∈ ball z 1) :
        dist (F n w) (F n z) ≤ (C+C) * dist w z := by
      have maps : Set.MapsTo (F n) (ball z 1) (closedBall (F n z) (C+C)) := by
        intro y hy
        exact mem_closedBall.mpr ((dist_le_norm_add_norm _ _).trans
          (add_le_add (hC n y hy) (hC n z (by simp))))
      simpa using Complex.dist_le_div_mul_dist_of_mapsTo_ball (hd n).differentiableOn maps hw
    have small : ∀ᶠ w in 𝓝 z, (C+C) * dist w z < ε/3 := by
      have hcont : Continuous (fun w => (C+C) * dist w z) := by fun_prop
      exact hcont.continuousAt.eventually (gt_mem_nhds (by simp; positivity))
    refine ⟨_, inter_mem (ball_mem_nhds z (show (0:ℝ) < 1 by norm_num)) small, ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (hL z) (ε/3) (by positivity)] with n hn
    rintro w ⟨hw,hs⟩
    have lim : dist (L w) (L z) ≤ (C+C)*dist w z :=
      le_of_tendsto ((hL w).dist (hL z)) (Eventually.of_forall (fun i => lip i w hw))
    change (C+C) * dist w z < ε/3 at hs
    have h1 := dist_triangle (L w) (L z) (F n w)
    have h2 := dist_triangle (L z) (F n z) (F n w)
    rw [dist_comm (L z) (F n z), dist_comm (F n z) (F n w)] at h2
    linarith [lip n w hw]
  have d := (tendstoLocallyUniformlyOn_univ.mpr loc).differentiableOn
    (Eventually.of_forall (fun n => (hd n).differentiableOn)) isOpen_univ
  exact ⟨L, fun z => d.analyticAt (by simp), fun z hz =>
    tendsto_nhds_unique (hL z) ((hr z hz).mono_left hu)⟩

theorem gauss_limit (a : ℕ → ℂ) (ha : LSeriesSummable a 2)
    (s : ℂ) (hs : 2 ≤ s.re) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N,
      (Real.exp (-((n : ℝ)^2) / N) : ℂ) * LSeries.term a s n) atTop (𝓝 (LSeries a s)) := by
  let u (N n : ℕ) : ℂ := if n < N then
    (Real.exp (-((n : ℝ)^2) / N) : ℂ) * LSeries.term a s n else 0
  have eq (N : ℕ) : (∑' n, u N n) = ∑ n ∈ Finset.range N,
      (Real.exp (-((n : ℝ)^2) / N) : ℂ) * LSeries.term a s n := by
    rw [tsum_eq_sum (s := Finset.range N) (fun n hn => by simp [u, show ¬ n < N by simpa using hn])]
    exact Finset.sum_congr rfl (fun n hn => if_pos (Finset.mem_range.mp hn))
  simp_rw [← eq]
  unfold LSeriesSummable at ha
  refine tendsto_tsum_of_dominated_convergence (f := u) (g := LSeries.term a s) ha.norm ?_ ?_
  · intro n
    have ht : Tendsto (fun N : ℕ => Real.exp (-((n : ℝ)^2) / N)) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat (-((n : ℝ)^2))).rexp
    have ht' := (Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul
      (tendsto_const_nhds (x := LSeries.term a s n))
    simp only [Complex.ofReal_one, one_mul] at ht'
    exact ht'.congr' (by filter_upwards [eventually_gt_atTop n] with N hN; simp [u,hN])
  · refine Eventually.of_forall fun N n => ?_
    unfold u
    split
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)))).trans
        (LSeries.norm_term_le_of_re_le_re a (by simpa using hs) n)
    · simp



theorem gauss_bound (a : ℕ → ℂ) (ha : LSeriesSummable a 2)
    (s : ℂ) (hs : 2 ≤ s.re) (N : ℕ) :
    ‖∑ n ∈ Finset.range N, (Real.exp (-((n : ℝ)^2) / N) : ℂ) * LSeries.term a s n‖ ≤
      ∑' n, ‖LSeries.term a 2 n‖ := by
  unfold LSeriesSummable at ha
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
    (ha.norm.sum_le_tsum (Finset.range N) (fun n _ => norm_nonneg _)))
  intro n _
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)))).trans
    (LSeries.norm_term_le_of_re_le_re a (by simpa using hs) n)

theorem gauss_diff (a : ℕ → ℂ) (N : ℕ) :
    Differentiable ℂ (fun s => ∑ n ∈ Finset.range N,
      (Real.exp (-((n : ℝ)^2) / N) : ℂ) * LSeries.term a s n) := by
  apply Differentiable.fun_sum
  intro n _ s
  exact (LSeries.hasDerivAt_term a n s).differentiableAt.const_mul _


theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1.H2 := by
  intro h1 h2 K _ _ E _
  let a : ℕ → ℂ := fun n => E.LFunction n
  let F (N : ℕ) (s : ℂ) := ∑ n ∈ Finset.range N,
    (Real.exp (-((n : ℝ)^2) / N) : ℂ) * LSeries.term a s n
  have ha : LSeriesSummable a 2 := h1 K E
  refine entire_of_bounded_approx E.LSeries F (gauss_diff a) ?_ ?_
  · intro z
    obtain ⟨C,hC⟩ := h2 K E z
    refine ⟨max C (∑' n, ‖LSeries.term a 2 n‖), ?_⟩
    intro N s hs
    rcases lt_or_ge s.re 2 with h | h
    · exact le_max_of_le_left (hC N s hs h)
    · exact le_max_of_le_right (gauss_bound a ha s h N)
  · intro s hs
    exact gauss_limit a ha s hs.le

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R2

