import OMAStatements.S_mo_377535
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition

namespace MO377535

open OMA.S_mo_377535 Set Filter Metric Complex MeasureTheory
open scoped Topology Real

/-! ### Section 1: One- and two-variable complex analysis toolkit -/

lemma isOpen_punctC2 : IsOpen {z : ℂ × ℂ | z ≠ 0} :=
  isOpen_ne

lemma isConnected_punctC2 : IsConnected {z : ℂ × ℂ | z ≠ 0} := by
  refine IsPathConnected.isConnected ⟨(1, 0), by simp, fun w hw => ?_⟩
  let z : ℂ × ℂ := (1, 0)
  have hz : z ≠ 0 := by simp [z]
  have indep : ∀ a b : ℂ × ℂ, a.1 * b.2 - a.2 * b.1 ≠ 0 →
      JoinedIn {p : ℂ × ℂ | p ≠ 0} a b := fun a b hdet => by
    refine ⟨{ toFun := fun t : Icc (0 : ℝ) 1 => (1 - ((t : ℝ) : ℂ)) • a + ((t : ℝ) : ℂ) • b
              continuous_toFun := by fun_prop
              source' := by simp
              target' := by simp }, fun t h0 => hdet ?_⟩
    have h1 : (1 - ((t : ℝ) : ℂ)) * a.1 + ((t : ℝ) : ℂ) * b.1 = 0 := by
      simpa using congrArg Prod.fst h0
    have h2 : (1 - ((t : ℝ) : ℂ)) * a.2 + ((t : ℝ) : ℂ) * b.2 = 0 := by
      simpa using congrArg Prod.snd h0
    by_cases ht0 : ((t : ℝ) : ℂ) = 0
    · simp only [ht0, sub_zero, one_mul, zero_mul, add_zero] at h1 h2
      simp [h1, h2]
    · have hm : ((t : ℝ) : ℂ) * (a.1 * b.2 - a.2 * b.1) = 0 := by
        linear_combination a.1 * h2 - a.2 * h1
      exact (mul_eq_zero.mp hm).resolve_left ht0
  by_cases hzw : z.1 * w.2 - z.2 * w.1 ≠ 0
  · exact indep z w hzw
  · push Not at hzw
    by_cases hz1 : z.1 ≠ 0
    · by_cases hw1 : w.1 ≠ 0
      · exact (indep z (0, 1) (by simpa using hz1)).trans (indep (0, 1) w (by simp [hw1]))
      · push Not at hw1
        have hw2 : w.2 ≠ 0 := fun h2 => hw (Prod.ext hw1 h2)
        have : z.1 * w.2 = 0 := by linear_combination hzw + z.2 * hw1
        exact False.elim (hw2 ((mul_eq_zero.mp this).resolve_left hz1))
    · push Not at hz1
      have hz2 : z.2 ≠ 0 := fun h2 => hz (Prod.ext hz1 h2)
      have hw1 : w.1 = 0 :=
        (mul_eq_zero.mp (show z.2 * w.1 = 0 by linear_combination -hzw + hz1 * w.2)).resolve_left
          hz2
      have hw2 : w.2 ≠ 0 := fun h2 => hw (Prod.ext hw1 h2)
      exact (indep z (1, 0) (by simp [hz2])).trans (indep (1, 0) w (by simpa using hw2))

lemma isConnected_punctC : IsConnected {z : ℂ | z ≠ 0} := by
  refine IsPathConnected.isConnected ⟨1, one_ne_zero, fun w hw => ?_⟩
  let z : ℂ := 1
  have hz : z ≠ 0 := one_ne_zero
  have h1 : ∀ a : ℂ, a ≠ 0 → JoinedIn {u : ℂ | u ≠ 0} 1 a := fun a ha =>
    ⟨{ toFun := fun t : Icc (0 : ℝ) 1 => exp (((t : ℝ) : ℂ) * log a)
       continuous_toFun := by fun_prop
       source' := by simp
       target' := by simp [exp_log ha] }, fun _ => exp_ne_zero _⟩
  exact (h1 z hz).symm.trans (h1 w hw)

/-- Identity theorem in one complex variable on connected open sets. -/
lemma holomorphic_c1_eq_zero_of_eventuallyEq {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hzero : f =ᶠ[nhds z₀] 0) :
    ∀ z ∈ U, f z = 0 := by
  have han : AnalyticOnNhd ℂ f U := fun z hz => hf.analyticAt (hU.mem_nhds hz)
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hz₀ hzero

/-- Identity theorem on a ball in `C^2` via complex line slices. -/
lemma holomorphic_ball_c2_eq_zero {c : ℂ × ℂ} {r : ℝ} {f : ℂ × ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball c r)) {w : ℂ × ℂ} (hw : w ∈ ball c r)
    (hfw : f =ᶠ[nhds w] 0) :
    ∀ z ∈ ball c r, f z = 0 := by
  intro z hz
  let U : Set ℂ := (fun t : ℂ => w + t • (z - w)) ⁻¹' ball c r
  have hcont : Continuous (fun t : ℂ => w + t • (z - w)) := by fun_prop
  have hU_open : IsOpen U := isOpen_ball.preimage hcont
  have hU_conv : Convex ℝ U :=
    (convex_ball c r).affine_preimage
      { toFun := fun t : ℂ => w + t • (z - w)
        linear :=
          { toFun := fun t : ℂ => t • (z - w)
            map_add' := fun a b => add_smul a b (z - w)
            map_smul' := fun s a => by simp [mul_smul] }
        map_vadd' := fun p v => by simp [vadd_eq_add, add_smul]; abel }
  have h0U : (0 : ℂ) ∈ U := by simpa [U] using hw
  have h1U : (1 : ℂ) ∈ U := by simpa [U] using hz
  have hg : DifferentiableOn ℂ (fun t : ℂ => f (w + t • (z - w))) U := fun t ht =>
    ((hf _ ht).differentiableAt (isOpen_ball.mem_nhds ht)).comp t
      ((differentiableAt_id.smul_const (z - w)).const_add w) |>.differentiableWithinAt
  have hg0 : (fun t : ℂ => f (w + t • (z - w))) =ᶠ[nhds (0 : ℂ)] 0 := by
    have ht0 : Tendsto (fun t : ℂ => w + t • (z - w)) (nhds 0) (nhds w) := by
      simpa using hcont.tendsto 0
    exact ht0.eventually hfw
  simpa using holomorphic_c1_eq_zero_of_eventuallyEq hU_open hU_conv.isPreconnected hg h0U hg0 1 h1U

/-- Identity theorem on any connected open subset of `C^2`. -/
lemma holomorphic_c2_eq_zero_of_eventuallyEq {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hconn : IsPreconnected U) {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {z₀ : ℂ × ℂ} (hz₀ : z₀ ∈ U) (hzero : f =ᶠ[nhds z₀] 0) :
    ∀ z ∈ U, f z = 0 := by
  let S : Set (ℂ × ℂ) := {z ∈ U | f =ᶠ[nhds z] 0}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hfz⟩
    filter_upwards [hU.mem_nhds hzU, hfz.eventually_nhds] with w hwU hfw
    exact ⟨hwU, hfw⟩
  have hSC_open : IsOpen (U \ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzU, hzS⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z hzU
    filter_upwards [ball_mem_nhds z hr] with w hw
    refine ⟨hball hw, fun ⟨_, hfw⟩ => hzS ⟨hzU, ?_⟩⟩
    have hall := holomorphic_ball_c2_eq_zero (hf.mono hball) hw hfw
    filter_upwards [ball_mem_nhds z hr] with u hu using hall u hu
  have hsub : U ⊆ S := by
    intro w hwU
    by_contra hwS
    obtain ⟨x, _, hxS, hxC⟩ := hconn S (U \ S) hS_open hSC_open
      (fun y hy => by by_cases h : y ∈ S; exact Or.inl h; exact Or.inr ⟨hy, h⟩)
      ⟨z₀, hz₀, ⟨hz₀, hzero⟩⟩ ⟨w, hwU, ⟨hwU, hwS⟩⟩
    exact hxC.2 hxS
  exact fun z hz => (hsub hz).2.self_of_nhds

/-- Two-variable holomorphic functions are `C^infty` over `C` (componentwise Cauchy smoothness). -/
lemma holomorphic_c2_partial2_continuous {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {f : ℂ × ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContinuousOn (fun z : ℂ × ℂ => deriv (fun w : ℂ => f (z.1, w)) z.2) U := by
  intro z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let ρ := r / 2
  have hρ_def : ρ = r / 2 := rfl
  have hρ : 0 < ρ := half_pos hr
  have hsub : ∀ z ∈ ball z₀ (r / 4), ∀ w ∈ closedBall z₀.2 ρ, (z.1, w) ∈ U := by
    intro z hz w hw
    refine hball ?_
    rw [mem_ball, Prod.dist_eq] at hz ⊢
    rw [mem_closedBall] at hw
    exact max_lt (lt_trans (lt_of_le_of_lt (le_max_left _ _) hz) (by linarith))
      (lt_of_le_of_lt hw (by linarith))
  -- Cauchy derivative formula on circle `C(z₀.2, ρ)` for `z ∈ ball z₀ (r / 4)`
  have hcauchy : ∀ z ∈ ball z₀ (r / 4),
      deriv (fun w : ℂ => f (z.1, w)) z.2 =
        (2 * ↑Real.pi * I)⁻¹ •
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap z₀.2 ρ) θ •
              ((circleMap z₀.2 ρ θ - z.2) ^ 2)⁻¹ * f (z.1, circleMap z₀.2 ρ θ) := by
    intro z hz
    have hz2 : z.2 ∈ ball z₀.2 ρ := by
      rw [mem_ball]
      rw [mem_ball, Prod.dist_eq] at hz
      exact lt_trans (lt_of_le_of_lt (le_max_right _ _) hz) (by linarith)
    have hdiff_w : DifferentiableOn ℂ (fun w : ℂ => f (z.1, w)) (closedBall z₀.2 ρ) := by
      intro w hw
      exact ((hf _ (hsub z hz w hw)).differentiableAt
        (hU.mem_nhds (hsub z hz w hw))).comp w
          (differentiableAt_const z.1 |>.prodMk differentiableAt_id) |>.differentiableWithinAt
    have hci : deriv (fun w : ℂ => f (z.1, w)) z.2 =
        (2 * ↑Real.pi * I)⁻¹ •
          ∮ ζ in C(z₀.2, ρ), ((ζ - z.2) ^ 2)⁻¹ • f (z.1, ζ) := by
      have h1 := two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
        isOpen_ball (closedBall_subset_ball (show ρ < 3 * r / 4 by linarith))
        (fun w (hw : w ∈ ball z₀.2 (3 * r / 4)) => by
          have hwU : (z.1, w) ∈ U := hball <| by
            rw [mem_ball, Prod.dist_eq] at hz ⊢
            rw [mem_ball] at hw
            exact max_lt (lt_trans (lt_of_le_of_lt (le_max_left _ _) hz) (by linarith))
              (lt_trans hw (by linarith))
          exact ((hf _ hwU).differentiableAt (hU.mem_nhds hwU)).comp w
            (differentiableAt_const z.1 |>.prodMk differentiableAt_id) |>.differentiableWithinAt)
        hz2
      exact h1.symm
    rw [hci, circleIntegral]
    simp only [smul_eq_mul, mul_assoc]
  have hcont_ball : ContinuousAt
      (fun z : ℂ × ℂ => (2 * ↑Real.pi * I)⁻¹ •
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap z₀.2 ρ) θ •
            ((circleMap z₀.2 ρ θ - z.2) ^ 2)⁻¹ * f (z.1, circleMap z₀.2 ρ θ)) z₀ := by
    simp only [smul_eq_mul]
    refine continuousAt_const.mul ?_
    let F : (ℂ × ℂ) → ℝ → ℂ := fun z θ =>
      deriv (circleMap z₀.2 ρ) θ •
        ((circleMap z₀.2 ρ θ - z.2) ^ 2)⁻¹ * f (z.1, circleMap z₀.2 ρ θ)
    have hK : IsCompact (closedBall z₀ (r / 8) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      (isCompact_closedBall z₀ (r / 8)).prod isCompact_Icc
    have hF_cont : ContinuousOn (Function.uncurry F)
        (closedBall z₀ (r / 8) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      rintro ⟨z, θ⟩ ⟨hz, _⟩
      have hzb : z ∈ ball z₀ (r / 4) := closedBall_subset_ball (by linarith) hz
      have hcm_mem : circleMap z₀.2 ρ θ ∈ closedBall z₀.2 ρ :=
        sphere_subset_closedBall (circleMap_mem_sphere z₀.2 hρ.le θ)
      have hne : (circleMap z₀.2 ρ θ - z.2) ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 (sub_ne_zero.mpr fun heq => ?_)
        have h1 : dist (circleMap z₀.2 ρ θ) z₀.2 = ρ :=
          mem_sphere.mp (circleMap_mem_sphere z₀.2 hρ.le θ)
        rw [heq] at h1
        rw [mem_ball, Prod.dist_eq] at hzb
        linarith [lt_of_le_of_lt (le_max_right _ _) hzb]
      have hfc : ContinuousAt (fun p : (ℂ × ℂ) × ℝ => f (p.1.1, circleMap z₀.2 ρ p.2)) (z, θ) :=
        ((hf.continuousOn _ (hsub z hzb _ hcm_mem)).continuousAt
          (hU.mem_nhds (hsub z hzb _ hcm_mem))).comp
          (x := (z, θ)) (by fun_prop)
      have hdc : Continuous (fun p : (ℂ × ℂ) × ℝ => deriv (circleMap z₀.2 ρ) p.2) := by
        simp only [deriv_circleMap]; fun_prop
      have hic : ContinuousAt
          (fun p : (ℂ × ℂ) × ℝ => ((circleMap z₀.2 ρ p.2 - p.1.2) ^ 2)⁻¹) (z, θ) :=
        ContinuousAt.inv₀ (by fun_prop) hne
      simp only [F, smul_eq_mul]
      exact ((hdc.continuousAt.mul hic).mul hfc).continuousWithinAt
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF_cont
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ => B)
      (eventually_of_mem (ball_mem_nhds z₀ (by linarith : 0 < r / 8)) fun z hz =>
        (hF_cont.comp (Continuous.prodMk_right z).continuousOn
          (fun θ hθ => ⟨ball_subset_closedBall hz, by rwa [uIoc_of_le Real.two_pi_pos.le] at hθ |>
            Ioc_subset_Icc_self⟩)).aestronglyMeasurable measurableSet_uIoc)
      (eventually_of_mem (ball_mem_nhds z₀ (by linarith : 0 < r / 8)) fun z hz =>
        ae_of_all _ fun θ hθ => hB (z, θ) ⟨ball_subset_closedBall hz,
          Ioc_subset_Icc_self (by rwa [uIoc_of_le Real.two_pi_pos.le] at hθ)⟩)
      intervalIntegrable_const
      (ae_of_all _ fun θ hθ => by
        have hθ' : θ ∈ Icc (0 : ℝ) (2 * Real.pi) :=
          Ioc_subset_Icc_self (by rwa [uIoc_of_le Real.two_pi_pos.le] at hθ)
        exact (hF_cont.comp (Continuous.prodMk_left θ).continuousOn
          (fun z hz => ⟨hz, hθ'⟩)).continuousAt
            (closedBall_mem_nhds z₀ (by linarith : 0 < r / 8)))
  exact (hcont_ball.congr (eventually_of_mem (ball_mem_nhds z₀ (by linarith))
    fun z hz => (hcauchy z hz).symm)).continuousWithinAt

/-- Finite zero set and 1-variable argument principle on a disc. -/
lemma finite_zeros_in_ball {w₀ : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball w₀ R))
    (hsph : ∀ z ∈ sphere w₀ ρ, f z ≠ 0) :
    {z ∈ ball w₀ ρ | f z = 0}.Finite := by
  have hsub : closedBall w₀ ρ ⊆ ball w₀ R := closedBall_subset_ball hρR
  have heq : {z ∈ ball w₀ ρ | f z = 0} = {z ∈ closedBall w₀ ρ | f z = 0} := by
    ext z; simp only [mem_ball, mem_closedBall]
    refine ⟨fun ⟨h1, h2⟩ => ⟨le_of_lt h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h1 fun he => (hsph z (mem_sphere.mpr he) h2).elim,
        h2⟩⟩
  rw [heq]
  have hK : IsCompact {z ∈ closedBall w₀ ρ | f z = 0} := by
    refine isCompact_of_isClosed_isBounded ?_ (isBounded_closedBall.subset (sep_subset _ _))
    rw [← isSeqClosed_iff_isClosed]
    intro seq x hmem hlim
    have hx : x ∈ closedBall w₀ ρ := isClosed_closedBall.isSeqClosed (fun n => (hmem n).1) hlim
    refine ⟨hx, ?_⟩
    have hfx : Tendsto (f ∘ seq) atTop (nhds (f x)) :=
      ((hf.continuousOn x (hsub hx)).tendsto.mono_left
        (nhdsWithin_mono x hsub)).comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hlim (Eventually.of_forall fun n => (hmem n).1))
    have hf0 : f ∘ seq = fun _ => 0 := funext fun n => (hmem n).2
    rw [hf0] at hfx
    exact tendsto_nhds_unique hfx tendsto_const_nhds
  refine hK.finite ?_
  refine ⟨discreteTopology_iff_isOpen_singleton.mpr ?_⟩
  rintro ⟨a, ha, hfa⟩
  have han : AnalyticAt ℂ f a := hf.analyticAt (isOpen_ball.mem_nhds (hsub ha))
  rcases han.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exfalso
    have hpt : w₀ + (ρ : ℂ) ∈ sphere w₀ ρ := by simp [abs_of_pos hρ]
    exact hsph _ hpt (holomorphic_c1_eq_zero_of_eventuallyEq isOpen_ball
      (convex_ball w₀ R).isPreconnected hf (hsub ha) hzero _ (hsub (sphere_subset_closedBall hpt)))
  · rw [eventually_nhdsWithin_iff] at hne
    obtain ⟨ε, hε, hεne⟩ := Metric.eventually_nhds_iff.mp hne
    refine isOpen_induced_iff.mpr ⟨ball a ε, isOpen_ball, ?_⟩
    ext ⟨b, hb, hfb⟩
    simp only [mem_preimage, mem_ball, mem_singleton_iff, Subtype.mk.injEq]
    refine ⟨fun hba => by by_contra hne'; exact hεne hba hne' hfb,
      fun he => by subst he; simpa using hε⟩

/-- Natural-number vanishing order of `f` at `a`. -/
noncomputable def ordNat (f : ℂ → ℂ) (a : ℂ) : ℕ :=
  (analyticOrderAt f a).toNat

lemma ordNat_pos_and_factor {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {a : ℂ} (ha : a ∈ U) (hfa : f a = 0)
    (hne : ¬ f =ᶠ[nhds a] 0) :
    1 ≤ ordNat f a ∧ ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ g a ≠ 0 ∧
      ∀ᶠ z in nhds a, f z = (z - a) ^ ordNat f a * g z := by
  have han : AnalyticAt ℂ f a := hf.analyticAt (hU.mem_nhds ha)
  have hnt : analyticOrderAt f a ≠ ⊤ := by
    rwa [ne_eq, analyticOrderAt_eq_top]
  set m : ℕ := ordNat f a
  have hmeq : analyticOrderAt f a = (m : ℕ∞) := by
    dsimp [m, ordNat]
    cases h : analyticOrderAt f a with
    | top => exact False.elim (hnt h)
    | coe k => rfl
  obtain ⟨g, hga, hgnz, hfg⟩ := han.analyticOrderAt_eq_natCast.mp hmeq
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    have h0 := hfg.self_of_nhds
    simp only [this, pow_zero, one_smul] at h0
    exact hgnz (h0 ▸ hfa)
  exact ⟨hm1, g, hga, hgnz, hfg.mono fun z hz => by simpa [smul_eq_mul] using hz⟩

/-- Argument principle for holomorphic functions on a disc. -/
lemma argument_principle_ball {w₀ : ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball w₀ R))
    (hsph : ∀ z ∈ sphere w₀ ρ, f z ≠ 0)
    (hfin : {z ∈ ball w₀ ρ | f z = 0}.Finite) :
    (2 * ↑Real.pi * I)⁻¹ * (∮ z in C(w₀, ρ), deriv f z / f z) =
      ((∑ a ∈ hfin.toFinset, ordNat f a : ℕ) : ℂ) := by
  set Z := hfin.toFinset
  have hsub : closedBall w₀ ρ ⊆ ball w₀ R := closedBall_subset_ball hρR
  have hnotzero : ∀ a ∈ ball w₀ R, ¬ f =ᶠ[nhds a] 0 := fun a ha h0 => by
    have hpt : w₀ + (ρ : ℂ) ∈ sphere w₀ ρ := by simp [abs_of_pos hρ]
    exact hsph _ hpt (holomorphic_c1_eq_zero_of_eventuallyEq isOpen_ball
      (convex_ball w₀ R).isPreconnected hf ha h0 _ (hsub (sphere_subset_closedBall hpt)))
  let P : ℂ → ℂ := fun z => ∏ a ∈ Z, (z - a) ^ ordNat f a
  have hP_ne : ∀ z, z ∉ (Z : Set ℂ) → P z ≠ 0 := fun z hz =>
    Finset.prod_ne_zero_iff.mpr fun a ha =>
      pow_ne_zero _ (sub_ne_zero.mpr fun he => hz (he ▸ ha))
  -- Factor `f = P * g` with `g` holomorphic on `ball w₀ R` and nonvanishing on `closedBall w₀ ρ`
  have hloc : ∀ a ∈ Z, ∃ ga : ℂ → ℂ, AnalyticAt ℂ ga a ∧ ga a ≠ 0 ∧
      ∀ᶠ z in nhds a, f z = (z - a) ^ ordNat f a * ga z := fun a ha => by
    have ha' : a ∈ ball w₀ ρ ∧ f a = 0 := hfin.mem_toFinset.mp ha
    exact (ordNat_pos_and_factor isOpen_ball hf (ball_subset_ball hρR.le ha'.1)
      ha'.2 (hnotzero a (ball_subset_ball hρR.le ha'.1))).2
  -- Actually define `g` pointwise by `if ha : z ∈ Z then ... else f z / P z`
  let G : ℂ → ℂ := fun z =>
    if ha : z ∈ Z then
      (Classical.choose (hloc z ha)) z / ∏ b ∈ Z.erase z, (z - b) ^ ordNat f b
    else f z / P z
  have hG_eq : ∀ z ∈ ball w₀ R, z ∉ (Z : Set ℂ) → G z = f z / P z := fun z _ hz =>
    dif_neg hz
  have hG_near : ∀ (a : ℂ) (ha : a ∈ Z), ∀ᶠ z in nhds a,
      G z = Classical.choose (hloc a ha) z / ∏ b ∈ Z.erase a, (z - b) ^ ordNat f b := by
    intro a ha
    have hspec := Classical.choose_spec (hloc a ha)
    have hZ_avoid : ∀ᶠ z in nhdsWithin a {a}ᶜ, z ∉ (Z : Set ℂ) := by
      have hcl : IsClosed ((Z.erase a : Finset ℂ) : Set ℂ) := (Z.erase a).finite_toSet.isClosed
      have hna : a ∉ ((Z.erase a : Finset ℂ) : Set ℂ) := by simp
      rw [eventually_nhdsWithin_iff]
      filter_upwards [hcl.isOpen_compl.mem_nhds hna] with z hz hza hzZ
      exact hz (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hza, hzZ⟩))
    rw [eventually_nhdsWithin_iff] at hZ_avoid
    filter_upwards [hspec.2.2, hZ_avoid] with z hfz hza
    by_cases he : z = a
    · subst he; simp [G, ha]
    · have hzZ : z ∉ (Z : Set ℂ) := hza he
      simp only [G, show z ∉ Z from hzZ, ↓reduceDIte, hfz, P, ← Finset.mul_prod_erase Z _ ha]
      have hne1 : (z - a) ^ ordNat f a ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr he)
      rw [mul_div_mul_left _ _ hne1]
  have hG_diff : DifferentiableOn ℂ G (ball w₀ R) := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · have hspec := Classical.choose_spec (hloc z hzZ)
      have hden_diff : DifferentiableAt ℂ
          (fun u : ℂ => ∏ b ∈ Z.erase z, (u - b) ^ ordNat f b) z := by
        have : ∀ b ∈ Z.erase z, DifferentiableAt ℂ (fun u : ℂ => (u - b) ^ ordNat f b) z :=
          fun b _ => (differentiableAt_id.sub_const b).pow _
        exact DifferentiableAt.fun_finsetProd this
      have hden_ne : (∏ b ∈ Z.erase z, (z - b) ^ ordNat f b) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun b hb =>
          pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm)
      exact ((hspec.1.differentiableAt.div hden_diff hden_ne).congr_of_eventuallyEq
        (hG_near z hzZ)).differentiableWithinAt
    · have hZ_open : IsOpen ((Z : Set ℂ)ᶜ) := Z.finite_toSet.isClosed.isOpen_compl
      have hP_diff : DifferentiableAt ℂ P z :=
        DifferentiableAt.fun_finsetProd fun b _ => (differentiableAt_id.sub_const b).pow _
      have hfd : DifferentiableAt ℂ f z := (hf z hz).differentiableAt (isOpen_ball.mem_nhds hz)
      exact ((hfd.div hP_diff (hP_ne z hzZ)).congr_of_eventuallyEq
        (eventually_of_mem (Filter.inter_mem (isOpen_ball.mem_nhds hz) (hZ_open.mem_nhds hzZ))
          fun u ⟨hu1, hu2⟩ => hG_eq u hu1 hu2)).differentiableWithinAt
  have hG_ne : ∀ z ∈ closedBall w₀ ρ, G z ≠ 0 := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · simp only [G, hzZ, ↓reduceDIte]
      have hspec := Classical.choose_spec (hloc z hzZ)
      refine div_ne_zero hspec.2.1 (Finset.prod_ne_zero_iff.mpr fun b hb =>
        pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm))
    · rw [hG_eq z (hsub hz) hzZ]
      refine div_ne_zero (fun hfz => ?_) (hP_ne z hzZ)
      rcases lt_or_eq_of_le (mem_closedBall.mp hz) with hlt | heq
      · exact hzZ (hfin.mem_toFinset.mpr ⟨hlt, hfz⟩)
      · exact hsph z heq hfz
  -- Expand around `closedBall w₀ ρ` so `deriv G / G` is holomorphic on an open nbhd of `closedBall`
  have hopen_Gne : IsOpen {z ∈ ball w₀ R | G z ≠ 0} := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hz, hGz⟩
    have hc : ContinuousAt G z := (hG_diff z hz).differentiableAt (isOpen_ball.mem_nhds hz)
      |>.continuousAt
    filter_upwards [isOpen_ball.mem_nhds hz, hc.eventually_ne hGz] with u hu1 hu2 using ⟨hu1, hu2⟩
  have hlogG_diff : DifferentiableOn ℂ (fun z => deriv G z / G z) (closedBall w₀ ρ) := by
    intro z hz
    have hmem : z ∈ {u ∈ ball w₀ R | G u ≠ 0} := ⟨hsub hz, hG_ne z hz⟩
    have hdG : DifferentiableAt ℂ (deriv G) z :=
      (hG_diff.analyticAt (isOpen_ball.mem_nhds (hsub hz))).deriv.differentiableAt
    have hGd : DifferentiableAt ℂ G z :=
      (hG_diff z (hsub hz)).differentiableAt (isOpen_ball.mem_nhds (hsub hz))
    exact (hdG.div hGd (hG_ne z hz)).differentiableWithinAt
  have hint_G : (∮ z in C(w₀, ρ), deriv G z / G z) = 0 := by
    -- Differentiable at every point of `closedBall w₀ ρ`
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hρ.le
      Set.countable_empty hlogG_diff.continuousOn fun z hz => ?_
    have hz' : z ∈ closedBall w₀ ρ := ball_subset_closedBall hz.1
    have hdG : DifferentiableAt ℂ (deriv G) z :=
      (hG_diff.analyticAt (isOpen_ball.mem_nhds (hsub hz'))).deriv.differentiableAt
    have hGd : DifferentiableAt ℂ G z :=
      (hG_diff z (hsub hz')).differentiableAt (isOpen_ball.mem_nhds (hsub hz'))
    exact hdG.div hGd (hG_ne z hz')
  -- On `sphere w₀ ρ`, `deriv f z / f z = deriv G z / G z + ∑ a ∈ Z, ordNat f a * (z - a)⁻¹`
  have hlog_eq : ∀ z ∈ sphere w₀ ρ,
      deriv f z / f z = deriv G z / G z + ∑ a ∈ Z, (ordNat f a : ℂ) * (z - a)⁻¹ := by
    intro z hz
    have hz_ball : z ∈ ball w₀ R := hsub (sphere_subset_closedBall hz)
    have hzZ : z ∉ (Z : Set ℂ) := fun h => hsph z hz (hfin.mem_toFinset.mp h).2
    have hZ_open : IsOpen ((Z : Set ℂ)ᶜ) := Z.finite_toSet.isClosed.isOpen_compl
    have hf_ev : f =ᶠ[nhds z] fun u => G u * P u := by
      filter_upwards [isOpen_ball.mem_nhds hz_ball, hZ_open.mem_nhds hzZ] with u hu1 hu2
      rw [hG_eq u hu1 hu2, div_mul_cancel₀ _ (hP_ne u hu2)]
    have hGd : DifferentiableAt ℂ G z :=
      (hG_diff z hz_ball).differentiableAt (isOpen_ball.mem_nhds hz_ball)
    have hPd : DifferentiableAt ℂ P z :=
      DifferentiableAt.fun_finsetProd fun b _ => (differentiableAt_id.sub_const b).pow _
    have hdf : deriv f z = deriv G z * P z + G z * deriv P z := by
      rw [hf_ev.deriv_eq]
      exact (hGd.hasDerivAt.mul hPd.hasDerivAt).deriv
    have hfz_eq : f z = G z * P z := hf_ev.self_of_nhds
    have hGz : G z ≠ 0 := hG_ne z (sphere_subset_closedBall hz)
    have hPz : P z ≠ 0 := hP_ne z hzZ
    have hlogP : deriv P z / P z = ∑ a ∈ Z, (ordNat f a : ℂ) * (z - a)⁻¹ := by
      have h1 : deriv (fun u : ℂ => ∏ a ∈ Z, (u - a) ^ ordNat f a) z /
          (∏ a ∈ Z, (z - a) ^ ordNat f a) =
          ∑ a ∈ Z, deriv (fun u : ℂ => (u - a) ^ ordNat f a) z /
            ((z - a) ^ ordNat f a) := by
        have hd : HasDerivAt (fun u : ℂ => ∏ a ∈ Z, (u - a) ^ ordNat f a)
            (∑ a ∈ Z, (∏ b ∈ Z.erase a, (z - b) ^ ordNat f b) *
              deriv (fun u : ℂ => (u - a) ^ ordNat f a) z) z :=
          HasDerivAt.fun_finsetProd
            fun a _ => ((differentiableAt_id.sub_const a).pow _).hasDerivAt
        rw [hd.deriv, Finset.sum_div]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.mul_prod_erase Z _ ha, mul_comm ((z - a) ^ ordNat f a),
          mul_div_mul_left _ _ (Finset.prod_ne_zero_iff.mpr fun b hb =>
            pow_ne_zero _ (sub_ne_zero.mpr fun he =>
              hzZ (show z ∈ Z by rw [he]; exact Finset.mem_of_mem_erase hb)))]
      exact h1.trans (Finset.sum_congr rfl fun a ha => by
        have hne_a : z - a ≠ 0 := sub_ne_zero.mpr fun he => hzZ (he ▸ ha)
        have hda : HasDerivAt (fun u : ℂ => (u - a) ^ ordNat f a)
            ((ordNat f a : ℂ) * (z - a) ^ (ordNat f a - 1)) z := by
          have h0 : HasDerivAt (fun u : ℂ => (u - a) ^ ordNat f a)
              ((ordNat f a : ℂ) * (z - a) ^ (ordNat f a - 1) * 1) z :=
            HasDerivAt.pow (f := fun u : ℂ => u - a) ((hasDerivAt_id z).sub_const a) (ordNat f a)
          rwa [mul_one] at h0
        rw [hda.deriv]
        rcases Nat.eq_zero_or_pos (ordNat f a) with h0 | hpos
        · simp [h0]
        · have hpow : (z - a) ^ ordNat f a = (z - a) ^ (ordNat f a - 1) * (z - a) := by
            rw [← pow_succ, Nat.sub_add_cancel hpos]
          rw [hpow]; field_simp [hne_a])
    rw [hdf, hfz_eq, add_div, mul_div_mul_right _ _ hPz, mul_div_mul_left _ _ hGz, hlogP]
  have hci_congr : (∮ z in C(w₀, ρ), deriv f z / f z) =
      ∮ z in C(w₀, ρ), (deriv G z / G z + ∑ a ∈ Z, (ordNat f a : ℂ) * (z - a)⁻¹) :=
    circleIntegral.integral_congr hρ.le hlog_eq
  have hint1 : CircleIntegrable (fun z => deriv G z / G z) w₀ ρ :=
    (hlogG_diff.continuousOn.mono sphere_subset_closedBall).circleIntegrable hρ.le
  have hint_term : ∀ a ∈ Z, CircleIntegrable (fun z => (ordNat f a : ℂ) * (z - a)⁻¹) w₀ ρ := by
    intro a ha
    have hc : ContinuousOn (fun z : ℂ => (ordNat f a : ℂ) * (z - a)⁻¹) (sphere w₀ ρ) := by
      intro z hz
      have hne_a : z - a ≠ 0 := sub_ne_zero.mpr fun he =>
        hsph z hz (hfin.mem_toFinset.mp (he ▸ ha)).2
      exact (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
        hne_a)).continuousWithinAt
    exact hc.circleIntegrable hρ.le
  have hint2 : CircleIntegrable (fun z => ∑ a ∈ Z, (ordNat f a : ℂ) * (z - a)⁻¹) w₀ ρ := by
    have : (fun z => ∑ a ∈ Z, (ordNat f a : ℂ) * (z - a)⁻¹) =
        ∑ a ∈ Z, (fun z => (ordNat f a : ℂ) * (z - a)⁻¹) := by ext z; simp
    rw [this]
    exact CircleIntegrable.sum Z hint_term
  rw [hci_congr, circleIntegral.integral_add hint1 hint2, hint_G, zero_add]
  have hsum_int : (∮ z in C(w₀, ρ), ∑ a ∈ Z, (ordNat f a : ℂ) * (z - a)⁻¹) =
      ∑ a ∈ Z, (ordNat f a : ℂ) * (2 * ↑Real.pi * I) := by
    classical
    have : ∀ S : Finset ℂ, (∀ a ∈ S, a ∈ ball w₀ ρ) →
        (∮ z in C(w₀, ρ), ∑ a ∈ S, (ordNat f a : ℂ) * (z - a)⁻¹) =
          ∑ a ∈ S, (ordNat f a : ℂ) * (2 * ↑Real.pi * I) := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp [circleIntegral]
      | insert b S hb ih =>
        intro hS
        have hb_in : b ∈ ball w₀ ρ := hS b (Finset.mem_insert_self b S)
        have hS_in : ∀ a ∈ S, a ∈ ball w₀ ρ := fun a ha => hS a (Finset.mem_insert_of_mem ha)
        have hci_b : CircleIntegrable (fun z => (ordNat f b : ℂ) * (z - b)⁻¹) w₀ ρ := by
          refine ContinuousOn.circleIntegrable' fun z hz => ?_
          have hne : z - b ≠ 0 := sub_ne_zero.mpr fun he => by
            rw [he] at hz
            have hsp : dist b w₀ = ρ := by simpa [abs_of_pos hρ] using mem_sphere.mp hz
            linarith [mem_ball.mp hb_in]
          exact (continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀
            hne)).continuousWithinAt
        have hci_S : CircleIntegrable (fun z => ∑ a ∈ S, (ordNat f a : ℂ) * (z - a)⁻¹) w₀ ρ := by
          refine ContinuousOn.circleIntegrable' fun z hz => ?_
          refine ContinuousAt.continuousWithinAt ?_
          refine tendsto_finsetSum S fun a ha => ?_
          have hne : z - a ≠ 0 := sub_ne_zero.mpr fun he => by
            rw [he] at hz
            have hsp : dist a w₀ = ρ := by simpa [abs_of_pos hρ] using mem_sphere.mp hz
            linarith [mem_ball.mp (hS_in a ha)]
          exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hne)
        simp_rw [Finset.sum_insert hb]
        rw [circleIntegral.integral_add hci_b hci_S, ih hS_in,
          circleIntegral.integral_const_mul,
          circleIntegral.integral_sub_inv_of_mem_ball hb_in]
    exact this Z fun a ha => (hfin.mem_toFinset.mp ha).1
  rw [hsum_int, ← Finset.sum_mul, mul_comm, mul_assoc,
    mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
      I_ne_zero), mul_one]
  simp

/-- Parametric local constancy of the sum of zero orders on a disc. -/
lemma parametric_sum_orders_eq {u₀ w₀ : ℂ} {ε ρ R : ℝ}
    (hε : 0 < ε) (hρ : 0 < ρ) (hρR : ρ < R)
    {P : ℂ × ℂ → ℂ} (hP : DifferentiableOn ℂ P (ball u₀ ε ×ˢ ball w₀ R))
    (hsph : ∀ z ∈ sphere w₀ ρ, P (u₀, z) ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧
      (∀ u ∈ ball u₀ δ, ∀ z ∈ sphere w₀ ρ, P (u, z) ≠ 0) ∧
      ∀ (u : ℂ), u ∈ ball u₀ δ →
        ∀ (hfu : {z ∈ ball w₀ ρ | P (u, z) = 0}.Finite)
          (hf0 : {z ∈ ball w₀ ρ | P (u₀, z) = 0}.Finite),
        ∑ a ∈ hfu.toFinset, ordNat (fun z => P (u, z)) a =
          ∑ a ∈ hf0.toFinset, ordNat (fun z => P (u₀, z)) a := by
  have hU_open : IsOpen (ball u₀ ε ×ˢ ball w₀ R) := isOpen_ball.prod isOpen_ball
  -- Uniform sphere nonvanishing on `closedBall u₀ δ₁`
  have hsph_ne : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ < ε ∧
      ∀ u ∈ closedBall u₀ δ₁, ∀ z ∈ sphere w₀ ρ, P (u, z) ≠ 0 := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ u z, u ∈ closedBall u₀ (min (ε / 2) (1 / ((n : ℝ) + 1))) ∧
        z ∈ sphere w₀ ρ ∧ P (u, z) = 0 := fun n =>
      let ⟨u, hu, z, hz, hp⟩ := hno (min (ε / 2) (1 / ((n : ℝ) + 1))) (by positivity)
        (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
      ⟨u, z, hu, hz, hp⟩
    choose u z hu hz hP0 using hseq
    obtain ⟨z_lim, hz_lim, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_sphere w₀ ρ).isSeqCompact hz
    have hu_lim : Tendsto (u ∘ φ) atTop (nhds u₀) := by
      refine Metric.tendsto_atTop.mpr fun η hη => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun n hn => ?_⟩
      have h1 : dist (u (φ n)) u₀ ≤ min (ε / 2) (1 / ((φ n : ℝ) + 1)) := hu (φ n)
      have h2 : (N : ℝ) ≤ (φ n : ℝ) := Nat.cast_le.mpr (le_trans hn (hφ_mono.id_le n))
      have h3 : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact lt_of_le_of_lt (le_trans h1 (min_le_right _ _)) (lt_of_le_of_lt h3 hN)
    have hmem0 : (u₀, z_lim) ∈ ball u₀ ε ×ˢ ball w₀ R :=
      ⟨mem_ball_self hε, closedBall_subset_ball hρR (sphere_subset_closedBall hz_lim)⟩
    have hPc : ContinuousAt P (u₀, z_lim) :=
      (hP.continuousOn _ hmem0).continuousAt (hU_open.mem_nhds hmem0)
    have hPlim : Tendsto (fun n => P (u (φ n), z (φ n))) atTop (nhds (P (u₀, z_lim))) :=
      hPc.tendsto.comp (hu_lim.prodMk_nhds hφ_lim)
    simp only [hP0] at hPlim
    exact hsph z_lim hz_lim (tendsto_nhds_unique hPlim tendsto_const_nhds)
  obtain ⟨δ₁, hδ₁, hδ₁ε, hne₁⟩ := hsph_ne
  -- Continuity of `W(u) = (2πI)⁻¹ * ∮ z in C(w₀, ρ), ∂₂ P(u, z) / P(u, z)` at `u₀`
  let d2P : ℂ × ℂ → ℂ := fun p => deriv (fun z => P (p.1, z)) p.2
  have hd2_cont : ContinuousOn d2P (ball u₀ ε ×ˢ ball w₀ R) :=
    holomorphic_c2_partial2_continuous hU_open hP
  let Wf : ℂ → ℂ := fun u =>
    (2 * ↑Real.pi * I)⁻¹ * (∮ z in C(w₀, ρ), d2P (u, z) / P (u, z))
  have hW_cont : ContinuousAt Wf u₀ := by
    refine continuousAt_const.mul ?_
    simp only [circleIntegral, smul_eq_mul]
    let G : ℂ → ℝ → ℂ := fun u θ =>
      deriv (circleMap w₀ ρ) θ * (d2P (u, circleMap w₀ ρ θ) / P (u, circleMap w₀ ρ θ))
    have hK : IsCompact (closedBall u₀ δ₁ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      (isCompact_closedBall u₀ δ₁).prod isCompact_Icc
    have hG_cont : ContinuousOn (Function.uncurry G)
        (closedBall u₀ δ₁ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      rintro ⟨u, θ⟩ ⟨hu, _⟩
      have hmem : (u, circleMap w₀ ρ θ) ∈ ball u₀ ε ×ˢ ball w₀ R :=
        ⟨closedBall_subset_ball hδ₁ε hu,
         closedBall_subset_ball hρR (sphere_subset_closedBall (circleMap_mem_sphere w₀ hρ.le θ))⟩
      have hmap : Continuous (fun p : ℂ × ℝ => (p.1, circleMap w₀ ρ p.2)) := by fun_prop
      have hc1 : ContinuousAt (fun p : ℂ × ℝ => deriv (circleMap w₀ ρ) p.2) (u, θ) := by
        simp only [deriv_circleMap]; fun_prop
      have hc2 : ContinuousAt (fun p : ℂ × ℝ => d2P (p.1, circleMap w₀ ρ p.2)) (u, θ) :=
        ContinuousAt.comp (g := d2P)
          ((hd2_cont _ hmem).continuousAt (hU_open.mem_nhds hmem)) hmap.continuousAt
      have hc3 : ContinuousAt (fun p : ℂ × ℝ => P (p.1, circleMap w₀ ρ p.2)) (u, θ) :=
        ContinuousAt.comp (g := P)
          ((hP.continuousOn _ hmem).continuousAt (hU_open.mem_nhds hmem)) hmap.continuousAt
      exact (hc1.mul (hc2.div hc3 (hne₁ u hu _ (circleMap_mem_sphere w₀ hρ.le θ)))).continuousWithinAt
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hG_cont
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => B)
      (eventually_of_mem (ball_mem_nhds u₀ hδ₁) fun u hu =>
        (hG_cont.comp (Continuous.prodMk_right u).continuousOn
          (fun θ hθ => ⟨ball_subset_closedBall hu,
            Ioc_subset_Icc_self (by rwa [uIoc_of_le Real.two_pi_pos.le] at hθ)⟩)).aestronglyMeasurable
          measurableSet_uIoc)
      (eventually_of_mem (ball_mem_nhds u₀ hδ₁) fun u hu =>
        ae_of_all _ fun θ hθ => hB (u, θ) ⟨ball_subset_closedBall hu,
          Ioc_subset_Icc_self (by rwa [uIoc_of_le Real.two_pi_pos.le] at hθ)⟩)
      intervalIntegrable_const
      (ae_of_all _ fun θ hθ => by
        have hθ' : θ ∈ Icc (0 : ℝ) (2 * Real.pi) :=
          Ioc_subset_Icc_self (by rwa [uIoc_of_le Real.two_pi_pos.le] at hθ)
        exact (hG_cont.comp (Continuous.prodMk_left θ).continuousOn
          (fun u hu => ⟨hu, hθ'⟩)).continuousAt (closedBall_mem_nhds u₀ hδ₁))
  obtain ⟨δ₂, hδ₂, hδ₂_close⟩ := Metric.continuousAt_iff.mp hW_cont (1 / 2) (by norm_num)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, le_trans (min_le_left _ _) hδ₁ε.le,
    fun u hu => hne₁ u (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hu)), ?_⟩
  intro u hu hfu hf0
  have huε : u ∈ ball u₀ ε := lt_of_lt_of_le hu (le_trans (min_le_left _ _) hδ₁ε.le)
  have hPu : DifferentiableOn ℂ (fun z => P (u, z)) (ball w₀ R) := fun z hz =>
    ((hP (u, z) ⟨huε, hz⟩).differentiableAt (hU_open.mem_nhds ⟨huε, hz⟩)).comp z
      (differentiableAt_const u |>.prodMk differentiableAt_id) |>.differentiableWithinAt
  have hP0 : DifferentiableOn ℂ (fun z => P (u₀, z)) (ball w₀ R) := fun z hz =>
    ((hP (u₀, z) ⟨mem_ball_self hε, hz⟩).differentiableAt
      (hU_open.mem_nhds ⟨mem_ball_self hε, hz⟩)).comp z
      (differentiableAt_const u₀ |>.prodMk differentiableAt_id) |>.differentiableWithinAt
  have hWu : Wf u = ((∑ a ∈ hfu.toFinset, ordNat (fun z => P (u, z)) a : ℕ) : ℂ) :=
    argument_principle_ball hρ hρR hPu
      (hne₁ u (ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hu))) hfu
  have hW0 : Wf u₀ = ((∑ a ∈ hf0.toFinset, ordNat (fun z => P (u₀, z)) a : ℕ) : ℂ) :=
    argument_principle_ball hρ hρR hP0 hsph hf0
  have hlt : dist (Wf u) (Wf u₀) < 1 / 2 := hδ₂_close (lt_of_lt_of_le hu (min_le_right _ _))
  rw [hWu, hW0, dist_eq_norm] at hlt
  set n₁ : ℕ := ∑ a ∈ hfu.toFinset, ordNat (fun z => P (u, z)) a
  set n₂ : ℕ := ∑ a ∈ hf0.toFinset, ordNat (fun z => P (u₀, z)) a
  have hreal : |(n₁ : ℝ) - (n₂ : ℝ)| < 1 / 2 := by
    have : ‖((n₁ : ℂ) - (n₂ : ℂ))‖ = |(n₁ : ℝ) - (n₂ : ℝ)| := by
      rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    rwa [← this]
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : (n₁ : ℝ) + 1 ≤ (n₂ : ℝ) := by exact_mod_cast h
    rw [abs_lt] at hreal; linarith
  · have : (n₂ : ℝ) + 1 ≤ (n₁ : ℝ) := by exact_mod_cast h
    rw [abs_lt] at hreal; linarith

/-- A holomorphic function on an open subset of `C^2` has no isolated zero (Hartogs zero lemma). -/
lemma holomorphic_c2_no_isolated_zero {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    {P : ℂ × ℂ → ℂ} (hP : DifferentiableOn ℂ P U) {z₀ : ℂ × ℂ} (hz₀ : z₀ ∈ U)
    (hP0 : P z₀ = 0) {r : ℝ} (hr : 0 < r)
    (hiso : ∀ w ∈ U, dist w z₀ < r → P w = 0 → w = z₀) : False := by
  obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let R := min r r₁ / 2
  have hR_def : R = min r r₁ / 2 := rfl
  have hR : 0 < R := half_pos (lt_min hr hr₁)
  let ρ := R / 2
  have hρ_def : ρ = R / 2 := rfl
  have hρ : 0 < ρ := half_pos hR
  have hprod : ball z₀.1 R ×ˢ ball z₀.2 R ⊆ U := by
    rintro ⟨u, w⟩ ⟨hu, hw⟩
    refine hball ?_
    rw [mem_ball, Prod.dist_eq]
    exact max_lt (lt_trans hu (lt_of_lt_of_le (half_lt_self (lt_min hr hr₁)) (min_le_right _ _)))
      (lt_trans hw (lt_of_lt_of_le (half_lt_self (lt_min hr hr₁)) (min_le_right _ _)))
  have hsph : ∀ w ∈ sphere z₀.2 ρ, P (z₀.1, w) ≠ 0 := by
    intro w hw h0
    have hmem : (z₀.1, w) ∈ U := hprod ⟨mem_ball_self hR, mem_ball.mpr (by rw [mem_sphere.mp hw]; linarith)⟩
    have hd : dist (z₀.1, w) z₀ < r := by
      rw [Prod.dist_eq, dist_self, mem_sphere.mp hw, max_eq_right hρ.le]
      exact lt_of_lt_of_le (by linarith : ρ < min r r₁) (min_le_left _ _)
    have heq : w = z₀.2 := congrArg Prod.snd (hiso (z₀.1, w) hmem hd h0)
    have hsp : dist w z₀.2 = ρ := mem_sphere.mp hw
    rw [heq, dist_self] at hsp; linarith
  obtain ⟨δ, hδ, hδR, hsph_u, hsum_eq⟩ :=
    parametric_sum_orders_eq hR hρ (half_lt_self hR) (hP.mono hprod) hsph
  have hP0_d : DifferentiableOn ℂ (fun w => P (z₀.1, w)) (ball z₀.2 R) := fun w hw =>
    ((hP (z₀.1, w) (hprod ⟨mem_ball_self hR, hw⟩)).differentiableAt
      (hU.mem_nhds (hprod ⟨mem_ball_self hR, hw⟩))).comp w
      (differentiableAt_const z₀.1 |>.prodMk differentiableAt_id) |>.differentiableWithinAt
  have hf0 := finite_zeros_in_ball hρ (half_lt_self hR) hP0_d hsph
  have hz0_in : z₀.2 ∈ hf0.toFinset := hf0.mem_toFinset.mpr ⟨mem_ball_self hρ, hP0⟩
  have hpos0 : 1 ≤ ordNat (fun w => P (z₀.1, w)) z₀.2 := by
    refine (ordNat_pos_and_factor isOpen_ball hP0_d (mem_ball_self hR) hP0 fun h0 => ?_).1
    have hpt : z₀.2 + (ρ : ℂ) ∈ sphere z₀.2 ρ := by simp [abs_of_pos hρ]
    exact hsph _ hpt (holomorphic_c1_eq_zero_of_eventuallyEq isOpen_ball
      (convex_ball z₀.2 R).isPreconnected hP0_d (mem_ball_self hR) h0 _
      (closedBall_subset_ball (half_lt_self hR) (sphere_subset_closedBall hpt)))
  set u : ℂ := z₀.1 + ((δ / 2 : ℝ) : ℂ)
  have hu : u ∈ ball z₀.1 δ := by
    simp [u, abs_of_pos hδ, half_lt_self hδ]
  have hPu_d : DifferentiableOn ℂ (fun w => P (u, w)) (ball z₀.2 R) := fun w hw =>
    ((hP (u, w) (hprod ⟨lt_of_lt_of_le hu hδR, hw⟩)).differentiableAt
      (hU.mem_nhds (hprod ⟨lt_of_lt_of_le hu hδR, hw⟩))).comp w
      (differentiableAt_const u |>.prodMk differentiableAt_id) |>.differentiableWithinAt
  have hfu := finite_zeros_in_ball hρ (half_lt_self hR) hPu_d (hsph_u u hu)
  have hsum_pos : 0 < ∑ a ∈ hfu.toFinset, ordNat (fun w => P (u, w)) a := by
    rw [hsum_eq u hu hfu hf0]
    exact lt_of_lt_of_le Nat.zero_lt_one
      (le_trans hpos0 (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hz0_in))
  have hne_fs : hfu.toFinset.Nonempty := Finset.nonempty_of_ne_empty fun he => by
    rw [he, Finset.sum_empty] at hsum_pos; omega
  obtain ⟨w, hw⟩ := hne_fs
  obtain ⟨hwb, hPuw⟩ := hfu.mem_toFinset.mp hw
  have huw_U : (u, w) ∈ U := hprod ⟨lt_of_lt_of_le hu hδR, lt_trans hwb (half_lt_self hR)⟩
  have huw_d : dist (u, w) z₀ < r := by
    rw [Prod.dist_eq]
    have h1 : dist u z₀.1 < R := lt_of_lt_of_le hu hδR
    have h2 : dist w z₀.2 < R := lt_trans hwb (half_lt_self hR)
    have hRr : R < r := lt_of_lt_of_le (half_lt_self (lt_min hr hr₁)) (min_le_left _ _)
    exact max_lt (lt_trans h1 hRr) (lt_trans h2 hRr)
  have heq := congrArg Prod.fst (hiso (u, w) huw_U huw_d hPuw)
  have hune : u ≠ z₀.1 := by
    simp only [u, ne_eq, add_eq_left, ofReal_eq_zero]; linarith
  exact hune heq

/-- Laurent integral on circle of radius `r > 0` for a holomorphic function on `C \ {0}`. -/
noncomputable def laurentInt (g : ℂ → ℂ) (n : ℤ) (r : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi),
    g ((r : ℂ) * exp ((θ : ℂ) * I)) * ((r : ℂ) * exp ((θ : ℂ) * I)) ^ (-n)

lemma laurentInt_indep_radius {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {w : ℂ | w ≠ 0})
    (n : ℤ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    laurentInt g n r₁ = laurentInt g n r₂ := by
  -- Show `HasDerivAt (laurentInt g n) 0 r` for every `r > 0` via periodic FTC in `θ`
  have hderiv : ∀ r : ℝ, 0 < r → HasDerivAt (laurentInt g n) 0 r := fun r hr => by
    let F : ℝ → ℝ → ℂ := fun s θ =>
      g ((s : ℂ) * exp ((θ : ℂ) * I)) * ((s : ℂ) * exp ((θ : ℂ) * I)) ^ (-n)
    let F' : ℝ → ℝ → ℂ := fun s θ =>
      let w : ℂ := (s : ℂ) * exp ((θ : ℂ) * I)
      deriv g w * exp ((θ : ℂ) * I) * w ^ (-n) +
        g w * ((-n : ℤ) : ℂ) * w ^ (-n - 1) * exp ((θ : ℂ) * I)
    have hF_deriv : ∀ s > (0 : ℝ), ∀ θ : ℝ, HasDerivAt (fun t => F t θ) (F' s θ) s := by
      intro s hs θ
      set e : ℂ := exp ((θ : ℂ) * I)
      set w : ℂ := (s : ℂ) * e
      have hw : w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hs.ne') (exp_ne_zero _)
      have hws : HasDerivAt (fun t : ℝ => (t : ℂ) * e) e s := by
        simpa using Complex.ofRealCLM.hasDerivAt.mul_const e
      have hgd : HasDerivAt g (deriv g w) w :=
        ((hg w hw).differentiableAt (isOpen_ne.mem_nhds hw)).hasDerivAt
      have h1 : HasDerivAt (fun t : ℝ => g ((t : ℂ) * e)) (deriv g w * e) s :=
        (hgd.comp s hws).congr_deriv rfl
      have h2 : HasDerivAt (fun t : ℝ => ((t : ℂ) * e) ^ (-n))
          ((((-n : ℤ) : ℂ) * w ^ (-n - 1)) * e) s := by
        have hz : HasDerivAt (fun z : ℂ => z ^ (-n)) (((-n : ℤ) : ℂ) * w ^ (-n - 1)) w :=
          hasDerivAt_zpow (-n) w (Or.inl hw)
        exact (hz.comp s hws).congr_deriv rfl
      exact (h1.mul h2).congr_deriv (by dsimp [F', w, e]; ring)
    let δ := r / 2
    have hδ_def : δ = r / 2 := rfl
    have hδ : 0 < δ := half_pos hr
    have hK : IsCompact (closedBall r δ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      (isCompact_closedBall r δ).prod isCompact_Icc
    have hF'_cont : ContinuousOn (Function.uncurry F')
        (closedBall r δ ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      rintro ⟨s, θ⟩ ⟨hs, _⟩
      have hspos : 0 < s := by
        rw [mem_closedBall, Real.dist_eq, abs_le] at hs; linarith
      have hw : (s : ℂ) * exp ((θ : ℂ) * I) ≠ 0 :=
        mul_ne_zero (ofReal_ne_zero.mpr hspos.ne') (exp_ne_zero _)
      have hwmap : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * exp ((p.2 : ℂ) * I)) := by fun_prop
      have hdgc : ContinuousAt (deriv g) ((s : ℂ) * exp ((θ : ℂ) * I)) :=
        (hg.analyticAt (isOpen_ne.mem_nhds hw)).deriv.continuousAt
      have hgc : ContinuousAt g ((s : ℂ) * exp ((θ : ℂ) * I)) :=
        (hg.analyticAt (isOpen_ne.mem_nhds hw)).continuousAt
      have hc1 : ContinuousAt (fun p : ℝ × ℝ => deriv g ((p.1 : ℂ) * exp ((p.2 : ℂ) * I)))
          (s, θ) := ContinuousAt.comp (g := deriv g) hdgc hwmap.continuousAt
      have hc2 : ContinuousAt (fun p : ℝ × ℝ => g ((p.1 : ℂ) * exp ((p.2 : ℂ) * I)))
          (s, θ) := ContinuousAt.comp (g := g) hgc hwmap.continuousAt
      have hzp1 : ContinuousAt
          (fun p : ℝ × ℝ => ((p.1 : ℂ) * exp ((p.2 : ℂ) * I)) ^ (-n)) (s, θ) :=
        hwmap.continuousAt.zpow₀ (-n) (Or.inl hw)
      have hzp2 : ContinuousAt
          (fun p : ℝ × ℝ => ((p.1 : ℂ) * exp ((p.2 : ℂ) * I)) ^ (-n - 1)) (s, θ) :=
        hwmap.continuousAt.zpow₀ (-n - 1) (Or.inl hw)
      have hec : Continuous (fun p : ℝ × ℝ => exp ((p.2 : ℂ) * I)) := by fun_prop
      exact (((hc1.mul hec.continuousAt).mul hzp1).add
        (((hc2.mul continuousAt_const).mul hzp2).mul hec.continuousAt)).continuousWithinAt
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF'_cont
    have hdiff_int := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds r hδ)
      (eventually_of_mem (ball_mem_nhds r hδ) fun s hs => by
        have hspos : 0 < s := by rw [mem_ball, Real.dist_eq, abs_lt] at hs; linarith
        have hc : Continuous (F s) := by
          refine Continuous.mul ?_ ?_
          · exact hg.continuousOn.comp_continuous (by fun_prop) fun θ =>
              mul_ne_zero (ofReal_ne_zero.mpr hspos.ne') (exp_ne_zero _)
          · refine continuous_iff_continuousAt.mpr fun θ => ?_
            have hw : (s : ℂ) * exp ((θ : ℂ) * I) ≠ 0 :=
              mul_ne_zero (ofReal_ne_zero.mpr hspos.ne') (exp_ne_zero _)
            exact (show ContinuousAt (fun t : ℝ => (s : ℂ) * exp ((t : ℂ) * I)) θ by
              fun_prop).zpow₀ (-n) (Or.inl hw)
        exact hc.aestronglyMeasurable)
      ((show Continuous (F r) by
        refine Continuous.mul ?_ ?_
        · exact hg.continuousOn.comp_continuous (by fun_prop) fun θ =>
            mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
        · exact continuous_iff_continuousAt.mpr fun θ =>
            (show ContinuousAt (fun t : ℝ => (r : ℂ) * exp ((t : ℂ) * I)) θ by fun_prop).zpow₀
              (-n) (Or.inl (mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _))))
        |>.intervalIntegrable _ _)
      (by
        have hc : Continuous (F' r) := by
          refine continuous_iff_continuousAt.mpr fun θ => ?_
          have hw : (r : ℂ) * exp ((θ : ℂ) * I) ≠ 0 :=
            mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
          have hf1 : Continuous (fun t : ℝ => (r : ℂ) * exp ((t : ℂ) * I)) := by fun_prop
          have c1 : ContinuousAt (fun t : ℝ => deriv g ((r : ℂ) * exp ((t : ℂ) * I))) θ :=
            ContinuousAt.comp (g := deriv g)
              (hg.analyticAt (isOpen_ne.mem_nhds hw)).deriv.continuousAt hf1.continuousAt
          have c2 : ContinuousAt (fun t : ℝ => g ((r : ℂ) * exp ((t : ℂ) * I))) θ :=
            ContinuousAt.comp (g := g)
              (hg.analyticAt (isOpen_ne.mem_nhds hw)).continuousAt hf1.continuousAt
          have c3 := hf1.continuousAt.zpow₀ (-n) (Or.inl hw)
          have c4 := hf1.continuousAt.zpow₀ (-n - 1) (Or.inl hw)
          have ce : Continuous (fun t : ℝ => exp ((t : ℂ) * I)) := by fun_prop
          exact ((c1.mul ce.continuousAt).mul c3).add
            (((c2.mul continuousAt_const).mul c4).mul ce.continuousAt)
        exact hc.aestronglyMeasurable)
      (ae_of_all _ fun θ hθ s hs => hB (s, θ) ⟨ball_subset_closedBall hs,
        Ioc_subset_Icc_self ((uIoc_of_le Real.two_pi_pos.le).symm ▸ hθ)⟩)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume 0 (2 * Real.pi))
      (ae_of_all _ fun θ _ s hs =>
        hF_deriv s (by have h1 : |s - r| < δ := by simpa [Real.dist_eq] using mem_ball.mp hs
                       rw [abs_lt] at h1; linarith) θ)
    -- Show `∫ θ in 0..2π, F' r θ = 0` via `d/dθ (F r θ) = I * r * F' r θ`
    have htheta : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (F r) ((I * (r : ℂ)) * F' r θ) θ := by
      intro θ _
      set e : ℂ := exp ((θ : ℂ) * I)
      set w : ℂ := (r : ℂ) * e
      have hw : w ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
      have hwt : HasDerivAt (fun t : ℝ => (r : ℂ) * exp ((t : ℂ) * I)) (w * I) θ := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const I
        have h2 := (Complex.hasDerivAt_exp ((θ : ℂ) * I)).comp θ h1
        simpa [w, e, mul_assoc] using h2.const_mul (r : ℂ)
      have hgd : HasDerivAt g (deriv g w) w :=
        ((hg w hw).differentiableAt (isOpen_ne.mem_nhds hw)).hasDerivAt
      have h1 : HasDerivAt (fun t : ℝ => g ((r : ℂ) * exp ((t : ℂ) * I)))
          (deriv g w * (w * I)) θ := hgd.comp θ hwt
      have h2 : HasDerivAt (fun t : ℝ => ((r : ℂ) * exp ((t : ℂ) * I)) ^ (-n))
          ((((-n : ℤ) : ℂ) * w ^ (-n - 1)) * (w * I)) θ := by
        have hz : HasDerivAt (fun z : ℂ => z ^ (-n)) (((-n : ℤ) : ℂ) * w ^ (-n - 1)) w :=
          hasDerivAt_zpow (-n) w (Or.inl hw)
        exact hz.comp θ hwt
      exact (h1.mul h2).congr_deriv (by dsimp [F', w, e]; ring)
    have hF'i : IntervalIntegrable (fun θ => (I * (r : ℂ)) * F' r θ) volume 0 (2 * Real.pi) :=
      hdiff_int.1.const_mul (I * (r : ℂ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt htheta hF'i
    rw [intervalIntegral.integral_const_mul] at hftc
    have hper : F r (2 * Real.pi) = F r 0 := by
      simp [F, exp_two_pi_mul_I]
    rw [hper, sub_self] at hftc
    have hne_ir : I * (r : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hr.ne')
    have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), F' r θ = 0 :=
      (mul_eq_zero.mp hftc).resolve_left hne_ir
    have hd2 : HasDerivAt (laurentInt g n) (∫ t in (0 : ℝ)..(2 * Real.pi), F' r t) r :=
      hdiff_int.2
    rwa [hzero] at hd2
  have hconst : ∀ a b : ℝ, 0 < a → a ≤ b → laurentInt g n a = laurentInt g n b := by
    intro a b ha hab
    have hcont : ContinuousOn (laurentInt g n) (Icc a b) := fun s hs =>
      (hderiv s (lt_of_lt_of_le ha hs.1)).continuousAt.continuousWithinAt
    have hd : ∀ s ∈ interior (Icc a b), HasDerivWithinAt (laurentInt g n) 0 (interior (Icc a b)) s :=
      fun s hs => by
        rw [interior_Icc] at hs
        exact (hderiv s (lt_trans ha hs.1)).hasDerivWithinAt
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rfl
    · exact Convex.is_const_of_fderivWithin_eq_zero (convex_Icc a b)
        (fun s hs => (hderiv s (lt_of_lt_of_le ha hs.1)).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          have h0 := (hderiv s (lt_of_lt_of_le ha hs.1)).hasFDerivAt.hasFDerivWithinAt (s := Icc a b)
          exact (h0.fderivWithin (uniqueDiffOn_Icc hlt s hs)).trans (by ext; simp))
        (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rcases le_total r₁ r₂ with h | h
  · exact hconst r₁ r₂ hr₁ h
  · exact (hconst r₂ r₁ hr₂ h).symm

/-- Elementary Fejer-kernel Fourier uniqueness for continuous `2*pi`-periodic functions. -/
lemma periodic_eq_zero_of_fourier_zero {f : ℝ → ℂ} (hf : Continuous f)
    (hper : ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ)
    (hzero : ∀ n : ℤ, ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * exp (-(n : ℂ) * (θ : ℂ) * I) = 0) :
    ∀ θ : ℝ, f θ = 0 := by
  -- Use `(1 + cos(θ - θ₀))^N` trig polynomial peak at `θ₀`!
  have hshift : ∀ (n : ℤ) (θ₀ : ℝ),
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ + θ₀) * exp (-(n : ℂ) * (θ : ℂ) * I) = 0 := by
    intro n θ₀
    have hper_g : Function.Periodic (fun θ : ℝ => f θ * exp (-(n : ℂ) * (θ : ℂ) * I))
        (2 * Real.pi) := fun θ => by
      have hexp : exp (-(n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * I) =
          exp (-(n : ℂ) * (θ : ℂ) * I) := by
        rw [show -(n : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ) * I =
          -(n : ℂ) * (θ : ℂ) * I + ((-n : ℤ) : ℂ) * (2 * ↑Real.pi * I) by push_cast; ring,
          exp_add, exp_int_mul_two_pi_mul_I, mul_one]
      dsimp only; rw [hper θ, hexp]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ => f θ * exp (-(n : ℂ) * (θ : ℂ) * I)) θ₀ (a := 0) (b := 2 * Real.pi)
    have hper_int : ∫ θ in θ₀..(2 * Real.pi + θ₀), f θ * exp (-(n : ℂ) * (θ : ℂ) * I) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * exp (-(n : ℂ) * (θ : ℂ) * I) := by
      simpa [zero_add, add_comm] using hper_g.intervalIntegral_add_eq θ₀ 0
    have hfac : ∀ θ : ℝ, f (θ + θ₀) * exp (-(n : ℂ) * ((θ + θ₀ : ℝ) : ℂ) * I) =
        exp (-(n : ℂ) * (θ₀ : ℂ) * I) * (f (θ + θ₀) * exp (-(n : ℂ) * (θ : ℂ) * I)) := by
      intro θ
      rw [show -(n : ℂ) * ((θ + θ₀ : ℝ) : ℂ) * I =
        -(n : ℂ) * (θ₀ : ℂ) * I + (-(n : ℂ) * (θ : ℂ) * I) by push_cast; ring, exp_add]
      ring
    simp_rw [hfac] at hcomp
    rw [intervalIntegral.integral_const_mul, zero_add, hper_int, hzero n] at hcomp
    exact (mul_eq_zero.mp hcomp).resolve_left (exp_ne_zero _)
  -- By binomial expansion, `((1 + cos θ) / 2)^k` is a finite linear combination of `exp(-n θ I)`
  have htrig : ∀ (k : ℕ) (θ₀ : ℝ),
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        f (θ + θ₀) * (((1 + Real.cos θ) / 2 : ℝ) : ℂ) ^ k = 0 := by
    intro k θ₀
    have hcos : ∀ θ : ℝ, (((1 + Real.cos θ) / 2 : ℝ) : ℂ) =
        (1 / 2 : ℂ) + (1 / 4 : ℂ) * exp (-((-1 : ℤ) : ℂ) * (θ : ℂ) * I) +
          (1 / 4 : ℂ) * exp (-((1 : ℤ) : ℂ) * (θ : ℂ) * I) := by
      intro θ
      push_cast
      rw [Complex.cos]
      simp only [neg_neg, one_mul, neg_mul]
      ring
    -- Prove by induction on `k` that `(((1 + cos θ)/2) : ℂ)^k` lies in span of `exp(-n θ I)`
    have hspan : ∃ (S : Finset ℤ) (coeff : ℤ → ℂ), ∀ θ : ℝ,
        (((1 + Real.cos θ) / 2 : ℝ) : ℂ) ^ k =
          ∑ n ∈ S, coeff n * exp (-(n : ℂ) * (θ : ℂ) * I) := by
      induction k with
      | zero =>
        refine ⟨{0}, fun _ => 1, fun θ => by simp⟩
      | succ m ih =>
        obtain ⟨S, coeff, hS⟩ := ih
        let T : Finset ℤ := S ∪ S.image (· + 1) ∪ S.image (· - 1)
        let c' : ℤ → ℂ := fun n =>
          (if n ∈ S then (1 / 2 : ℂ) * coeff n else 0) +
          (if n + 1 ∈ S then (1 / 4 : ℂ) * coeff (n + 1) else 0) +
          (if n - 1 ∈ S then (1 / 4 : ℂ) * coeff (n - 1) else 0)
        refine ⟨T, c', fun θ => ?_⟩
        rw [pow_succ, hS θ, hcos θ]
        have s1 : ∑ n ∈ T, (if n ∈ S then (1 / 2 : ℂ) * coeff n else 0) *
            exp (-(n : ℂ) * (θ : ℂ) * I) =
            (∑ n ∈ S, coeff n * exp (-(n : ℂ) * (θ : ℂ) * I)) * (1 / 2 : ℂ) := by
          rw [Finset.sum_mul]
          refine (Finset.sum_subset (Finset.subset_union_left.trans Finset.subset_union_left)
            (fun n _ hn => by by_cases h : n ∈ S; exact (hn h).elim; rw [if_neg h, zero_mul])).symm.trans
            (Finset.sum_congr rfl fun n hn => by rw [if_pos hn]; ring)
        have s2' : ∑ n ∈ T, (if n + 1 ∈ S then (1 / 4 : ℂ) * coeff (n + 1) else 0) *
            exp (-(n : ℂ) * (θ : ℂ) * I) =
            (∑ m ∈ S, coeff m * exp (-(m : ℂ) * (θ : ℂ) * I)) *
              ((1 / 4 : ℂ) * exp (-((-1 : ℤ) : ℂ) * (θ : ℂ) * I)) := by
          have hl : ∑ n ∈ T, (if n + 1 ∈ S then (1 / 4 : ℂ) * coeff (n + 1) else 0) *
              exp (-(n : ℂ) * (θ : ℂ) * I) =
              ∑ n ∈ S.image (· - 1), ((1 / 4 : ℂ) * coeff (n + 1)) *
                exp (-(n : ℂ) * (θ : ℂ) * I) := by
            refine (Finset.sum_subset Finset.subset_union_right fun n _ hn => ?_).symm.trans
              (Finset.sum_congr rfl fun n hn => ?_)
            · have hns : n + 1 ∉ S := fun h => hn (Finset.mem_image.mpr ⟨n + 1, h, by omega⟩)
              rw [if_neg hns, zero_mul]
            · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
              have hm' : m - 1 + 1 ∈ S := by simpa using hm
              rw [if_pos hm']
          have hinj1 : Set.InjOn (· - 1 : ℤ → ℤ) S := fun a _ b _ (h : a - 1 = b - 1) => by omega
          rw [hl, Finset.sum_image hinj1, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          push_cast
          rw [show -((m : ℂ) - 1) * (θ : ℂ) * I =
            -(m : ℂ) * (θ : ℂ) * I + (θ : ℂ) * I by ring, exp_add]
          simp only [neg_neg, one_mul]; ring
        have s3' : ∑ n ∈ T, (if n - 1 ∈ S then (1 / 4 : ℂ) * coeff (n - 1) else 0) *
            exp (-(n : ℂ) * (θ : ℂ) * I) =
            (∑ m ∈ S, coeff m * exp (-(m : ℂ) * (θ : ℂ) * I)) *
              ((1 / 4 : ℂ) * exp (-((1 : ℤ) : ℂ) * (θ : ℂ) * I)) := by
          have hl : ∑ n ∈ T, (if n - 1 ∈ S then (1 / 4 : ℂ) * coeff (n - 1) else 0) *
              exp (-(n : ℂ) * (θ : ℂ) * I) =
              ∑ n ∈ S.image (· + 1), ((1 / 4 : ℂ) * coeff (n - 1)) *
                exp (-(n : ℂ) * (θ : ℂ) * I) := by
            refine (Finset.sum_subset
              (Finset.subset_union_right.trans Finset.subset_union_left)
              fun n _ hn => ?_).symm.trans (Finset.sum_congr rfl fun n hn => ?_)
            · have hns : n - 1 ∉ S := fun h => hn (Finset.mem_image.mpr ⟨n - 1, h, by omega⟩)
              rw [if_neg hns, zero_mul]
            · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
              have hm' : m + 1 - 1 ∈ S := by simpa using hm
              rw [if_pos hm']
          have hinj2 : Set.InjOn (· + 1 : ℤ → ℤ) S := fun a _ b _ (h : a + 1 = b + 1) => by omega
          rw [hl, Finset.sum_image hinj2, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          push_cast
          rw [show -((m : ℂ) + 1) * (θ : ℂ) * I =
            -(m : ℂ) * (θ : ℂ) * I + (-(θ : ℂ) * I) by ring, exp_add]
          simp only [one_mul, neg_mul]; ring
        dsimp only [c']
        simp_rw [add_mul, Finset.sum_add_distrib]
        rw [s1, s2', s3']; ring
    obtain ⟨S, coeff, hS⟩ := hspan
    simp_rw [hS, Finset.mul_sum, show ∀ (θ : ℝ) (n : ℤ),
      f (θ + θ₀) * (coeff n * exp (-(n : ℂ) * (θ : ℂ) * I)) =
        coeff n * (f (θ + θ₀) * exp (-(n : ℂ) * (θ : ℂ) * I)) from fun _ _ => by ring]
    rw [intervalIntegral.integral_finsetSum fun n _ =>
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [intervalIntegral.integral_const_mul, hshift n θ₀, mul_zero]
  -- Concentrate at `θ = 0` using periodicity on `[-pi, pi]`
  intro θ₀
  by_contra hne
  set ε := ‖f θ₀‖ / 3
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr hne) (by norm_num)
  obtain ⟨δ₀, hδ₀, hclose⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := θ₀)) ε hε
  set δ := min δ₀ (Real.pi / 2)
  have hδ : 0 < δ := lt_min hδ₀ (half_pos Real.pi_pos)
  have hδpi : δ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)
  let K : ℝ → ℝ := fun θ => (1 + Real.cos θ) / 2
  have hK_nn : ∀ θ, 0 ≤ K θ := fun θ => by dsimp [K]; linarith [Real.neg_one_le_cos θ]
  have hK_le1 : ∀ θ, K θ ≤ 1 := fun θ => by dsimp [K]; linarith [Real.cos_le_one θ]
  set q : ℝ := K δ
  have hq_lt1 : q < 1 := by
    dsimp [q, K]
    have : Real.cos δ < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hδ.le, hδpi.le⟩ hδ
    rw [Real.cos_zero] at this; linarith
  have hq_pos : 0 < q := by
    dsimp [q, K]
    have : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos], min_le_right _ _⟩
    linarith
  have hK_tail : ∀ θ ∈ Icc (-Real.pi) Real.pi, δ ≤ |θ| → K θ ≤ q := by
    intro θ hθ hge
    dsimp [q, K]
    rw [← Real.cos_abs θ]
    have habs : |θ| ≤ Real.pi := abs_le.mpr hθ
    have hle : Real.cos |θ| ≤ Real.cos δ :=
      Real.strictAntiOn_cos.antitoneOn ⟨hδ.le, hδpi.le⟩ ⟨hδ.le.trans hge, habs⟩ hge
    linarith
  -- Integral on `[-pi, pi]` also equals `0`
  have hint_sym : ∀ k : ℕ,
      ∫ θ in (-Real.pi)..Real.pi, f (θ + θ₀) * ((K θ : ℝ) : ℂ) ^ k = 0 := by
    intro k
    have hp : Function.Periodic (fun θ : ℝ => f (θ + θ₀) * ((K θ : ℝ) : ℂ) ^ k) (2 * Real.pi) :=
      fun θ => by
        simp only [K, show θ + 2 * Real.pi + θ₀ = (θ + θ₀) + 2 * Real.pi by ring, hper,
          Real.cos_add_two_pi]
    have heq := hp.intervalIntegral_add_eq (-Real.pi) 0
    simp only [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at heq
    rw [heq]; exact htrig k θ₀
  -- Lower bound on `I_k = ∫_{-pi}^{pi} K(θ)^k dθ`
  have hIk_pos : ∀ k : ℕ, 0 < ∫ θ in (-Real.pi)..Real.pi, K θ ^ k := by
    intro k
    refine intervalIntegral.integral_pos (by linarith [Real.pi_pos])
      (Continuous.continuousOn (by dsimp [K]; fun_prop))
      (fun θ _ => pow_nonneg (hK_nn θ) k)
      ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, by simp [K]⟩
  set M : ℝ := sSup ((fun θ => ‖f (θ + θ₀) - f θ₀‖) '' Icc (-Real.pi) Real.pi)
  have hM_bdd : ∀ θ ∈ Icc (-Real.pi) Real.pi, ‖f (θ + θ₀) - f θ₀‖ ≤ M := fun θ hθ =>
    le_csSup (isCompact_Icc.image (by fun_prop)).bddAbove (mem_image_of_mem _ hθ)
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg _)
    (hM_bdd 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)
  -- On `[-δ/2, δ/2]`, `K θ ≥ r₀ > q`
  set r₀ : ℝ := K (δ / 2)
  have hqr : q < r₀ := by
    dsimp [q, r₀, K]
    have : Real.cos δ < Real.cos (δ / 2) :=
      Real.strictAntiOn_cos ⟨by linarith, by linarith⟩ ⟨hδ.le, hδpi.le⟩ (half_lt_self hδ)
    linarith
  have hr₀_pos : 0 < r₀ := lt_trans hq_pos hqr
  have hIk_lo : ∀ k : ℕ, δ * r₀ ^ k ≤ ∫ θ in (-Real.pi)..Real.pi, K θ ^ k := by
    intro k
    have hc : Continuous (fun θ => K θ ^ k) := by dsimp [K]; fun_prop
    have h1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (-Real.pi) (-(δ / 2)))
      (hc.intervalIntegrable (-(δ / 2)) (δ / 2))).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hc.intervalIntegrable (-Real.pi) (δ / 2))
      (hc.intervalIntegrable (δ / 2) Real.pi)).symm
    have hnn1 : 0 ≤ ∫ θ in (-Real.pi)..(-(δ / 2)), K θ ^ k :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun θ _ => pow_nonneg (hK_nn θ) k
    have hnn2 : 0 ≤ ∫ θ in (δ / 2)..Real.pi, K θ ^ k :=
      intervalIntegral.integral_nonneg (μ := volume) (by linarith) fun θ _ => pow_nonneg (hK_nn θ) k
    have hmid : δ * r₀ ^ k ≤ ∫ θ in (-(δ / 2))..(δ / 2), K θ ^ k := by
      have hle : ∫ _ in (-(δ / 2))..(δ / 2), r₀ ^ k ≤ ∫ θ in (-(δ / 2))..(δ / 2), K θ ^ k :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hc.intervalIntegrable _ _) fun θ hθ => by
            refine pow_le_pow_left₀ hr₀_pos.le ?_ k
            dsimp [r₀, K]
            rw [← Real.cos_abs θ]
            have habs : |θ| ≤ δ / 2 := abs_le.mpr hθ
            linarith [Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, by linarith⟩
              ⟨by linarith, by linarith⟩ habs]
      simpa [show δ / 2 - -(δ / 2) = δ by ring] using hle
    linarith
  -- For any `k`, `‖f θ₀‖ * I_k ≤ ε * I_k + 2 * π * M * q^k`
  have hbound : ∀ k : ℕ,
      (2 * ε) * (∫ θ in (-Real.pi)..Real.pi, K θ ^ k) ≤ 2 * Real.pi * M * q ^ k := by
    intro k
    set Ik : ℝ := ∫ θ in (-Real.pi)..Real.pi, K θ ^ k
    have hsplit : f θ₀ * (Ik : ℂ) =
        -(∫ θ in (-Real.pi)..Real.pi, (f (θ + θ₀) - f θ₀) * ((K θ : ℝ) : ℂ) ^ k) := by
      have hc1 : IntervalIntegrable (fun θ => f (θ + θ₀) * ((K θ : ℝ) : ℂ) ^ k)
          volume (-Real.pi) Real.pi := Continuous.intervalIntegrable (by dsimp [K]; fun_prop) _ _
      have hc2 : IntervalIntegrable (fun θ => f θ₀ * ((K θ : ℝ) : ℂ) ^ k)
          volume (-Real.pi) Real.pi := Continuous.intervalIntegrable (by dsimp [K]; fun_prop) _ _
      have hsub := intervalIntegral.integral_sub hc1 hc2
      simp_rw [← sub_mul] at hsub
      rw [hint_sym k, zero_sub, intervalIntegral.integral_const_mul] at hsub
      have hIk_c : ∫ θ in (-Real.pi)..Real.pi, ((K θ : ℝ) : ℂ) ^ k = (Ik : ℂ) := by
        simp_rw [← ofReal_pow]
        exact intervalIntegral.integral_ofReal
      rw [hIk_c] at hsub
      linear_combination hsub
    have hn1 : ‖f θ₀‖ * Ik ≤
        ∫ θ in (-Real.pi)..Real.pi, ‖f (θ + θ₀) - f θ₀‖ * K θ ^ k := by
      have h1 := congrArg norm hsplit
      rw [norm_mul, norm_real, Real.norm_of_nonneg (hIk_pos k).le, norm_neg] at h1
      rw [h1]
      refine (intervalIntegral.norm_integral_le_of_norm_le
        (g := fun θ => ‖f (θ + θ₀) - f θ₀‖ * K θ ^ k)
        (by linarith [Real.pi_pos])
        (ae_of_all _ fun θ _ => by
          rw [norm_mul, ← ofReal_pow, norm_real, Real.norm_of_nonneg (pow_nonneg (hK_nn θ) k)])
        (Continuous.intervalIntegrable (by dsimp [K]; fun_prop) _ _))
    have hpw : ∀ θ ∈ Icc (-Real.pi) Real.pi,
        ‖f (θ + θ₀) - f θ₀‖ * K θ ^ k ≤ ε * K θ ^ k + M * q ^ k := by
      intro θ hθ
      by_cases hlt : |θ| < δ
      · have hc : ‖f (θ + θ₀) - f θ₀‖ ≤ ε := by
          have : dist (θ + θ₀) θ₀ < δ₀ := by
            rw [Real.dist_eq, add_sub_cancel_right]
            exact lt_of_lt_of_le hlt (min_le_left _ _)
          exact le_of_lt (by simpa [dist_eq_norm] using hclose this)
        have : ‖f (θ + θ₀) - f θ₀‖ * K θ ^ k ≤ ε * K θ ^ k :=
          mul_le_mul_of_nonneg_right hc (pow_nonneg (hK_nn θ) k)
        linarith [mul_nonneg hM_nn (pow_nonneg hq_pos.le k)]
      · push Not at hlt
        have : ‖f (θ + θ₀) - f θ₀‖ * K θ ^ k ≤ M * q ^ k :=
          mul_le_mul (hM_bdd θ hθ) (pow_le_pow_left₀ (hK_nn θ) (hK_tail θ hθ hlt) k)
            (pow_nonneg (hK_nn θ) k) hM_nn
        linarith [mul_nonneg hε.le (pow_nonneg (hK_nn θ) k)]
    have hn2 : ∫ θ in (-Real.pi)..Real.pi, ‖f (θ + θ₀) - f θ₀‖ * K θ ^ k ≤
        ε * Ik + 2 * Real.pi * M * q ^ k := by
      calc ∫ θ in (-Real.pi)..Real.pi, ‖f (θ + θ₀) - f θ₀‖ * K θ ^ k
          ≤ ∫ θ in (-Real.pi)..Real.pi, (ε * K θ ^ k + M * q ^ k) :=
            intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
              (Continuous.intervalIntegrable (by dsimp [K]; fun_prop) _ _)
              (Continuous.intervalIntegrable (by dsimp [K]; fun_prop) _ _) hpw
        _ = ε * Ik + 2 * Real.pi * M * q ^ k := by
            rw [intervalIntegral.integral_add
              (Continuous.intervalIntegrable (by dsimp [K]; fun_prop) _ _)
              intervalIntegrable_const,
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
            simp only [smul_eq_mul]; ring
    have hf3 : ‖f θ₀‖ = 3 * ε := by dsimp [ε]; ring
    rw [hf3] at hn1; linarith
  -- Divide by `r₀^k`: `2 * ε * δ ≤ 2 * π * M * (q / r₀)^k → 0`, contradiction!
  have htend : Tendsto (fun k : ℕ => 2 * Real.pi * M * (q / r₀) ^ k) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hr₀_pos).mpr hqr)).const_mul (2 * Real.pi * M)
  obtain ⟨k, hk⟩ := (tendsto_order.mp htend).2 (2 * ε * δ) (by positivity) |>.exists
  have h1 : 2 * ε * δ * r₀ ^ k ≤ 2 * Real.pi * M * q ^ k :=
    le_trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hIk_lo k) (by positivity))
      (hbound k)
  have h2 : 2 * ε * δ ≤ 2 * Real.pi * M * (q / r₀) ^ k := by
    have hpr : 0 < r₀ ^ k := pow_pos hr₀_pos k
    rw [div_pow, show 2 * Real.pi * M * (q ^ k / r₀ ^ k) = (2 * Real.pi * M * q ^ k) / r₀ ^ k by ring,
      le_div_iff₀ hpr]
    exact h1
  linarith

/-- Laurent scaling rigidity on `C \ {0}`: if `g(3 w) = μ g(w)` and `μ ∉ 3^Z`, then `g = 0`. -/
lemma laurent_eq_zero_of_scale {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {w : ℂ | w ≠ 0})
    {μ : ℂ} (hscale : ∀ w : ℂ, w ≠ 0 → g (3 * w) = μ * g w)
    (hno : ∀ n : ℤ, μ ≠ (3 : ℂ) ^ n) :
    ∀ w : ℂ, w ≠ 0 → g w = 0 := by
  have hL : ∀ (n : ℤ) (r : ℝ), 0 < r → laurentInt g n r = 0 := by
    intro n r hr
    have h1 : laurentInt g n (3 * r) = laurentInt g n r :=
      laurentInt_indep_radius hg n (by positivity) hr
    have h2 : laurentInt g n (3 * r) = (μ * (3 : ℂ) ^ (-n)) * laurentInt g n r := by
      unfold laurentInt
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have hw : (r : ℂ) * exp ((θ : ℂ) * I) ≠ 0 :=
        mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
      have h3r : ((3 * r : ℝ) : ℂ) * exp ((θ : ℂ) * I) =
          3 * ((r : ℂ) * exp ((θ : ℂ) * I)) := by push_cast; ring
      rw [h3r, hscale _ hw, mul_zpow]
      ring
    rw [h1] at h2
    have h3 : (μ * (3 : ℂ) ^ (-n) - 1) * laurentInt g n r = 0 := by linear_combination -h2
    refine (mul_eq_zero.mp h3).resolve_left fun h0 => hno n ?_
    have h4 : μ * (3 : ℂ) ^ (-n) = 1 := sub_eq_zero.mp h0
    calc μ = (μ * (3 : ℂ) ^ (-n)) * (3 : ℂ) ^ n := by
          rw [mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℂ) ≠ 0), neg_add_cancel, zpow_zero,
            mul_one]
      _ = (3 : ℂ) ^ n := by rw [h4, one_mul]
  intro w hw
  set r := ‖w‖
  have hr : 0 < r := norm_pos_iff.mpr hw
  let f : ℝ → ℂ := fun θ => g ((r : ℂ) * exp ((θ : ℂ) * I))
  have hf_cont : Continuous f :=
    hg.continuousOn.comp_continuous (by fun_prop) fun θ =>
      mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
  have hf_per : ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ := fun θ => by
    simp only [f, show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * ↑Real.pi * I by
      push_cast; ring, exp_add, exp_two_pi_mul_I, mul_one]
  have hf_four : ∀ n : ℤ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * exp (-(n : ℂ) * (θ : ℂ) * I) = 0 := by
    intro n
    have h0 := hL n r hr
    unfold laurentInt at h0
    have hfac : ∀ θ : ℝ,
        g ((r : ℂ) * exp ((θ : ℂ) * I)) * ((r : ℂ) * exp ((θ : ℂ) * I)) ^ (-n) =
          (r : ℂ) ^ (-n) * (f θ * exp (-(n : ℂ) * (θ : ℂ) * I)) := by
      intro θ
      rw [mul_zpow, ← exp_int_mul]
      simp only [f]; push_cast; ring
    simp_rw [hfac] at h0
    rw [intervalIntegral.integral_const_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (zpow_ne_zero _ (ofReal_ne_zero.mpr hr.ne'))
  have hall := periodic_eq_zero_of_fourier_zero hf_cont hf_per hf_four
  have harg := hall (arg w)
  have hw_eq : (r : ℂ) * exp ((arg w : ℂ) * I) = w := norm_mul_exp_arg_mul_I w
  simpa [f, hw_eq] using harg

/-- Laurent scaling rigidity for `g(3 w) = (1/3) g(w)`: `g(w) = c * w⁻¹`. -/
lemma laurent_eq_inv_of_scale {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g {w : ℂ | w ≠ 0})
    (hscale : ∀ w : ℂ, w ≠ 0 → g (3 * w) = (1 / 3 : ℂ) * g w) :
    ∃ c : ℂ, ∀ w : ℂ, w ≠ 0 → g w = c * w⁻¹ := by
  let c : ℂ := (2 * (Real.pi : ℂ))⁻¹ * laurentInt g (-1) 1
  refine ⟨c, ?_⟩
  let g₁ : ℂ → ℂ := fun w => g w - c * w⁻¹
  have hg₁ : DifferentiableOn ℂ g₁ {w : ℂ | w ≠ 0} := fun w hw =>
    (hg w hw).sub (differentiableWithinAt_const c |>.mul (differentiableWithinAt_id.inv hw))
  have hL : ∀ (n : ℤ) (r : ℝ), 0 < r → laurentInt g₁ n r = 0 := by
    intro n r hr
    rw [laurentInt_indep_radius hg₁ n hr zero_lt_one]
    by_cases hn : n = -1
    · subst hn
      unfold laurentInt g₁
      simp only [ofReal_one, one_mul, neg_neg, zpow_one]
      have h1 : ∀ θ : ℝ,
          (g (exp ((θ : ℂ) * I)) - c * (exp ((θ : ℂ) * I))⁻¹) * exp ((θ : ℂ) * I) =
            g (exp ((θ : ℂ) * I)) * exp ((θ : ℂ) * I) - c := fun θ => by
        rw [sub_mul, mul_assoc, inv_mul_cancel₀ (exp_ne_zero _), mul_one]
      simp_rw [h1]
      have hci1 : IntervalIntegrable
          (fun θ : ℝ => g (exp ((θ : ℂ) * I)) * exp ((θ : ℂ) * I)) volume 0 (2 * Real.pi) :=
        ((hg.continuousOn.comp_continuous
          (show Continuous (fun θ : ℝ => exp ((θ : ℂ) * I)) by fun_prop)
          fun _ => exp_ne_zero _).mul
          (show Continuous (fun θ : ℝ => exp ((θ : ℂ) * I)) by fun_prop)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hci1 intervalIntegrable_const,
        intervalIntegral.integral_const]
      have hL1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), g (exp ((θ : ℂ) * I)) * exp ((θ : ℂ) * I) =
          laurentInt g (-1) 1 := by simp [laurentInt]
      rw [hL1]
      simp only [sub_zero, real_smul, c]
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast; field_simp [h2pi]; ring
    · have hsc₁ : ∀ w : ℂ, w ≠ 0 → g₁ (3 * w) = (1 / 3 : ℂ) * g₁ w := fun w hw => by
        simp only [g₁, hscale w hw, mul_inv]; ring
      have h1 := laurentInt_indep_radius hg₁ n (show (0 : ℝ) < 3 by norm_num) zero_lt_one
      have h2 : laurentInt g₁ n 3 = ((1 / 3 : ℂ) * (3 : ℂ) ^ (-n)) * laurentInt g₁ n 1 := by
        unfold laurentInt
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        have h3 : ((3 : ℝ) : ℂ) * exp ((θ : ℂ) * I) = 3 * exp ((θ : ℂ) * I) := by push_cast; rfl
        simp only [ofReal_one, one_mul]
        rw [h3, hsc₁ _ (exp_ne_zero _), mul_zpow]; ring
      rw [h1] at h2
      have h3 : ((1 / 3 : ℂ) * (3 : ℂ) ^ (-n) - 1) * laurentInt g₁ n 1 = 0 := by
        linear_combination -h2
      refine (mul_eq_zero.mp h3).resolve_left fun h0 => hn ?_
      have h4 : (3 : ℂ) ^ (-(n + 1)) = 1 := by
        rw [show -(n + 1) = (-1 : ℤ) + (-n) by omega, zpow_add₀ (by norm_num : (3 : ℂ) ≠ 0),
          zpow_neg_one, ← one_div]
        exact sub_eq_zero.mp h0
      have h4r : (3 : ℝ) ^ (-(n + 1)) = 1 := by
        have h4' : (((3 : ℝ) ^ (-(n + 1)) : ℝ) : ℂ) = (1 : ℂ) := by simpa using h4
        exact_mod_cast h4'
      have : -(n + 1) = 0 := by
        by_contra hnz
        rcases lt_or_gt_of_ne hnz with hlt | hgt
        · have hlt' : (3 : ℝ) ^ (-(n + 1)) < (3 : ℝ) ^ (0 : ℤ) :=
            zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 3) hlt
          rw [h4r, zpow_zero] at hlt'; linarith
        · have hgt' : (3 : ℝ) ^ (0 : ℤ) < (3 : ℝ) ^ (-(n + 1)) :=
            zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 3) hgt
          rw [h4r, zpow_zero] at hgt'; linarith
      omega
  intro w hw
  set r := ‖w‖
  have hr : 0 < r := norm_pos_iff.mpr hw
  let f : ℝ → ℂ := fun θ => g₁ ((r : ℂ) * exp ((θ : ℂ) * I))
  have hf_cont : Continuous f :=
    hg₁.continuousOn.comp_continuous (by fun_prop) fun θ =>
      mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (exp_ne_zero _)
  have hf_per : ∀ θ : ℝ, f (θ + 2 * Real.pi) = f θ := fun θ => by
    simp only [f, show ((θ + 2 * Real.pi : ℝ) : ℂ) * I = (θ : ℂ) * I + 2 * ↑Real.pi * I by
      push_cast; ring, exp_add, exp_two_pi_mul_I, mul_one]
  have hf_four : ∀ n : ℤ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ * exp (-(n : ℂ) * (θ : ℂ) * I) = 0 := by
    intro n
    have h0 := hL n r hr
    unfold laurentInt at h0
    have hfac : ∀ θ : ℝ,
        g₁ ((r : ℂ) * exp ((θ : ℂ) * I)) * ((r : ℂ) * exp ((θ : ℂ) * I)) ^ (-n) =
          (r : ℂ) ^ (-n) * (f θ * exp (-(n : ℂ) * (θ : ℂ) * I)) := by
      intro θ; rw [mul_zpow, ← exp_int_mul]; simp only [f]; push_cast; ring
    simp_rw [hfac] at h0
    rw [intervalIntegral.integral_const_mul] at h0
    exact (mul_eq_zero.mp h0).resolve_left (zpow_ne_zero _ (ofReal_ne_zero.mpr hr.ne'))
  have h0 : g₁ w = 0 := by
    have harg := periodic_eq_zero_of_fourier_zero hf_cont hf_per hf_four (arg w)
    have hweq : (r : ℂ) * exp ((arg w : ℂ) * I) = w := norm_mul_exp_arg_mul_I w
    simpa [f, hweq] using harg
  exact sub_eq_zero.mp h0

/-- Arithmetic non-resonance of `(2, 3)`. -/
lemma nonres_first (m : ℕ) (n : ℤ) : (3 : ℂ) / (2 : ℂ) ^ (m + 1) ≠ (3 : ℂ) ^ n := by
  intro h
  have h1 : (3 : ℂ) = (3 : ℂ) ^ n * (2 : ℂ) ^ (m + 1) :=
    (div_eq_iff (pow_ne_zero _ two_ne_zero)).mp h
  rw [mul_comm] at h1
  rcases le_or_gt 0 n with hn | hn
  · lift n to ℕ using hn
    have hnat : 3 = 2 ^ (m + 1) * 3 ^ n := by exact_mod_cast h1
    have hmod := congrArg (· % 2) hnat
    rw [pow_succ', mul_assoc, Nat.mul_mod_right] at hmod
    omega
  · lift -n to ℕ using (by omega) with k hk
    have h2 : (3 : ℂ) * (3 : ℂ) ^ k = (2 : ℂ) ^ (m + 1) := by
      have : n = -(k : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast] at h1
      field_simp [pow_ne_zero k (by norm_num : (3 : ℂ) ≠ 0)] at h1
      linear_combination h1
    have hnat : 3 * 3 ^ k = 2 ^ (m + 1) := by exact_mod_cast h2
    have hodd : (3 * 3 ^ k) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.pow_mod]; norm_num
    have heven : 2 ^ (m + 1) % 2 = 0 := by rw [pow_succ']; exact Nat.mul_mod_right _ _
    omega

lemma nonres_second (m : ℕ) (n : ℤ) (hm : m ≠ 1) :
    (2 : ℂ) / (3 * (2 : ℂ) ^ m) ≠ (3 : ℂ) ^ n := by
  intro h
  have h1 : (2 : ℂ) = (2 : ℂ) ^ m * (3 : ℂ) ^ (n + 1) := by
    have h' := (div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero _ two_ne_zero))).mp h
    rw [zpow_add_one₀ (by norm_num : (3 : ℂ) ≠ 0)]
    linear_combination h'
  rcases lt_trichotomy (n + 1) 0 with hlt | h0 | hgt
  · lift -(n + 1) to ℕ using (by omega) with k hk
    have hk1 : 1 ≤ k := by omega
    have h2 : (2 : ℂ) * (3 : ℂ) ^ k = (2 : ℂ) ^ m := by
      have : n + 1 = -(k : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast] at h1
      field_simp [pow_ne_zero k (by norm_num : (3 : ℂ) ≠ 0)] at h1
      linear_combination h1
    have hnat : 2 * 3 ^ k = 2 ^ m := by exact_mod_cast h2
    have h3dvd : 3 ∣ 2 ^ m := by
      rw [← hnat, show k = (k - 1) + 1 by omega, pow_succ']
      exact ⟨2 * 3 ^ (k - 1), by ring⟩
    have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3dvd
    omega
  · rw [h0, zpow_zero, mul_one] at h1
    have hnat : 2 = 2 ^ m := by exact_mod_cast h1
    cases m with
    | zero => norm_num at hnat
    | succ m' =>
      cases m' with
      | zero => exact hm rfl
      | succ m'' =>
        have : 4 ≤ 2 ^ (m'' + 2) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (m'' + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
  · lift (n + 1) to ℕ using (by omega) with k hk
    have hk1 : 1 ≤ k := by omega
    have hnat : 2 = 2 ^ m * 3 ^ k := by exact_mod_cast h1
    have : 3 ∣ 2 := by
      rw [hnat, show k = (k - 1) + 1 by omega, pow_succ']
      exact ⟨2 ^ m * 3 ^ (k - 1), by ring⟩
    omega

/-- Parametric Cauchy coefficient `w ↦ (2πI)⁻¹ ∮_{|ζ|=ρ} H(ζ, w) / ζ^(m+1) dζ` is holomorphic on
`C \ {0}` and equals `(m!)⁻¹ * iteratedDeriv m (fun ζ => H(ζ, w)) 0`. -/
lemma cauchy_coeff_formula {g : ℂ → ℂ} {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (m : ℕ) :
    ((m.factorial : ℂ)⁻¹) * iteratedDeriv m g 0 =
      (2 * ↑Real.pi * I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap 0 ρ) θ * (g (circleMap 0 ρ θ) / (circleMap 0 ρ θ) ^ (m + 1)) := by
  have hci : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 ρ) 0 (ENNReal.ofReal ρ) :=
    by
      let r0 : NNReal := ⟨ρ, hρ.le⟩
      have hr0 : (0 : NNReal) < r0 := hρ
      have hdc : DiffContOnCl ℂ g (ball 0 (r0 : ℝ)) :=
        ⟨hg.mono (ball_subset_ball hρR.le),
         hg.continuousOn.mono (by change closure (ball 0 ρ) ⊆ _
                                  rw [closure_ball 0 hρ.ne']; exact closedBall_subset_ball hρR)⟩
      rw [ENNReal.ofReal_eq_coe_nnreal hρ.le]
      exact hdc.hasFPowerSeriesOnBall hr0
  have hit : (m.factorial : ℂ) * cauchyPowerSeries g 0 ρ m (fun _ => 1) = iteratedDeriv m g 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    simpa [Nat.cast_smul_eq_nsmul] using hci.factorial_smul (1 : ℂ) m
  rw [← hit, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)),
    one_mul, cauchyPowerSeries_apply, circleIntegral]
  simp only [sub_zero, smul_eq_mul]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ => by simp only [div_eq_mul_inv]; ring

lemma germ_scaling_along_axis2 {Ω : Set (ℂ × ℂ)} (hΩ : IsOpen Ω)
    (haxis : ∀ w : ℂ, w ≠ 0 → (0, w) ∈ Ω)
    {H : ℂ × ℂ → ℂ} (hH : DifferentiableOn ℂ H Ω)
    {κ : ℂ} (hscale : ∀ z ∈ Ω, ((2 : ℂ) * z.1, (3 : ℂ) * z.2) ∈ Ω →
      H (2 * z.1, 3 * z.2) = κ * H z)
    (_hcase : κ = 3 / 2 ∨ κ = 2 / 3) :
    (κ = 3 / 2 → ∀ w : ℂ, w ≠ 0 → ∀ᶠ z₁ in nhds (0 : ℂ), H (z₁, w) = 0) ∧
    (κ = 2 / 3 → ∃ c : ℂ, ∀ w : ℂ, w ≠ 0 →
      ∀ᶠ z₁ in nhds (0 : ℂ), H (z₁, w) = c * z₁ * w⁻¹) := by
  let coeff : ℕ → ℂ → ℂ := fun m w =>
    ((m.factorial : ℂ))⁻¹ * iteratedDeriv m (fun z₁ => H (z₁, w)) 0
  -- Cauchy integral representation of `coeff m` near any `w₀ ≠ 0`, yielding holomorphicity!
  have hcoeff_diff : ∀ m : ℕ, DifferentiableOn ℂ (coeff m) {w : ℂ | w ≠ 0} := by
    intro m w₀ hw₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ (0, w₀) (haxis w₀ hw₀)
    let ρ := r / 2
    have hρ : 0 < ρ := half_pos hr
    have hsub : ∀ w ∈ ball w₀ ρ, ∀ z₁ ∈ closedBall (0 : ℂ) ρ, (z₁, w) ∈ Ω := by
      intro w hw z₁ hz₁
      refine hball ?_
      rw [mem_ball, Prod.dist_eq]
      rw [mem_ball] at hw; rw [mem_closedBall] at hz₁
      exact max_lt (lt_of_le_of_lt hz₁ (half_lt_self hr)) (lt_trans hw (half_lt_self hr))
    have hcauchy : ∀ w ∈ ball w₀ ρ,
        coeff m w = (2 * ↑Real.pi * I)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            deriv (circleMap 0 ρ) θ * (H (circleMap 0 ρ θ, w) / (circleMap 0 ρ θ) ^ (m + 1)) := by
      intro w hw
      have hd : DifferentiableOn ℂ (fun z₁ => H (z₁, w)) (ball 0 (3 * r / 4)) := fun z₁ hz₁ => by
        have hmem : (z₁, w) ∈ Ω := hball <| by
          rw [mem_ball, Prod.dist_eq]
          exact max_lt (lt_trans hz₁ (by linarith)) (lt_trans hw (half_lt_self hr))
        exact ((hH _ hmem).differentiableAt (hΩ.mem_nhds hmem)).comp z₁
          (differentiableAt_id.prodMk (differentiableAt_const w)) |>.differentiableWithinAt
      exact cauchy_coeff_formula hρ (show ρ < 3 * r / 4 by dsimp [ρ]; linarith) hd m
    -- Differentiate under the integral sign in `w` at `w₀`
    let F : ℂ → ℝ → ℂ := fun w θ =>
      deriv (circleMap 0 ρ) θ * (H (circleMap 0 ρ θ, w) / (circleMap 0 ρ θ) ^ (m + 1))
    let F' : ℂ → ℝ → ℂ := fun w θ =>
      deriv (circleMap 0 ρ) θ *
        (deriv (fun u => H (circleMap 0 ρ θ, u)) w / (circleMap 0 ρ θ) ^ (m + 1))
    have hK : IsCompact (closedBall w₀ (ρ / 2) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) :=
      (isCompact_closedBall w₀ (ρ / 2)).prod isCompact_Icc
    have hd2_cont := holomorphic_c2_partial2_continuous hΩ hH
    have hF'_cont : ContinuousOn (Function.uncurry F')
        (closedBall w₀ (ρ / 2) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) := by
      rintro ⟨w, θ⟩ ⟨hw, _⟩
      have hmem : (circleMap 0 ρ θ, w) ∈ Ω :=
        hsub w (closedBall_subset_ball (half_lt_self hρ) hw) _
          (sphere_subset_closedBall (circleMap_mem_sphere 0 hρ.le θ))
      have hne : (circleMap 0 ρ θ) ^ (m + 1) ≠ 0 :=
        pow_ne_zero _ (circleMap_ne_center hρ.ne')
      have hc1 : Continuous (fun p : ℂ × ℝ => deriv (circleMap 0 ρ) p.2) := by
        simp only [deriv_circleMap]; fun_prop
      have hmap : Continuous (fun p : ℂ × ℝ => (circleMap 0 ρ p.2, p.1)) := by fun_prop
      have hc2 : ContinuousAt
          (fun p : ℂ × ℝ => deriv (fun u => H (circleMap 0 ρ p.2, u)) p.1) (w, θ) :=
        ContinuousAt.comp (f := fun p : ℂ × ℝ => (circleMap 0 ρ p.2, p.1))
          (g := fun q : ℂ × ℂ => deriv (fun u => H (q.1, u)) q.2)
          ((hd2_cont _ hmem).continuousAt (hΩ.mem_nhds hmem)) hmap.continuousAt
      have hc3 : ContinuousAt (fun p : ℂ × ℝ => (circleMap 0 ρ p.2) ^ (m + 1)) (w, θ) := by
        fun_prop
      exact (hc1.continuousAt.mul (hc2.div hc3 hne)).continuousWithinAt
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF'_cont
    have hint_d := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (ball_mem_nhds w₀ (half_pos hρ))
      (eventually_of_mem (ball_mem_nhds w₀ (half_pos hρ)) fun w hw => by
        have hc : Continuous (F w) := by
          have hdc0 : Continuous (fun t : ℝ => deriv (circleMap 0 ρ) t) :=
            ((continuous_circleMap 0 ρ).mul continuous_const).congr
              fun t => (deriv_circleMap 0 ρ t).symm
          refine Continuous.mul hdc0
            (Continuous.div ?_ (by fun_prop) fun _ => pow_ne_zero _ (circleMap_ne_center hρ.ne'))
          exact hH.continuousOn.comp_continuous (by fun_prop) fun θ =>
            hsub w (lt_trans hw (half_lt_self hρ)) _
              (sphere_subset_closedBall (circleMap_mem_sphere 0 hρ.le θ))
        exact hc.aestronglyMeasurable)
      ((show Continuous (F w₀) by
        have hdc0 : Continuous (fun t : ℝ => deriv (circleMap 0 ρ) t) :=
          ((continuous_circleMap 0 ρ).mul continuous_const).congr
            fun t => (deriv_circleMap 0 ρ t).symm
        refine Continuous.mul hdc0
          (Continuous.div ?_ (by fun_prop) fun _ => pow_ne_zero _ (circleMap_ne_center hρ.ne'))
        exact hH.continuousOn.comp_continuous (by fun_prop) fun θ =>
          hsub w₀ (mem_ball_self hρ) _
            (sphere_subset_closedBall (circleMap_mem_sphere 0 hρ.le θ)))
        |>.intervalIntegrable _ _)
      (by
        have hc : Continuous (F' w₀) :=
          (hF'_cont.comp (Continuous.prodMk_right w₀).continuousOn
            fun θ hθ => ⟨mem_closedBall_self (half_pos hρ).le, hθ⟩) |> fun hco => by
              -- Continuous globally via `2*pi`-periodicity of `circleMap`
              refine continuous_iff_continuousAt.mpr fun θ => ?_
              have hmem : (circleMap 0 ρ θ, w₀) ∈ Ω :=
                hsub w₀ (mem_ball_self hρ) _
                  (sphere_subset_closedBall (circleMap_mem_sphere 0 hρ.le θ))
              have hc1 : Continuous (fun t : ℝ => deriv (circleMap 0 ρ) t) := by
                simp only [deriv_circleMap]; fun_prop
              have hc2 : ContinuousAt
                  (fun t : ℝ => deriv (fun u => H (circleMap 0 ρ t, u)) w₀) θ :=
                ((hd2_cont _ hmem).continuousAt (hΩ.mem_nhds hmem)).comp
                  (f := fun t : ℝ => (circleMap 0 ρ t, w₀)) (by fun_prop)
              exact hc1.continuousAt.mul (hc2.div (by fun_prop)
                (pow_ne_zero _ (circleMap_ne_center hρ.ne')))
        exact hc.aestronglyMeasurable)
      (ae_of_all _ fun θ hθ w hw => hB (w, θ) ⟨ball_subset_closedBall hw,
        Ioc_subset_Icc_self ((uIoc_of_le Real.two_pi_pos.le).symm ▸ hθ)⟩)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => B) volume 0 (2 * Real.pi))
      (ae_of_all _ fun θ _ w hw => by
        have hmem : (circleMap 0 ρ θ, w) ∈ Ω :=
          hsub w (lt_trans hw (half_lt_self hρ)) _
            (sphere_subset_closedBall (circleMap_mem_sphere 0 hρ.le θ))
        have hdw : HasDerivAt (fun u => H (circleMap 0 ρ θ, u))
            (deriv (fun u => H (circleMap 0 ρ θ, u)) w) w :=
          (((hH _ hmem).differentiableAt (hΩ.mem_nhds hmem)).comp w
            (differentiableAt_const _ |>.prodMk differentiableAt_id)).hasDerivAt
        exact (hdw.div_const _).const_mul _)
    have hda1 : HasDerivAt (fun w => ∫ θ in (0 : ℝ)..(2 * Real.pi), F w θ)
        (∫ θ in (0 : ℝ)..(2 * Real.pi), F' w₀ θ) w₀ := hint_d.2
    have hda2 : DifferentiableAt ℂ (fun w => (2 * ↑Real.pi * I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F w θ) w₀ :=
      differentiableAt_const _ |>.mul hda1.differentiableAt
    exact (hda2.congr_of_eventuallyEq
      (eventually_of_mem (ball_mem_nhds w₀ hρ) fun w hw => hcauchy w hw))
      |>.differentiableWithinAt
  -- Scaling law `coeff m (3 * w) = (κ / 2^m) * coeff m w`
  have hcoeff_scale : ∀ (m : ℕ) (w : ℂ), w ≠ 0 →
      coeff m (3 * w) = (κ / (2 : ℂ) ^ m) * coeff m w := by
    intro m w hw
    have hev : (fun z₁ : ℂ => H (2 * z₁, 3 * w)) =ᶠ[nhds (0 : ℂ)]
        (fun z₁ : ℂ => κ * H (z₁, w)) := by
      have hc1 : Continuous (fun z₁ : ℂ => (z₁, w)) := by fun_prop
      have hc2 : Continuous (fun z₁ : ℂ => ((2 : ℂ) * z₁, (3 : ℂ) * w)) := by fun_prop
      have h1 : ∀ᶠ z₁ in nhds (0 : ℂ), (z₁, w) ∈ Ω :=
        (hc1.tendsto 0).eventually (by simpa using hΩ.mem_nhds (haxis w hw))
      have h2 : ∀ᶠ z₁ in nhds (0 : ℂ), ((2 : ℂ) * z₁, (3 : ℂ) * w) ∈ Ω :=
        (hc2.tendsto 0).eventually (by
          simpa using hΩ.mem_nhds (haxis (3 * w) (mul_ne_zero (by norm_num) hw)))
      filter_upwards [h1, h2] with z₁ hz1 hz2 using hscale (z₁, w) hz1 hz2
    have hit1 : iteratedDeriv m (fun z₁ : ℂ => H (2 * z₁, 3 * w)) 0 =
        (2 : ℂ) ^ m * iteratedDeriv m (fun z₁ : ℂ => H (z₁, 3 * w)) 0 := by
      have haux : ∀ (k : ℕ) (g : ℂ → ℂ), (∀ x, AnalyticAt ℂ g ((2 : ℂ) * x) → True) →
          AnalyticAt ℂ g 0 →
          iteratedDeriv k (fun u : ℂ => g (2 * u)) 0 = (2 : ℂ) ^ k * iteratedDeriv k g 0 := by
        intro k
        induction k with
        | zero => intro g _ _; simp
        | succ j ih =>
          intro g _ hg
          have hdev : deriv (fun u : ℂ => g (2 * u)) =ᶠ[nhds (0 : ℂ)]
              fun u => (2 : ℂ) * deriv g (2 * u) := by
            filter_upwards [((continuous_const_mul (2 : ℂ)).tendsto 0).eventually
              (by simpa using hg.eventually_analyticAt)] with u hu
            exact ((hu.differentiableAt.hasDerivAt.comp u
              ((hasDerivAt_id u).const_mul (2 : ℂ))).congr_deriv (by ring)).deriv
          rw [iteratedDeriv_succ', hdev.iteratedDeriv_eq,
            iteratedDeriv_const_mul (2 : ℂ) (f := fun u : ℂ => deriv g (2 * u))
              ((AnalyticAt.comp (g := deriv g) (by simpa using hg.deriv)
                (analyticAt_const.mul analyticAt_id)).contDiffAt.of_le le_top),
            ih (deriv g) (fun _ _ => trivial) hg.deriv, ← iteratedDeriv_succ', pow_succ']
          ring
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ (0, 3 * w)
        (haxis (3 * w) (mul_ne_zero (by norm_num) hw))
      have hd : DifferentiableOn ℂ (fun z₁ => H (z₁, 3 * w)) (ball 0 r) := fun z₁ hz₁ => by
        have hm : (z₁, 3 * w) ∈ Ω := hball (by rw [mem_ball, Prod.dist_eq]; simpa using hz₁)
        exact ((hH _ hm).differentiableAt (hΩ.mem_nhds hm)).comp z₁
          (differentiableAt_id.prodMk (differentiableAt_const _)) |>.differentiableWithinAt
      exact haux m _ (fun _ _ => trivial) (hd.analyticAt (ball_mem_nhds 0 hr))
    have hit2 : iteratedDeriv m (fun z₁ : ℂ => κ * H (z₁, w)) 0 =
        κ * iteratedDeriv m (fun z₁ : ℂ => H (z₁, w)) 0 := by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ (0, w) (haxis w hw)
      have hd : DifferentiableOn ℂ (fun z₁ => H (z₁, w)) (ball 0 r) := fun z₁ hz₁ => by
        have hm : (z₁, w) ∈ Ω := hball (by rw [mem_ball, Prod.dist_eq]; simpa using hz₁)
        exact ((hH _ hm).differentiableAt (hΩ.mem_nhds hm)).comp z₁
          (differentiableAt_id.prodMk (differentiableAt_const w)) |>.differentiableWithinAt
      exact iteratedDeriv_const_mul κ (f := fun z₁ => H (z₁, w))
        ((hd.analyticAt (ball_mem_nhds 0 hr)).contDiffAt.of_le le_top)
    have heq : (2 : ℂ) ^ m * iteratedDeriv m (fun z₁ => H (z₁, 3 * w)) 0 =
        κ * iteratedDeriv m (fun z₁ => H (z₁, w)) 0 := by
      rw [← hit1, ← hit2]; exact Filter.EventuallyEq.iteratedDeriv_eq m hev
    dsimp [coeff]
    have h2ne : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
    have heq' : iteratedDeriv m (fun z₁ => H (z₁, 3 * w)) 0 =
        (κ / (2 : ℂ) ^ m) * iteratedDeriv m (fun z₁ => H (z₁, w)) 0 := by
      field_simp [h2ne]; linear_combination heq
    rw [heq']; ring
  -- Reconstruct `H (z₁, w)` from `coeff m w` via `HasFPowerSeriesAt`
  have hseries : ∀ w : ℂ, w ≠ 0 →
      (∀ m : ℕ, coeff m w = 0) → ∀ᶠ z₁ in nhds (0 : ℂ), H (z₁, w) = 0 := by
    intro w hw hall
    have han : AnalyticAt ℂ (fun z₁ => H (z₁, w)) 0 := by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ (0, w) (haxis w hw)
      have hd : DifferentiableOn ℂ (fun z₁ => H (z₁, w)) (ball 0 r) := fun z₁ hz₁ => by
        have hm : (z₁, w) ∈ Ω := hball (by rw [mem_ball, Prod.dist_eq]; simpa using hz₁)
        exact ((hH _ hm).differentiableAt (hΩ.mem_nhds hm)).comp z₁
          (differentiableAt_id.prodMk (differentiableAt_const w)) |>.differentiableWithinAt
      exact hd.analyticAt (ball_mem_nhds 0 hr)
    obtain ⟨p, r_p, hp⟩ := han
    refine hp.hasFPowerSeriesAt.eventually_hasSum.mono fun z₁ hsum => ?_
    have hterm : ∀ m : ℕ, p m (fun _ => z₁) = 0 := fun m => by
      have heq : iteratedDeriv m (fun z₁ => H (z₁, w)) 0 =
          (m.factorial : ℂ) * p m (fun _ => 1) := by
        rw [iteratedDeriv_eq_iteratedFDeriv]
        simpa [Nat.cast_smul_eq_nsmul] using (hp.factorial_smul (1 : ℂ) m).symm
      have hc0 := hall m
      dsimp [coeff] at hc0
      have hit0 : iteratedDeriv m (fun z₁ => H (z₁, w)) 0 = 0 :=
        (mul_eq_zero.mp hc0).resolve_left
          (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
      rw [hit0] at heq
      have hp1 : p m (fun _ => 1) = 0 :=
        (mul_eq_zero.mp heq.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      have hhom : p m (fun _ => z₁) = z₁ ^ m * p m (fun _ => 1) := by
        rw [show (fun _ : Fin m => z₁) = fun i => z₁ • (1 : ℂ) by simp,
          (p m).map_smul_univ (fun _ => z₁) (fun _ => (1 : ℂ))]
        simp
      rw [hhom, hp1, mul_zero]
    simp_rw [hterm] at hsum
    simpa using hsum.unique hasSum_zero
  refine ⟨fun hκ => ?_, fun hκ => ?_⟩
  · have hcm : ∀ m : ℕ, ∀ w : ℂ, w ≠ 0 → coeff m w = 0 := fun m =>
      laurent_eq_zero_of_scale (hcoeff_diff m)
        (fun w hw => by
          rw [hcoeff_scale m w hw, hκ, show (3 / 2 : ℂ) / (2 : ℂ) ^ m = 3 / (2 : ℂ) ^ (m + 1) by
            rw [pow_succ]; ring])
        (nonres_first m)
    exact fun w hw => hseries w hw fun m => hcm m w hw
  · have hcm : ∀ m : ℕ, m ≠ 1 → ∀ w : ℂ, w ≠ 0 → coeff m w = 0 := fun m hm =>
      laurent_eq_zero_of_scale (hcoeff_diff m)
        (fun w hw => by
          rw [hcoeff_scale m w hw, hκ, show (2 / 3 : ℂ) / (2 : ℂ) ^ m = 2 / (3 * (2 : ℂ) ^ m) by
            ring])
        (nonres_second m · hm)
    obtain ⟨c, hc1⟩ := laurent_eq_inv_of_scale (hcoeff_diff 1) (fun w hw => by
      rw [hcoeff_scale 1 w hw, hκ]; norm_num)
    refine ⟨c, fun w hw => ?_⟩
    -- Apply series vanishing to `z₁ ↦ H (z₁, w) - c * z₁ * w⁻¹`
    have han : AnalyticAt ℂ (fun z₁ : ℂ => H (z₁, w) - c * z₁ * w⁻¹) 0 := by
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ (0, w) (haxis w hw)
      have hd : DifferentiableOn ℂ (fun z₁ => H (z₁, w)) (ball 0 r) := fun z₁ hz₁ => by
        have hm : (z₁, w) ∈ Ω := hball (by rw [mem_ball, Prod.dist_eq]; simpa using hz₁)
        exact ((hH _ hm).differentiableAt (hΩ.mem_nhds hm)).comp z₁
          (differentiableAt_id.prodMk (differentiableAt_const w)) |>.differentiableWithinAt
      exact (hd.analyticAt (ball_mem_nhds 0 hr)).sub
        ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)
    obtain ⟨p, r_p, hp⟩ := han
    refine hp.hasFPowerSeriesAt.eventually_hasSum.mono fun z₁ hsum => ?_
    have hlin_iter : ∀ m : ℕ, iteratedDeriv m (fun u : ℂ => (c * w⁻¹) * u) 0 =
        if m = 1 then c * w⁻¹ else 0 := by
      intro m
      change iteratedDeriv m (fun u : ℂ => (c * w⁻¹) * id u) 0 = _
      rw [iteratedDeriv_const_mul (c * w⁻¹) (f := id) contDiffAt_id]
      cases m with
      | zero => simp
      | succ k =>
        cases k with
        | zero => simp [iteratedDeriv_succ]
        | succ l =>
          rw [iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ => (1 : ℂ) from
            funext fun _ => deriv_id _, iteratedDeriv_const]
          simp
    have hterm : ∀ m : ℕ, p m (fun _ => z₁) = 0 := fun m => by
      have heq : iteratedDeriv m (fun u : ℂ => H (u, w) - c * u * w⁻¹) 0 =
          (m.factorial : ℂ) * p m (fun _ => 1) := by
        rw [iteratedDeriv_eq_iteratedFDeriv]
        simpa [Nat.cast_smul_eq_nsmul] using (hp.factorial_smul (1 : ℂ) m).symm
      have hsub_it : iteratedDeriv m (fun u : ℂ => H (u, w) - c * u * w⁻¹) 0 =
          iteratedDeriv m (fun u : ℂ => H (u, w)) 0 -
            iteratedDeriv m (fun u : ℂ => (c * w⁻¹) * u) 0 := by
        have hlin_eq : (fun u : ℂ => H (u, w) - c * u * w⁻¹) =
            (fun u : ℂ => H (u, w) - (c * w⁻¹) * u) := funext fun u => by ring
        rw [hlin_eq]
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ (0, w) (haxis w hw)
        have hd : DifferentiableOn ℂ (fun z₁ => H (z₁, w)) (ball 0 r) := fun z₁ hz₁ => by
          have hm : (z₁, w) ∈ Ω := hball (by rw [mem_ball, Prod.dist_eq]; simpa using hz₁)
          exact ((hH _ hm).differentiableAt (hΩ.mem_nhds hm)).comp z₁
            (differentiableAt_id.prodMk (differentiableAt_const w)) |>.differentiableWithinAt
        have hcH : ContDiffAt ℂ m (fun u => H (u, w)) 0 :=
          (hd.analyticAt (ball_mem_nhds 0 hr)).contDiffAt.of_le le_top
        have hcL : ContDiffAt ℂ m (fun u : ℂ => (c * w⁻¹) * u) 0 := by fun_prop
        exact iteratedDeriv_sub hcH hcL
      have hit0 : iteratedDeriv m (fun u : ℂ => H (u, w) - c * u * w⁻¹) 0 = 0 := by
        rw [hsub_it, hlin_iter m]
        by_cases hm1 : m = 1
        · subst hm1
          have h1c := hc1 w hw; dsimp [coeff] at h1c
          simp only [Nat.cast_one, inv_one, one_mul] at h1c
          simp [h1c]
        · have := hcm m hm1 w hw; dsimp [coeff] at this
          have h0 := (mul_eq_zero.mp this).resolve_left
            (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
          simp [hm1, h0]
      rw [hit0] at heq
      have hp1 : p m (fun _ => 1) = 0 :=
        (mul_eq_zero.mp heq.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
      have hhom : p m (fun _ => z₁) = z₁ ^ m * p m (fun _ => 1) := by
        rw [show (fun _ : Fin m => z₁) = fun i => z₁ • (1 : ℂ) by simp,
          (p m).map_smul_univ (fun _ => z₁) (fun _ => (1 : ℂ))]
        simp
      rw [hhom, hp1, mul_zero]
    simp_rw [hterm] at hsum
    exact sub_eq_zero.mp (by simpa using hsum.unique hasSum_zero)

/-! ### Section 2: The non-resonant primary Hopf surface `HopfM` and its real 2-torus `hopfA` -/

abbrev WType : Type := {z : ℂ × ℂ // z ≠ 0}

noncomputable def gRaw (k : ℤ) (z : ℂ × ℂ) : ℂ × ℂ :=
  ((2 : ℂ) ^ k * z.1, (3 : ℂ) ^ k * z.2)

lemma gRaw_zero (z : ℂ × ℂ) : gRaw 0 z = z := by simp [gRaw]

lemma gRaw_add (k l : ℤ) (z : ℂ × ℂ) : gRaw (k + l) z = gRaw k (gRaw l z) := by
  simp [gRaw, zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (3 : ℂ) ≠ 0),
    mul_assoc]

lemma gRaw_ne_zero (k : ℤ) {z : ℂ × ℂ} (hz : z ≠ 0) : gRaw k z ≠ 0 := by
  intro h
  have h1 := (mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left
    (zpow_ne_zero k (by norm_num : (2 : ℂ) ≠ 0))
  have h2 := (mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left
    (zpow_ne_zero k (by norm_num : (3 : ℂ) ≠ 0))
  exact hz (Prod.ext h1 h2)

noncomputable def gAct (k : ℤ) (z : WType) : WType :=
  ⟨gRaw k z.1, gRaw_ne_zero k z.2⟩

lemma continuous_gRaw (k : ℤ) : Continuous (gRaw k) := by unfold gRaw; fun_prop

lemma continuous_gAct (k : ℤ) : Continuous (gAct k) :=
  (continuous_gRaw k).comp continuous_subtype_val |>.subtype_mk _

lemma differentiable_gRaw (k : ℤ) : Differentiable ℂ (gRaw k) := fun _ =>
  ((differentiableAt_fst.const_mul _).prodMk (differentiableAt_snd.const_mul _))

lemma norm_gRaw_ge_pos {k : ℤ} (hk : 1 ≤ k) (z : ℂ × ℂ) :
    (2 : ℝ) ^ k * ‖z‖ ≤ ‖gRaw k z‖ := by
  have h23 : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k := by
    lift k to ℕ using (by omega)
    exact_mod_cast Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) k
  simp only [gRaw, Prod.norm_def, norm_mul, norm_zpow, Complex.norm_ofNat]
  rw [mul_max_of_nonneg _ _ (by positivity)]
  exact max_le_max le_rfl (mul_le_mul_of_nonneg_right h23 (norm_nonneg z.2))

lemma norm_gRaw_le_pos {k : ℤ} (hk : 1 ≤ k) (z : ℂ × ℂ) :
    ‖gRaw k z‖ ≤ (3 : ℝ) ^ k * ‖z‖ := by
  have h23 : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ k := by
    lift k to ℕ using (by omega)
    exact_mod_cast Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) k
  simp only [gRaw, Prod.norm_def, norm_mul, norm_zpow, Complex.norm_ofNat]
  rw [mul_max_of_nonneg _ _ (by positivity)]
  exact max_le_max (mul_le_mul_of_nonneg_right h23 (norm_nonneg z.1)) le_rfl

/-- Canonical chart radius `‖z‖ / 5` on `C^2 \ {0}`: stays in `C^2 \ {0}` and separates orbits. -/
noncomputable def wRad (z : WType) : ℝ := ‖z.1‖ / 5

lemma wRad_pos (z : WType) : 0 < wRad z :=
  div_pos (norm_pos_iff.mpr z.2) (by norm_num)

lemma ball_wRad_ne_zero (z : WType) {u : ℂ × ℂ} (hu : u ∈ ball z.1 (wRad z)) : u ≠ 0 := by
  intro h0; subst h0
  have : ‖z.1‖ < ‖z.1‖ / 5 := by simpa [wRad, dist_comm] using mem_ball_iff_norm.mp hu
  linarith [norm_pos_iff.mpr z.2]

lemma gRaw_disjoint_ball_wRad (z : WType) {u v : ℂ × ℂ}
    (hu : u ∈ ball z.1 (wRad z)) (hv : v ∈ ball z.1 (wRad z)) {k : ℤ}
    (heq : gRaw k u = v) : k = 0 := by
  have hn : 0 < ‖z.1‖ := norm_pos_iff.mpr z.2
  have hu_lo : (4 / 5) * ‖z.1‖ < ‖u‖ := by
    have := norm_sub_norm_le z.1 u
    have h1 : ‖u - z.1‖ < ‖z.1‖ / 5 := mem_ball_iff_norm.mp hu
    rw [norm_sub_rev] at h1; linarith
  have hu_hi : ‖u‖ < (6 / 5) * ‖z.1‖ := by
    have := norm_sub_norm_le u z.1
    have h1 : ‖u - z.1‖ < ‖z.1‖ / 5 := mem_ball_iff_norm.mp hu; linarith
  have hv_lo : (4 / 5) * ‖z.1‖ < ‖v‖ := by
    have := norm_sub_norm_le z.1 v
    have h1 : ‖v - z.1‖ < ‖z.1‖ / 5 := mem_ball_iff_norm.mp hv
    rw [norm_sub_rev] at h1; linarith
  have hv_hi : ‖v‖ < (6 / 5) * ‖z.1‖ := by
    have := norm_sub_norm_le v z.1
    have h1 : ‖v - z.1‖ < ‖z.1‖ / 5 := mem_ball_iff_norm.mp hv; linarith
  by_contra hk0
  rcases lt_or_gt_of_ne hk0 with hlt | hgt
  · have h1 : 1 ≤ -k := by omega
    have heq' : gRaw (-k) v = u := by rw [← heq, ← gRaw_add, neg_add_cancel, gRaw_zero]
    have hge := norm_gRaw_ge_pos h1 v
    rw [heq'] at hge
    have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ (-k) := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
    nlinarith
  · have h1 : 1 ≤ k := by omega
    have hge := norm_gRaw_ge_pos h1 u
    rw [heq] at hge
    have h2k : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
      simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
    nlinarith

def hopfSetoid : Setoid WType where
  r u v := ∃ k : ℤ, gAct k u = v
  iseqv :=
    ⟨fun u => ⟨0, Subtype.ext (gRaw_zero u.1)⟩,
     fun ⟨k, hk⟩ => ⟨-k, Subtype.ext (by rw [← hk]; change gRaw (-k) (gRaw k _) = _
                                         rw [← gRaw_add, neg_add_cancel, gRaw_zero])⟩,
     fun ⟨k, hk⟩ ⟨l, hl⟩ => ⟨l + k, Subtype.ext (by
       rw [← hl, ← hk]; exact gRaw_add l k _)⟩⟩

abbrev HopfM : Type := Quotient hopfSetoid

def hopfPi (z : WType) : HopfM := Quotient.mk hopfSetoid z

lemma hopfPi_surjective : Function.Surjective hopfPi := Quotient.mk_surjective

lemma hopfPi_eq_iff {u v : WType} : hopfPi u = hopfPi v ↔ ∃ k : ℤ, gRaw k u.1 = v.1 := by
  change Quotient.mk hopfSetoid u = Quotient.mk hopfSetoid v ↔ _
  rw [Quotient.eq]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, congrArg Subtype.val hk⟩, fun ⟨k, hk⟩ => ⟨k, Subtype.ext hk⟩⟩

lemma hopfPi_gAct (k : ℤ) (z : WType) : hopfPi (gAct k z) = hopfPi z :=
  hopfPi_eq_iff.mpr ⟨-k, by change gRaw (-k) (gRaw k z.1) = z.1
                            rw [← gRaw_add, neg_add_cancel, gRaw_zero]⟩

lemma isOpenMap_hopfPi : IsOpenMap hopfPi := by
  intro U hU
  change IsOpen (hopfPi ⁻¹' (hopfPi '' U))
  have hpre : hopfPi ⁻¹' (hopfPi '' U) = ⋃ k : ℤ, gAct k ⁻¹' U := by
    ext z; simp only [mem_preimage, mem_image, mem_iUnion, hopfPi_eq_iff]
    refine ⟨fun ⟨w, hw, k, hk⟩ => ⟨-k, ?_⟩, fun ⟨k, hk⟩ => ⟨gAct k z, hk, -k, ?_⟩⟩
    · have : gAct (-k) z = w := Subtype.ext (by
        change gRaw (-k) z.1 = w.1; rw [← hk]
        rw [← gRaw_add, neg_add_cancel, gRaw_zero])
      rwa [this]
    · change gRaw (-k) (gRaw k z.1) = z.1; rw [← gRaw_add, neg_add_cancel, gRaw_zero]
  rw [hpre]
  exact isOpen_iUnion fun k => hU.preimage (continuous_gAct k)

instance instConnectedHopfM : ConnectedSpace HopfM := by
  have : ConnectedSpace WType := isConnected_iff_connectedSpace.mp isConnected_punctC2
  exact connectedSpace_iff_univ.mpr
    (hopfPi_surjective.range_eq ▸ isConnected_range (continuous_quot_mk (r := hopfSetoid.r)))

instance instSecondCountableHopfM : SecondCountableTopology HopfM := by
  obtain ⟨B, hBc, hBne, hBbas⟩ := TopologicalSpace.exists_countable_basis WType
  exact TopologicalSpace.IsTopologicalBasis.secondCountableTopology (b := Set.image hopfPi '' B)
    (by
      refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
        (by rintro _ ⟨U, hUB, rfl⟩; exact isOpenMap_hopfPi U (hBbas.isOpen hUB))
        (fun p V hp hVo => ?_)
      obtain ⟨z, rfl⟩ := hopfPi_surjective p
      obtain ⟨U, hUB, hzU, hUV⟩ := hBbas.exists_subset_of_mem_open hp (hVo.preimage continuous_quot_mk)
      exact ⟨hopfPi '' U, ⟨U, hUB, rfl⟩, ⟨z, hzU, rfl⟩, Set.image_subset_iff.mpr hUV⟩)
    (hBc.image _)

instance instT2HopfM : T2Space HopfM := by
  refine ⟨fun p₁ p₂ hne => ?_⟩
  obtain ⟨z₁, rfl⟩ := hopfPi_surjective p₁
  obtain ⟨z₂, rfl⟩ := hopfPi_surjective p₂
  have hn1 : 0 < ‖z₁.1‖ := norm_pos_iff.mpr z₁.2
  have hn2 : 0 < ‖z₂.1‖ := norm_pos_iff.mpr z₂.2
  -- Only finitely many `k : ℤ` satisfy `(1/2) ‖z₂‖ ≤ ‖gRaw k z₁‖ ≤ 2 ‖z₂‖`
  have hfin_k : {k : ℤ | (1 ≤ k → (2 : ℝ) ^ k ≤ 4 * ‖z₂.1‖ / ‖z₁.1‖) ∧
      (1 ≤ -k → (2 : ℝ) ^ (-k) ≤ 4 * ‖z₁.1‖ / ‖z₂.1‖)}.Finite := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max (4 * ‖z₂.1‖ / ‖z₁.1‖) (4 * ‖z₁.1‖ / ‖z₂.1‖))
    refine (finite_Icc (-(N : ℤ)) (N : ℤ)).subset fun k ⟨hk1, hk2⟩ => ⟨?_, ?_⟩
    · by_contra hlt; push Not at hlt
      have hle := hk2 (by omega)
      have h1 : (N : ℝ) < (2 : ℝ) ^ (-k) := by
        have hm : N < (-k).toNat := by omega
        calc (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
          _ ≤ (2 : ℝ) ^ (-k).toNat := pow_le_pow_right₀ (by norm_num) hm.le
          _ = (2 : ℝ) ^ (-k) := by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      linarith [le_max_right (4 * ‖z₂.1‖ / ‖z₁.1‖) (4 * ‖z₁.1‖ / ‖z₂.1‖)]
    · by_contra hgt; push Not at hgt
      have hle := hk1 (by omega)
      have h1 : (N : ℝ) < (2 : ℝ) ^ k := by
        have hm : N < k.toNat := by omega
        calc (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
          _ ≤ (2 : ℝ) ^ k.toNat := pow_le_pow_right₀ (by norm_num) hm.le
          _ = (2 : ℝ) ^ k := by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
      linarith [le_max_left (4 * ‖z₂.1‖ / ‖z₁.1‖) (4 * ‖z₁.1‖ / ‖z₂.1‖)]
  -- For each `k` in `hfin_k`, `gRaw k z₁ ≠ z₂`, so choose separating radius
  have hsep : ∃ δ : ℝ, 0 < δ ∧ δ ≤ min (‖z₁.1‖ / 2) (‖z₂.1‖ / 2) ∧
      ∀ k ∈ hfin_k.toFinset, (3 : ℝ) ^ |k| * δ + δ ≤ dist (gRaw k z₁.1) z₂.1 := by
    have hpos : ∀ k ∈ hfin_k.toFinset, 0 < dist (gRaw k z₁.1) z₂.1 / ((3 : ℝ) ^ |k| + 1) := by
      intro k _
      refine div_pos (dist_pos.mpr fun heq => hne (hopfPi_eq_iff.mpr ⟨k, heq⟩)) (by positivity)
    set δ₀ : ℝ := min (‖z₁.1‖ / 2) (‖z₂.1‖ / 2)
    have hδ₀ : 0 < δ₀ := by positivity
    by_cases hemp : hfin_k.toFinset = ∅
    · exact ⟨δ₀, hδ₀, le_rfl, fun k hk => False.elim (Finset.notMem_empty k (hemp ▸ hk))⟩
    · obtain ⟨k₀, hk₀, hmin⟩ := Finset.exists_min_image hfin_k.toFinset
        (fun k => dist (gRaw k z₁.1) z₂.1 / ((3 : ℝ) ^ |k| + 1))
        (Finset.nonempty_iff_ne_empty.mpr hemp)
      set δ := min δ₀ (dist (gRaw k₀ z₁.1) z₂.1 / ((3 : ℝ) ^ |k₀| + 1))
      refine ⟨δ, lt_min hδ₀ (hpos k₀ hk₀), min_le_left _ _, fun k hk => ?_⟩
      have hle : δ ≤ dist (gRaw k z₁.1) z₂.1 / ((3 : ℝ) ^ |k| + 1) :=
        le_trans (min_le_right _ _) (hmin k hk)
      have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < (3 : ℝ) ^ |k| + 1)).mp hle
      linarith
  obtain ⟨δ, hδ, hδ_le, hδ_sep⟩ := hsep
  let U₁ : Set WType := Subtype.val ⁻¹' ball z₁.1 δ
  let U₂ : Set WType := Subtype.val ⁻¹' ball z₂.1 δ
  refine ⟨hopfPi '' U₁, hopfPi '' U₂,
    isOpenMap_hopfPi _ (isOpen_ball.preimage continuous_subtype_val),
    isOpenMap_hopfPi _ (isOpen_ball.preimage continuous_subtype_val),
    ⟨z₁, mem_ball_self hδ, rfl⟩, ⟨z₂, mem_ball_self hδ, rfl⟩,
    Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
  obtain ⟨k, hk⟩ := hopfPi_eq_iff.mp heq.symm
  have h1 : δ ≤ ‖z₁.1‖ / 2 := le_trans hδ_le (min_le_left _ _)
  have h2 : δ ≤ ‖z₂.1‖ / 2 := le_trans hδ_le (min_le_right _ _)
  have hu₁_lo : ‖z₁.1‖ / 2 < ‖u₁.1‖ := by
    have := norm_sub_norm_le z₁.1 u₁.1
    have hd : ‖u₁.1 - z₁.1‖ < δ := mem_ball_iff_norm.mp hu₁
    rw [norm_sub_rev] at hd; linarith
  have hu₁_hi : ‖u₁.1‖ < 2 * ‖z₁.1‖ := by
    have := norm_sub_norm_le u₁.1 z₁.1
    have hd : ‖u₁.1 - z₁.1‖ < δ := mem_ball_iff_norm.mp hu₁; linarith
  have hu₂_lo : ‖z₂.1‖ / 2 < ‖u₂.1‖ := by
    have := norm_sub_norm_le z₂.1 u₂.1
    have hd : ‖u₂.1 - z₂.1‖ < δ := mem_ball_iff_norm.mp hu₂
    rw [norm_sub_rev] at hd; linarith
  have hu₂_hi : ‖u₂.1‖ < 2 * ‖z₂.1‖ := by
    have := norm_sub_norm_le u₂.1 z₂.1
    have hd : ‖u₂.1 - z₂.1‖ < δ := mem_ball_iff_norm.mp hu₂; linarith
  have hk_in : k ∈ hfin_k.toFinset := by
    refine hfin_k.mem_toFinset.mpr ⟨fun hkp => ?_, fun hkn => ?_⟩
    · have hge := norm_gRaw_ge_pos hkp u₁.1
      rw [hk] at hge
      rw [le_div_iff₀ hn1]
      have : (2 : ℝ) ^ k * (‖z₁.1‖ / 2) ≤ (2 : ℝ) ^ k * ‖u₁.1‖ :=
        mul_le_mul_of_nonneg_left hu₁_lo.le (by positivity)
      linarith
    · have heq' : gRaw (-k) u₂.1 = u₁.1 := by
        rw [← hk, ← gRaw_add, neg_add_cancel, gRaw_zero]
      have hge := norm_gRaw_ge_pos hkn u₂.1
      rw [heq'] at hge
      rw [le_div_iff₀ hn2]
      have : (2 : ℝ) ^ (-k) * (‖z₂.1‖ / 2) ≤ (2 : ℝ) ^ (-k) * ‖u₂.1‖ :=
        mul_le_mul_of_nonneg_left hu₂_lo.le (by positivity)
      linarith
  have hlip : dist (gRaw k u₁.1) (gRaw k z₁.1) < (3 : ℝ) ^ |k| * δ := by
    have hsub_g : gRaw k u₁.1 - gRaw k z₁.1 = gRaw k (u₁.1 - z₁.1) := by
      simp [gRaw, mul_sub]
    rw [dist_eq_norm, hsub_g]
    have h3 : (2 : ℝ) ^ k ≤ (3 : ℝ) ^ |k| := by
      calc (2 : ℝ) ^ k ≤ (2 : ℝ) ^ |k| := zpow_le_zpow_right₀ (by norm_num) (le_abs_self k)
        _ ≤ (3 : ℝ) ^ |k| := by
          lift |k| to ℕ using abs_nonneg k with m
          exact_mod_cast Nat.pow_le_pow_left (by norm_num : 2 ≤ 3) m
    have h3' : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ |k| :=
      zpow_le_zpow_right₀ (by norm_num) (le_abs_self k)
    have hgn : ‖gRaw k (u₁.1 - z₁.1)‖ ≤ (3 : ℝ) ^ |k| * ‖u₁.1 - z₁.1‖ := by
      simp only [gRaw, Prod.norm_def, norm_mul, norm_zpow, Complex.norm_ofNat]
      rw [mul_max_of_nonneg _ _ (by positivity)]
      exact max_le_max (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h3' (norm_nonneg _))
    exact lt_of_le_of_lt hgn (mul_lt_mul_of_pos_left (mem_ball_iff_norm.mp hu₁) (by positivity))
  have htri : dist (gRaw k z₁.1) z₂.1 ≤
      dist (gRaw k u₁.1) (gRaw k z₁.1) + dist u₂.1 z₂.1 := by
    rw [hk, dist_comm u₂.1 (gRaw k z₁.1)]; exact dist_triangle _ _ _
  have hd2 : dist u₂.1 z₂.1 < δ := mem_ball.mp hu₂
  linarith [hδ_sep k hk_in]

/-- Local holomorphic chart on `HopfM` inverting `hopfPi` on `ball z.1 (wRad z)`. -/
noncomputable def wBallSet (z : WType) : Set WType :=
  Subtype.val ⁻¹' ball z.1 (wRad z)

lemma isOpen_wBallSet (z : WType) : IsOpen (wBallSet z) :=
  isOpen_ball.preimage continuous_subtype_val

lemma injOn_hopfPi_wBallSet (z : WType) : InjOn hopfPi (wBallSet z) := by
  intro u hu v hv heq
  obtain ⟨k, hk⟩ := hopfPi_eq_iff.mp heq
  have hk0 := gRaw_disjoint_ball_wRad z hu hv hk
  subst hk0; simp only [gRaw_zero] at hk; exact Subtype.ext hk

noncomputable def hopfChartInv (z : WType) (u : ℂ × ℂ) : HopfM :=
  if hu : u ≠ 0 then hopfPi ⟨u, hu⟩ else hopfPi z

lemma hopfChartInv_eq (z : WType) {u : ℂ × ℂ} (hu : u ∈ ball z.1 (wRad z)) :
    hopfChartInv z u = hopfPi ⟨u, ball_wRad_ne_zero z hu⟩ :=
  dif_pos (ball_wRad_ne_zero z hu)

open Classical in
noncomputable def hopfChartFun (z : WType) (p : HopfM) : ℂ × ℂ :=
  if hp : p ∈ hopfPi '' wBallSet z then (Classical.choose hp).1 else z.1

lemma hopfChartFun_apply (z : WType) {u : WType} (hu : u ∈ wBallSet z) :
    hopfChartFun z (hopfPi u) = u.1 := by
  have hp : hopfPi u ∈ hopfPi '' wBallSet z := ⟨u, hu, rfl⟩
  rw [hopfChartFun, dif_pos hp]
  exact congrArg Subtype.val (injOn_hopfPi_wBallSet z (Classical.choose_spec hp).1 hu
    (Classical.choose_spec hp).2)

noncomputable def hopfChart (z : WType) : OpenPartialHomeomorph HopfM (ℂ × ℂ) where
  toFun := hopfChartFun z
  invFun := hopfChartInv z
  source := hopfPi '' wBallSet z
  target := ball z.1 (wRad z)
  map_source' := by
    rintro _ ⟨u, hu, rfl⟩; rw [hopfChartFun_apply z hu]; exact hu
  map_target' u hu := by
    rw [hopfChartInv_eq z hu]; exact ⟨⟨u, ball_wRad_ne_zero z hu⟩, hu, rfl⟩
  left_inv' := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hopfChartFun_apply z hu, hopfChartInv_eq z hu]
  right_inv' u hu := by
    rw [hopfChartInv_eq z hu]
    exact hopfChartFun_apply z (u := ⟨u, ball_wRad_ne_zero z hu⟩) hu
  open_source := isOpenMap_hopfPi _ (isOpen_wBallSet z)
  open_target := isOpen_ball
  continuousOn_toFun := by
    rw [continuousOn_open_iff (isOpenMap_hopfPi _ (isOpen_wBallSet z))]
    intro V hV
    have heq : hopfPi '' wBallSet z ∩ hopfChartFun z ⁻¹' V =
        hopfPi '' (Subtype.val ⁻¹' (ball z.1 (wRad z) ∩ V)) := by
      ext p; simp only [mem_inter_iff, mem_image, mem_preimage]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨u, hu, rfl⟩, hV'⟩
        rw [hopfChartFun_apply z hu] at hV'
        exact ⟨u, ⟨hu, hV'⟩, rfl⟩
      · rintro ⟨u, ⟨hu, hV'⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, by rwa [hopfChartFun_apply z hu]⟩
    rw [heq]
    exact isOpenMap_hopfPi _ ((isOpen_ball.inter hV).preimage continuous_subtype_val)
  continuousOn_invFun := by
    intro u hu
    have hu0 : u ≠ 0 := ball_wRad_ne_zero z hu
    classical
    let liftFn : ℂ × ℂ → WType := fun v => if hv : v ≠ 0 then ⟨v, hv⟩ else z
    have hval_eq : ∀ (v : ℂ × ℂ) (hv : v ≠ 0), liftFn v = ⟨v, hv⟩ := fun v hv => dif_pos hv
    have h1 : ContinuousAt liftFn u := by
      refine Metric.continuousAt_iff.mpr fun ε hε => ?_
      obtain ⟨δ, hδ, hδ0⟩ := Metric.isOpen_iff.mp isOpen_ne u hu0
      refine ⟨min δ ε, lt_min hδ hε, fun {v} hvu => ?_⟩
      have hv0 : v ≠ 0 := hδ0 (lt_of_lt_of_le hvu (min_le_left _ _))
      rw [hval_eq v hv0, hval_eq u hu0]
      exact lt_of_lt_of_le hvu (min_le_right _ _)
    have h2 : ContinuousAt (hopfPi ∘ liftFn) u :=
      ContinuousAt.comp (g := hopfPi) continuous_quot_mk.continuousAt h1
    exact (h2.congr (eventually_of_mem (isOpen_ball.mem_nhds hu) fun v hv => by
      have hv0 := ball_wRad_ne_zero z hv
      dsimp only [Function.comp_apply]
      rw [hval_eq v hv0, hopfChartInv_eq z hv])).continuousWithinAt

lemma hopfChart_overlap_local (z₁ z₂ : WType) {u : ℂ × ℂ}
    (hu : u ∈ (hopfChart z₁).target ∩ (hopfChart z₁).symm ⁻¹' (hopfChart z₂).source) :
    ∃ k : ℤ, ((hopfChart z₂) ∘ (hopfChart z₁).symm) =ᶠ[nhds u] gRaw k := by
  have hu1 : u ∈ ball z₁.1 (wRad z₁) := hu.1
  have hu2 : (hopfChart z₁).symm u ∈ hopfPi '' wBallSet z₂ := hu.2
  change hopfChartInv z₁ u ∈ _ at hu2
  rw [hopfChartInv_eq z₁ hu1] at hu2
  obtain ⟨w, hw, hweq⟩ := hu2
  obtain ⟨k, hk⟩ := hopfPi_eq_iff.mp hweq.symm
  refine ⟨k, ?_⟩
  have h1 : ∀ᶠ v in nhds u, v ∈ ball z₁.1 (wRad z₁) := isOpen_ball.mem_nhds hu1
  have h2 : ∀ᶠ v in nhds u, gRaw k v ∈ ball z₂.1 (wRad z₂) :=
    ((continuous_gRaw k).tendsto u).eventually (by rw [hk]; exact isOpen_ball.mem_nhds hw)
  filter_upwards [h1, h2] with v hv1 hv2
  change hopfChartFun z₂ (hopfChartInv z₁ v) = gRaw k v
  rw [hopfChartInv_eq z₁ hv1]
  have heq : hopfPi ⟨v, ball_wRad_ne_zero z₁ hv1⟩ =
      hopfPi ⟨gRaw k v, ball_wRad_ne_zero z₂ hv2⟩ :=
    hopfPi_eq_iff.mpr ⟨k, rfl⟩
  rw [heq]
  exact hopfChartFun_apply z₂ (u := ⟨gRaw k v, ball_wRad_ne_zero z₂ hv2⟩) hv2

/-- The holomorphic 2-dimensional atlas on `HopfM`. -/
noncomputable def hopfAtlas : ComplexSurfaceAtlas HopfM where
  Idx := WType
  chart := hopfChart
  covers p := by
    obtain ⟨z, rfl⟩ := hopfPi_surjective p
    exact ⟨z, z, mem_ball_self (wRad_pos z), rfl⟩
  holomorphic_transition z₁ z₂ u hu := by
    obtain ⟨k, hk⟩ := hopfChart_overlap_local z₁ z₂ hu
    exact ((differentiable_gRaw k u).congr_of_eventuallyEq hk).differentiableWithinAt

/-- The closed real 2-dimensional submanifold `hopfA = (R^2 \ {0}) / <(2, 3)>` (a real 2-torus). -/
def hopfA : Set HopfM :=
  {p : HopfM | ∃ z : WType, hopfPi z = p ∧ z.1.1.im = 0 ∧ z.1.2.im = 0}

lemma mem_hopfA_iff (z : WType) : hopfPi z ∈ hopfA ↔ z.1.1.im = 0 ∧ z.1.2.im = 0 := by
  refine ⟨fun ⟨w, hw, hw1, hw2⟩ => ?_, fun h => ⟨z, rfl, h⟩⟩
  obtain ⟨k, hk⟩ := hopfPi_eq_iff.mp hw
  rw [← hk]
  have h1 : ((2 : ℂ) ^ k * w.1.1).im = 0 := by
    rw [show (2 : ℂ) ^ k = (((2 : ℝ) ^ k : ℝ) : ℂ) by simp, mul_im, ofReal_re, ofReal_im,
      hw1, mul_zero, zero_mul, add_zero]
  have h2 : ((3 : ℂ) ^ k * w.1.2).im = 0 := by
    rw [show (3 : ℂ) ^ k = (((3 : ℝ) ^ k : ℝ) : ℂ) by simp, mul_im, ofReal_re, ofReal_im,
      hw2, mul_zero, zero_mul, add_zero]
  exact ⟨h1, h2⟩

def pt10 : WType := ⟨(1, 0), by simp⟩
def pt01 : WType := ⟨(0, 1), by simp⟩

lemma pt10_mem_hopfA : hopfPi pt10 ∈ hopfA := by
  rw [mem_hopfA_iff]; simp [pt10]

lemma pt01_mem_hopfA : hopfPi pt01 ∈ hopfA := by
  rw [mem_hopfA_iff]; simp [pt01]

/-- Real-linear homeomorphism `(C x C) ≃ₜ (Fin 4 -> R)` mapping `R x R` to `{v 2 = 0 ∧ v 3 = 0}`. -/
def c2ToR4 (z : ℂ × ℂ) : Fin 4 → ℝ
  | 0 => z.1.re
  | 1 => z.2.re
  | 2 => z.1.im
  | 3 => z.2.im

def r4ToC2 (v : Fin 4 → ℝ) : ℂ × ℂ :=
  (⟨v 0, v 2⟩, ⟨v 1, v 3⟩)

def c2R4Homeo : (ℂ × ℂ) ≃ₜ (Fin 4 → ℝ) where
  toFun := c2ToR4
  invFun := r4ToC2
  left_inv z := by
    rcases z with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl
  right_inv v := by
    ext i; fin_cases i <;> rfl
  continuous_toFun := continuous_pi fun i => by
    fin_cases i
    · exact Complex.continuous_re.comp continuous_fst
    · exact Complex.continuous_re.comp continuous_snd
    · exact Complex.continuous_im.comp continuous_fst
    · exact Complex.continuous_im.comp continuous_snd
  continuous_invFun := by
    have hmk : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) :=
      (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).continuous
    exact (hmk.comp (Continuous.prodMk (continuous_apply (0 : Fin 4))
      (continuous_apply (2 : Fin 4)))).prodMk
      (hmk.comp (Continuous.prodMk (continuous_apply (1 : Fin 4))
        (continuous_apply (3 : Fin 4))))

lemma contDiff_c2ToR4 : ContDiff ℝ (⊤ : ℕ∞) c2ToR4 :=
  contDiff_pi.mpr fun i => by
    fin_cases i
    · exact Complex.reCLM.contDiff.comp contDiff_fst
    · exact Complex.reCLM.contDiff.comp contDiff_snd
    · exact Complex.imCLM.contDiff.comp contDiff_fst
    · exact Complex.imCLM.contDiff.comp contDiff_snd

lemma contDiff_r4ToC2 : ContDiff ℝ (⊤ : ℕ∞) r4ToC2 := by
  have hmk : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).contDiff
  exact (hmk.comp ((contDiff_apply ℝ ℝ (0 : Fin 4)).prodMk
    (contDiff_apply ℝ ℝ (2 : Fin 4)))).prodMk
    (hmk.comp ((contDiff_apply ℝ ℝ (1 : Fin 4)).prodMk (contDiff_apply ℝ ℝ (3 : Fin 4))))

lemma isClosedReal2Submanifold_hopfA : IsClosedReal2Submanifold hopfAtlas hopfA := by
  refine ⟨⟨hopfPi pt10, pt10_mem_hopfA⟩, ?_, ?_⟩
  · rw [← isOpen_compl_iff]
    change IsOpen (hopfPi ⁻¹' hopfAᶜ)
    have hpre : hopfPi ⁻¹' hopfAᶜ =
        {z : WType | ¬ (z.1.1.im = 0 ∧ z.1.2.im = 0)} := by
      ext z; simp [mem_hopfA_iff]
    rw [hpre]
    have hcl : IsClosed {z : WType | z.1.1.im = 0 ∧ z.1.2.im = 0} :=
      (isClosed_eq (Complex.continuous_im.comp (continuous_fst.comp continuous_subtype_val))
        continuous_const).inter
        (isClosed_eq (Complex.continuous_im.comp (continuous_snd.comp continuous_subtype_val))
          continuous_const)
    exact hcl.isOpen_compl
  · intro p _
    obtain ⟨z, rfl⟩ := hopfPi_surjective p
    let ψ : OpenPartialHomeomorph HopfM (Fin 4 → ℝ) :=
      (hopfChart z).trans c2R4Homeo.toOpenPartialHomeomorph
    refine ⟨ψ, ⟨⟨z, mem_ball_self (wRad_pos z), rfl⟩, trivial⟩,
      fun i u hu => ?_, fun i v hv => ?_, fun q hq => ?_⟩
    · have hu' : u ∈ (hopfChart i).target ∩ (hopfChart i).symm ⁻¹' (hopfChart z).source :=
        ⟨hu.1, hu.2.1⟩
      obtain ⟨k, hk⟩ := hopfChart_overlap_local i z hu'
      have hgk : ContDiff ℝ (⊤ : ℕ∞) (gRaw k) :=
        ((contDiff_fst.const_smul ((2 : ℂ) ^ k)).prodMk
          (contDiff_snd.const_smul ((3 : ℂ) ^ k)))
      have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (c2ToR4 ∘ gRaw k) u :=
        contDiff_c2ToR4.contDiffAt.comp u hgk.contDiffAt
      exact (hcomp.congr_of_eventuallyEq (hk.mono fun w hw => congrArg c2ToR4 hw))
        |>.contDiffWithinAt
    · have hv' : r4ToC2 v ∈ (hopfChart z).target ∩
          (hopfChart z).symm ⁻¹' (hopfChart i).source := by
        refine ⟨?_, hv.2⟩
        exact hv.1.2
      obtain ⟨k, hk⟩ := hopfChart_overlap_local z i hv'
      have hgk : ContDiff ℝ (⊤ : ℕ∞) (gRaw k) :=
        ((contDiff_fst.const_smul ((2 : ℂ) ^ k)).prodMk
          (contDiff_snd.const_smul ((3 : ℂ) ^ k)))
      have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (gRaw k ∘ r4ToC2) v :=
        hgk.contDiffAt.comp v contDiff_r4ToC2.contDiffAt
      have hev : ((hopfChart i) ∘ ψ.symm) =ᶠ[nhds v] (gRaw k ∘ r4ToC2) :=
        (c2R4Homeo.symm.continuous.tendsto v).eventually hk
      exact (hcomp.congr_of_eventuallyEq hev).contDiffWithinAt
    · obtain ⟨⟨u, hu, rfl⟩, _⟩ := hq
      have happ : ψ (hopfPi u) = c2ToR4 u.1 := by
        change c2ToR4 (hopfChartFun z (hopfPi u)) = c2ToR4 u.1
        rw [hopfChartFun_apply z hu]
      rw [mem_hopfA_iff, happ]; rfl

/-! ### Section 3: Complete classification of singular holomorphic foliations on `HopfM` -/

/-- Pullback of any singular holomorphic foliation `F` on `HopfM` to local holomorphic vector fields
on open balls in `C^2 \ {0}`. -/
noncomputable def pullData (F : SingularHolomorphicFoliation hopfAtlas) (z : WType) :
    {d : ℝ × F.Idx × ℤ //
      0 < d.1 ∧ ∃ hle : d.1 ≤ wRad z,
      (∀ (u : ℂ × ℂ) (hu : u ∈ ball z.1 d.1),
        hopfPi ⟨u, ball_wRad_ne_zero z (lt_of_lt_of_le hu hle)⟩ ∈ F.dom d.2.1) ∧
      (∀ (u : ℂ × ℂ) (hu : u ∈ ball z.1 d.1),
        hopfAtlas.chart (F.chartIdx d.2.1)
          (hopfPi ⟨u, ball_wRad_ne_zero z (lt_of_lt_of_le hu hle)⟩) = gRaw d.2.2 u)} := by
  have hex : ∃ d : ℝ × F.Idx × ℤ,
      0 < d.1 ∧ ∃ hle : d.1 ≤ wRad z,
      (∀ (u : ℂ × ℂ) (hu : u ∈ ball z.1 d.1),
        hopfPi ⟨u, ball_wRad_ne_zero z (lt_of_lt_of_le hu hle)⟩ ∈ F.dom d.2.1) ∧
      (∀ (u : ℂ × ℂ) (hu : u ∈ ball z.1 d.1),
        hopfAtlas.chart (F.chartIdx d.2.1)
          (hopfPi ⟨u, ball_wRad_ne_zero z (lt_of_lt_of_le hu hle)⟩) = gRaw d.2.2 u) := by
    obtain ⟨α, hα⟩ := F.covers (hopfPi z)
    set i : WType := F.chartIdx α
    have hsrc : hopfPi z ∈ (hopfChart i).source := F.dom_sub α hα
    have hdom_pre : IsOpen {u : ℂ × ℂ | ∃ hu : u ∈ ball z.1 (wRad z),
        hopfPi ⟨u, ball_wRad_ne_zero z hu⟩ ∈ F.dom α} := by
      have heq : {u : ℂ × ℂ | ∃ hu : u ∈ ball z.1 (wRad z),
          hopfPi ⟨u, ball_wRad_ne_zero z hu⟩ ∈ F.dom α} =
          ball z.1 (wRad z) ∩ (hopfChart z).symm ⁻¹' F.dom α := by
        ext u; simp only [mem_inter_iff, mem_preimage]
        exact ⟨fun ⟨hu, h⟩ => ⟨hu, by change hopfChartInv z u ∈ _; rwa [hopfChartInv_eq z hu]⟩,
               fun ⟨hu, h⟩ => ⟨hu, by change hopfChartInv z u ∈ _ at h; rwa [hopfChartInv_eq z hu] at h⟩⟩
      rw [heq]
      exact (hopfChart z).continuousOn_invFun.isOpen_inter_preimage isOpen_ball (F.isOpen_dom α)
    obtain ⟨r₁, hr₁, hsub₁⟩ := Metric.isOpen_iff.mp hdom_pre z.1 ⟨mem_ball_self (wRad_pos z), hα⟩
    obtain ⟨k, hk⟩ := hopfChart_overlap_local z i
      ⟨mem_ball_self (wRad_pos z), by
        show hopfChartInv z z.1 ∈ (hopfChart i).source
        rwa [hopfChartInv_eq z (mem_ball_self (wRad_pos z))]⟩
    obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.eventually_nhds_iff.mp hk
    set r := min (wRad z) (min (r₁ / 2) (r₂ / 2))
    have hr : 0 < r := lt_min (wRad_pos z) (lt_min (half_pos hr₁) (half_pos hr₂))
    have hr_le : r ≤ wRad z := min_le_left _ _
    refine ⟨(r, α, k), hr, hr_le, fun u hu => ?_, fun u hu => ?_⟩
    · have : u ∈ ball z.1 r₁ := lt_trans (lt_of_lt_of_le hu (le_trans (min_le_right _ _)
        (min_le_left _ _))) (half_lt_self hr₁)
      exact (hsub₁ this).2
    · have : dist u z.1 < r₂ := lt_trans (lt_of_lt_of_le hu (le_trans (min_le_right _ _)
        (min_le_right _ _))) (half_lt_self hr₂)
      have heq := hsub₂ this
      change hopfChart i (hopfChartInv z u) = gRaw k u at heq
      rwa [hopfChartInv_eq z (lt_of_lt_of_le hu hr_le)] at heq
  exact ⟨Classical.choose hex, Classical.choose_spec hex⟩

noncomputable def locRad (F : SingularHolomorphicFoliation hopfAtlas) (z : WType) : ℝ :=
  (pullData F z).1.1

lemma locRad_pos (F : SingularHolomorphicFoliation hopfAtlas) (z : WType) :
    0 < locRad F z := (pullData F z).2.1

lemma locRad_le (F : SingularHolomorphicFoliation hopfAtlas) (z : WType) :
    locRad F z ≤ wRad z := (pullData F z).2.2.choose

lemma pullData_dom (F : SingularHolomorphicFoliation hopfAtlas) (z : WType)
    {u : ℂ × ℂ} (hu : u ∈ ball z.1 (locRad F z)) :
    hopfPi ⟨u, ball_wRad_ne_zero z (lt_of_lt_of_le hu (locRad_le F z))⟩ ∈
      F.dom (pullData F z).1.2.1 :=
  (pullData F z).2.2.choose_spec.1 u hu

lemma pullData_chart (F : SingularHolomorphicFoliation hopfAtlas) (z : WType)
    {u : ℂ × ℂ} (hu : u ∈ ball z.1 (locRad F z)) :
    hopfAtlas.chart (F.chartIdx (pullData F z).1.2.1)
      (hopfPi ⟨u, ball_wRad_ne_zero z (lt_of_lt_of_le hu (locRad_le F z))⟩) =
        gRaw (pullData F z).1.2.2 u :=
  (pullData F z).2.2.choose_spec.2 u hu

/-- Local pulled-back vector field `locVec F z u = gRaw (-k) (F.vec α (gRaw k u))` on
`ball z.1 (locRad F z)`. -/
noncomputable def locVec (F : SingularHolomorphicFoliation hopfAtlas) (z : WType)
    (u : ℂ × ℂ) : ℂ × ℂ :=
  let d := (pullData F z).1
  gRaw (-d.2.2) (F.vec d.2.1 (gRaw d.2.2 u))

lemma fderiv_gRaw (k : ℤ) (u v : ℂ × ℂ) : fderiv ℂ (gRaw k) u v = gRaw k v := by
  have h1 : HasFDerivAt (fun p : ℂ × ℂ => (2 : ℂ) ^ k * p.1)
      ((2 : ℂ) ^ k • ContinuousLinearMap.fst ℂ ℂ ℂ) u :=
    (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.const_mul _
  have h2 : HasFDerivAt (fun p : ℂ × ℂ => (3 : ℂ) ^ k * p.2)
      ((3 : ℂ) ^ k • ContinuousLinearMap.snd ℂ ℂ ℂ) u :=
    (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.const_mul _
  have h : HasFDerivAt (gRaw k) _ u := h1.prodMk h2
  rw [h.fderiv]; rfl

lemma holomorphic_locVec (F : SingularHolomorphicFoliation hopfAtlas) (z : WType) :
    DifferentiableOn ℂ (locVec F z) (ball z.1 (locRad F z)) := by
  rcases hpd : pullData F z with ⟨⟨r, α, k⟩, hr, hr_le, hdom, hch⟩
  intro u hu
  have hu' : u ∈ ball z.1 r := by simpa [locRad, hpd] using hu
  have hgmem : gRaw k u ∈ (hopfAtlas.chart (F.chartIdx α)) '' F.dom α :=
    ⟨hopfPi ⟨u, ball_wRad_ne_zero z (lt_of_lt_of_le hu' hr_le)⟩,
      hdom u hu', hch u hu'⟩
  have hopen_img : IsOpen ((hopfAtlas.chart (F.chartIdx α)) '' F.dom α) :=
    (hopfAtlas.chart (F.chartIdx α)).isOpen_image_of_subset_source (F.isOpen_dom α) (F.dom_sub α)
  have hvd : DifferentiableAt ℂ (F.vec α) (gRaw k u) :=
    (F.holomorphic_vec α _ hgmem).differentiableAt (hopen_img.mem_nhds hgmem)
  have hcomp : DifferentiableAt ℂ (fun v => gRaw (-k) (F.vec α (gRaw k v))) u :=
    DifferentiableAt.comp (g := gRaw (-k)) u (differentiable_gRaw (-k) _)
      (DifferentiableAt.comp (g := F.vec α) u hvd (differentiable_gRaw k u))
  exact (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun v => by
    simp only [locVec, hpd])).differentiableWithinAt

lemma isolated_zeros_locVec (F : SingularHolomorphicFoliation hopfAtlas) (z : WType)
    {u : ℂ × ℂ} (hu : u ∈ ball z.1 (locRad F z)) (h0 : locVec F z u = 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ v ∈ ball z.1 (locRad F z), dist v u < ρ → locVec F z v = 0 → v = u := by
  rcases hpd : pullData F z with ⟨⟨r, α, k⟩, hr, hr_le, hdom, hch⟩
  have hu' : u ∈ ball z.1 r := by simpa [locRad, hpd] using hu
  have h0' : gRaw (-k) (F.vec α (gRaw k u)) = 0 := by simpa [locVec, hpd] using h0
  have hvu : F.vec α (gRaw k u) = 0 := by
    by_contra hne; exact gRaw_ne_zero (-k) hne h0'
  have hgmem : gRaw k u ∈ (hopfAtlas.chart (F.chartIdx α)) '' F.dom α :=
    ⟨hopfPi ⟨u, ball_wRad_ne_zero z (lt_of_lt_of_le hu' hr_le)⟩,
      hdom u hu', hch u hu'⟩
  obtain ⟨ρ₀, hρ₀, hiso⟩ := F.isolated_zeros α _ hgmem hvu
  obtain ⟨ρ, hρ, hcont⟩ := Metric.continuousAt_iff.mp ((continuous_gRaw k).continuousAt (x := u))
    ρ₀ hρ₀
  refine ⟨ρ, hρ, fun v hv hvu_d hlv => ?_⟩
  have hv' : v ∈ ball z.1 r := by simpa [locRad, hpd] using hv
  have hlv' : gRaw (-k) (F.vec α (gRaw k v)) = 0 := by simpa [locVec, hpd] using hlv
  have hvv : F.vec α (gRaw k v) = 0 := by
    by_contra hne; exact gRaw_ne_zero (-k) hne hlv'
  have hgv : gRaw k v ∈ (hopfAtlas.chart (F.chartIdx α)) '' F.dom α :=
    ⟨hopfPi ⟨v, ball_wRad_ne_zero z (lt_of_lt_of_le hv' hr_le)⟩, hdom v hv', hch v hv'⟩
  have hgeq := hiso (gRaw k v) hgv (hcont hvu_d) hvv
  calc v = gRaw (-k) (gRaw k v) := by rw [← gRaw_add, neg_add_cancel, gRaw_zero]
    _ = gRaw (-k) (gRaw k u) := by rw [hgeq]
    _ = u := by rw [← gRaw_add, neg_add_cancel, gRaw_zero]

/-- Overlap and `gRaw m`-equivariance of `locVec F`: whenever `gRaw m u ∈ ball z₂ (locRad F z₂)` and
`u ∈ ball z₁ (locRad F z₁)`, `gRaw m (locVec F z₁ w) = φ w • locVec F z₂ (gRaw m w)` locally with
`φ` holomorphic and nonvanishing! -/
lemma locVec_equivariant (F : SingularHolomorphicFoliation hopfAtlas)
    (z₁ z₂ : WType) (m : ℤ) {u : ℂ × ℂ}
    (hu₁ : u ∈ ball z₁.1 (locRad F z₁)) (hu₂ : gRaw m u ∈ ball z₂.1 (locRad F z₂)) :
    ∃ (δ : ℝ) (φ : ℂ × ℂ → ℂ),
      0 < δ ∧
      ball u δ ⊆ ball z₁.1 (locRad F z₁) ∧
      (∀ w ∈ ball u δ, gRaw m w ∈ ball z₂.1 (locRad F z₂)) ∧
      DifferentiableOn ℂ φ (ball u δ) ∧
      (∀ w ∈ ball u δ, φ w ≠ 0) ∧
      ∀ w ∈ ball u δ, gRaw m (locVec F z₁ w) = φ w • locVec F z₂ (gRaw m w) := by
  have hd1 := (pullData F z₁).2
  have hd2 := (pullData F z₂).2
  set r₁ := (pullData F z₁).1.1
  set α₁ := (pullData F z₁).1.2.1
  set k₁ := (pullData F z₁).1.2.2
  set r₂ := (pullData F z₂).1.1
  set α₂ := (pullData F z₂).1.2.1
  set k₂ := (pullData F z₂).1.2.2
  obtain ⟨g, hg_diff, hg_ne, hg_eq⟩ := F.compat α₁ α₂
  -- Choose `δ > 0` so `w ∈ ball z₁ r₁` and `gRaw m w ∈ ball z₂ r₂` and chart overlap equals `gRaw (k₂ + m - k₁)`
  have h1 : ∀ᶠ w in nhds u, w ∈ ball z₁.1 r₁ := isOpen_ball.mem_nhds hu₁
  have h2 : ∀ᶠ w in nhds u, gRaw m w ∈ ball z₂.1 r₂ :=
    ((continuous_gRaw m).tendsto u).eventually (isOpen_ball.mem_nhds hu₂)
  have hp_eq : ∀ (w : ℂ × ℂ) (hw1 : w ∈ ball z₁.1 r₁) (hw2 : gRaw m w ∈ ball z₂.1 r₂),
      hopfPi ⟨gRaw m w, ball_wRad_ne_zero z₂ (lt_of_lt_of_le hw2 (locRad_le F z₂))⟩ =
        hopfPi ⟨w, ball_wRad_ne_zero z₁ (lt_of_lt_of_le hw1 (locRad_le F z₁))⟩ := fun w _ _ =>
    hopfPi_eq_iff.mpr ⟨-m, by rw [← gRaw_add, neg_add_cancel, gRaw_zero]⟩
  have htr_ev : ∀ᶠ v in nhds (gRaw k₁ u),
      ((hopfAtlas.chart (F.chartIdx α₂)) ∘ (hopfAtlas.chart (F.chartIdx α₁)).symm) v =
        gRaw (k₂ + m - k₁) v := by
    have h1' : ∀ᶠ v in nhds (gRaw k₁ u), gRaw (-k₁) v ∈ ball z₁.1 r₁ :=
      ((continuous_gRaw (-k₁)).tendsto _).eventually
        (by rw [← gRaw_add, neg_add_cancel, gRaw_zero]; exact isOpen_ball.mem_nhds hu₁)
    have h2' : ∀ᶠ v in nhds (gRaw k₁ u), gRaw m (gRaw (-k₁) v) ∈ ball z₂.1 r₂ :=
      (((continuous_gRaw m).comp (continuous_gRaw (-k₁))).tendsto (gRaw k₁ u)).eventually
        (by show ball z₂.1 r₂ ∈ nhds (gRaw m (gRaw (-k₁) (gRaw k₁ u)))
            rw [← gRaw_add (-k₁) k₁, neg_add_cancel, gRaw_zero]
            exact isOpen_ball.mem_nhds hu₂)
    filter_upwards [h1', h2'] with v hv1 hv2
    set p : HopfM := hopfPi ⟨gRaw (-k₁) v, ball_wRad_ne_zero z₁ (lt_of_lt_of_le hv1 (locRad_le F z₁))⟩
    have hc1 : hopfAtlas.chart (F.chartIdx α₁) p = v := by
      rw [pullData_chart F z₁ hv1, ← gRaw_add, add_neg_cancel, gRaw_zero]
    have hp_src : p ∈ (hopfAtlas.chart (F.chartIdx α₁)).source :=
      F.dom_sub α₁ (pullData_dom F z₁ hv1)
    have hsymm : (hopfAtlas.chart (F.chartIdx α₁)).symm v = p := by
      rw [← hc1]; exact (hopfAtlas.chart (F.chartIdx α₁)).left_inv hp_src
    dsimp only [Function.comp_apply]
    dsimp only [p] at hsymm
    rw [hsymm, ← hp_eq (gRaw (-k₁) v) hv1 hv2, pullData_chart F z₂ hv2, ← gRaw_add, ← gRaw_add]
    exact congrArg (fun t => gRaw t v) (by omega)
  have htr_fderiv : ∀ᶠ w in nhds u,
      fderiv ℂ ((hopfAtlas.chart (F.chartIdx α₂)) ∘ (hopfAtlas.chart (F.chartIdx α₁)).symm)
        (gRaw k₁ w) = fderiv ℂ (gRaw (k₂ + m - k₁)) (gRaw k₁ w) :=
    ((continuous_gRaw k₁).tendsto u).eventually
      (htr_ev.eventually_nhds.mono fun v hv => Filter.EventuallyEq.fderiv_eq hv)
  obtain ⟨δ, hδ, hδall⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and htr_fderiv))
  refine ⟨δ, fun w => g (gRaw k₁ w), hδ,
    fun w hw => (hδall hw).1, fun w hw => (hδall hw).2.1, ?_, ?_, ?_⟩
  · have hmemU : ∀ w ∈ ball u δ,
        gRaw k₁ w ∈ (hopfAtlas.chart (F.chartIdx α₁)) '' (F.dom α₁ ∩ F.dom α₂) := by
      intro w hw
      obtain ⟨hw1, hw2, _⟩ := hδall hw
      refine ⟨hopfPi ⟨w, ball_wRad_ne_zero z₁ (lt_of_lt_of_le hw1 (locRad_le F z₁))⟩,
        ⟨pullData_dom F z₁ hw1, ?_⟩, pullData_chart F z₁ hw1⟩
      rw [← hp_eq w hw1 hw2]; exact pullData_dom F z₂ hw2
    have hopenU : IsOpen ((hopfAtlas.chart (F.chartIdx α₁)) '' (F.dom α₁ ∩ F.dom α₂)) :=
      (hopfAtlas.chart (F.chartIdx α₁)).isOpen_image_of_subset_source
        ((F.isOpen_dom α₁).inter (F.isOpen_dom α₂))
        (inter_subset_left.trans (F.dom_sub α₁))
    intro w hw
    exact ((hg_diff _ (hmemU w hw)).differentiableAt (hopenU.mem_nhds (hmemU w hw))).comp w
      (differentiable_gRaw k₁ w) |>.differentiableWithinAt
  · intro w hw
    obtain ⟨hw1, hw2, _⟩ := hδall hw
    refine hg_ne _ ⟨hopfPi ⟨w, ball_wRad_ne_zero z₁ (lt_of_lt_of_le hw1 (locRad_le F z₁))⟩,
      ⟨pullData_dom F z₁ hw1, by rw [← hp_eq w hw1 hw2]; exact pullData_dom F z₂ hw2⟩, pullData_chart F z₁ hw1⟩
  · intro w hw
    obtain ⟨hw1, hw2, hfd⟩ := hδall hw
    set p : HopfM := hopfPi ⟨w, ball_wRad_ne_zero z₁ (lt_of_lt_of_le hw1 (locRad_le F z₁))⟩
    have hmemU : gRaw k₁ w ∈ (hopfAtlas.chart (F.chartIdx α₁)) '' (F.dom α₁ ∩ F.dom α₂) :=
      ⟨p, ⟨pullData_dom F z₁ hw1,
        by dsimp only [p]; rw [← hp_eq w hw1 hw2]; exact pullData_dom F z₂ hw2⟩,
        pullData_chart F z₁ hw1⟩
    have heq := hg_eq (gRaw k₁ w) hmemU
    rw [hfd, fderiv_gRaw] at heq
    have hsymm : (hopfAtlas.chart (F.chartIdx α₁)).symm (gRaw k₁ w) = p := by
      rw [← pullData_chart F z₁ hw1]
      exact (hopfAtlas.chart (F.chartIdx α₁)).left_inv (F.dom_sub α₁ (pullData_dom F z₁ hw1))
    have hch2 : hopfAtlas.chart (F.chartIdx α₂) p = gRaw k₂ (gRaw m w) := by
      dsimp only [p]; rw [← hp_eq w hw1 hw2]; exact pullData_chart F z₂ hw2
    rw [hsymm, hch2] at heq
    have happ := congrArg (gRaw (-k₂)) heq
    have hgsmul : ∀ (c : ℂ) (v : ℂ × ℂ), gRaw (-k₂) (c • v) = c • gRaw (-k₂) v := fun c v => by
      ext <;> simp [gRaw, mul_left_comm]
    rw [← gRaw_add, show -k₂ + (k₂ + m - k₁) = m + (-k₁) by omega, gRaw_add, hgsmul] at happ
    exact happ

lemma locVec_zero_iff_singSet (F : SingularHolomorphicFoliation hopfAtlas) (z : WType) :
    locVec F z z.1 = 0 ↔ hopfPi z ∈ singSet F := by
  obtain ⟨_, hle, hdom, hch0⟩ := (pullData F z).2
  set α := (pullData F z).1.2.1
  set k := (pullData F z).1.2.2
  have hz : z.1 ∈ ball z.1 (locRad F z) := mem_ball_self (locRad_pos F z)
  have hch : hopfAtlas.chart (F.chartIdx α) (hopfPi z) = gRaw k z.1 := hch0 z.1 hz
  refine ⟨fun h0 => ⟨α, hdom z.1 hz, ?_⟩, fun ⟨β, hβ, hvβ⟩ => ?_⟩
  · rw [hch]; by_contra hne; exact gRaw_ne_zero (-k) hne h0
  · obtain ⟨g, _, hg_ne, hg_eq⟩ := F.compat β α
    set uβ := hopfAtlas.chart (F.chartIdx β) (hopfPi z)
    have hmem : uβ ∈ (hopfAtlas.chart (F.chartIdx β)) '' (F.dom β ∩ F.dom α) :=
      ⟨hopfPi z, ⟨hβ, hdom z.1 hz⟩, rfl⟩
    have heq := hg_eq uβ hmem
    rw [hvβ, map_zero, (hopfAtlas.chart (F.chartIdx β)).left_inv (F.dom_sub β hβ), hch] at heq
    have hv0 : F.vec α (gRaw k z.1) = 0 :=
      (smul_eq_zero.mp heq.symm).resolve_left (hg_ne uβ hmem)
    show gRaw (-k) (F.vec α (gRaw k z.1)) = 0
    rw [hv0]; simp [gRaw]

/-- Component zero sets `D₁` and `D₂` on `C^2 \ {0}`. -/
def zeroComp (F : SingularHolomorphicFoliation hopfAtlas) (idx : Bool) : Set (ℂ × ℂ) :=
  {u : ℂ × ℂ | ∃ hu : u ≠ 0,
    (if idx then (locVec F ⟨u, hu⟩ u).2 else (locVec F ⟨u, hu⟩ u).1) = 0}

lemma mem_zeroComp_chart (F : SingularHolomorphicFoliation hopfAtlas) (idx : Bool)
    (z : WType) {u : ℂ × ℂ} (hu : u ∈ ball z.1 (locRad F z)) :
    u ∈ zeroComp F idx ↔
      (if idx then (locVec F z u).2 else (locVec F z u).1) = 0 := by
  have hu0 : u ≠ 0 := ball_wRad_ne_zero z (lt_of_lt_of_le hu (locRad_le F z))
  let w : WType := ⟨u, hu0⟩
  obtain ⟨δ, φ, hδ, _, _, _, hφ_ne, hφ_eq⟩ :=
    locVec_equivariant F z w 0 hu
      (by rw [gRaw_zero]; exact mem_ball_self (locRad_pos F w))
  have heq := hφ_eq u (mem_ball_self hδ)
  simp only [gRaw_zero] at heq
  have hne : φ u ≠ 0 := hφ_ne u (mem_ball_self hδ)
  cases idx <;> dsimp only [zeroComp] <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have h1 : (locVec F z u).1 = φ u * (locVec F w u).1 := congrArg Prod.fst heq
    rw [h1, mul_eq_zero, or_iff_right hne]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hu0, h⟩⟩
  · have h2 : (locVec F z u).2 = φ u * (locVec F w u).2 := congrArg Prod.snd heq
    rw [h2, mul_eq_zero, or_iff_right hne]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hu0, h⟩⟩

lemma zeroComp_gRaw_iff (F : SingularHolomorphicFoliation hopfAtlas) (idx : Bool)
    (m : ℤ) {u : ℂ × ℂ} (hu : u ≠ 0) :
    gRaw m u ∈ zeroComp F idx ↔ u ∈ zeroComp F idx := by
  let z₁ : WType := ⟨u, hu⟩
  let z₂ : WType := ⟨gRaw m u, gRaw_ne_zero m hu⟩
  obtain ⟨δ, φ, hδ, _, _, _, hφ_ne, hφ_eq⟩ :=
    locVec_equivariant F z₁ z₂ m (mem_ball_self (locRad_pos F z₁))
      (mem_ball_self (locRad_pos F z₂))
  have heq := hφ_eq u (mem_ball_self hδ)
  have hne : φ u ≠ 0 := hφ_ne u (mem_ball_self hδ)
  rw [mem_zeroComp_chart F idx z₁ (mem_ball_self (locRad_pos F z₁)),
    mem_zeroComp_chart F idx z₂ (mem_ball_self (locRad_pos F z₂))]
  cases idx <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · have h1 : (2 : ℂ) ^ m * (locVec F z₁ u).1 = φ u * (locVec F z₂ (gRaw m u)).1 :=
      congrArg Prod.fst heq
    constructor <;> intro h
    · rw [h, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left (zpow_ne_zero m two_ne_zero)
    · rw [h, mul_zero] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hne
  · have h2 : (3 : ℂ) ^ m * (locVec F z₁ u).2 = φ u * (locVec F z₂ (gRaw m u)).2 :=
      congrArg Prod.snd heq
    constructor <;> intro h
    · rw [h, mul_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left (zpow_ne_zero m (by norm_num))
    · rw [h, mul_zero] at h2
      exact (mul_eq_zero.mp h2.symm).resolve_left hne

lemma isOpen_punctC2_diff_zeroComp (F : SingularHolomorphicFoliation hopfAtlas) (idx : Bool) :
    IsOpen ({u : ℂ × ℂ | u ≠ 0} \ zeroComp F idx) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨hu0, hun⟩
  let z : WType := ⟨u, hu0⟩
  let comp : ℂ × ℂ → ℂ := fun v => if idx then (locVec F z v).2 else (locVec F z v).1
  have hcont : ContinuousAt comp u := by
    have hd := ((holomorphic_locVec F z u (mem_ball_self (locRad_pos F z))).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self (locRad_pos F z)))).continuousAt
    cases idx <;> simp only [comp, Bool.false_eq_true, ↓reduceIte]
    · exact continuous_fst.continuousAt.comp hd
    · exact continuous_snd.continuousAt.comp hd
  have hne : comp u ≠ 0 := fun h0 =>
    hun ((mem_zeroComp_chart F idx z (mem_ball_self (locRad_pos F z))).mpr h0)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (locRad_pos F z)),
    hcont.eventually_ne hne] with v hv hvne
  exact ⟨ball_wRad_ne_zero z (lt_of_lt_of_le hv (locRad_le F z)),
    fun h => hvne ((mem_zeroComp_chart F idx z hv).mp h)⟩

/-- Global propagation of vanishing of a component across connected `C^2 \ {0}`. -/
lemma zeroComp_eq_all_of_eventually (F : SingularHolomorphicFoliation hopfAtlas) (idx : Bool)
    {u₀ : ℂ × ℂ} (hu₀ : u₀ ≠ 0) (hev : ∀ᶠ u in nhds u₀, u ∈ zeroComp F idx) :
    {u : ℂ × ℂ | u ≠ 0} ⊆ zeroComp F idx := by
  let S : Set (ℂ × ℂ) := {u : ℂ × ℂ | u ≠ 0 ∧ ∀ᶠ v in nhds u, v ∈ zeroComp F idx}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro u ⟨hu, hfu⟩
    filter_upwards [isOpen_ne.mem_nhds hu, hfu.eventually_nhds] with v hv hfv using ⟨hv, hfv⟩
  have hSC_open : IsOpen ({u : ℂ × ℂ | u ≠ 0} \ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro u ⟨hu, hun⟩
    let z : WType := ⟨u, hu⟩
    filter_upwards [ball_mem_nhds z.1 (locRad_pos F z)] with v hv
    have hv0 : v ≠ 0 := ball_wRad_ne_zero z (lt_of_lt_of_le hv (locRad_le F z))
    refine ⟨hv0, fun ⟨_, hfv⟩ => hun ⟨hu, ?_⟩⟩
    let comp : ℂ × ℂ → ℂ := fun p => if idx then (locVec F z p).2 else (locVec F z p).1
    have hcd : DifferentiableOn ℂ comp (ball z.1 (locRad F z)) := by
      cases idx <;> simp only [comp, Bool.false_eq_true, ↓reduceIte]
      · exact differentiable_fst.comp_differentiableOn (holomorphic_locVec F z)
      · exact differentiable_snd.comp_differentiableOn (holomorphic_locVec F z)
    have hcz : comp =ᶠ[nhds v] 0 := by
      filter_upwards [ball_mem_nhds z.1 (locRad_pos F z) |> fun _ => isOpen_ball.mem_nhds hv,
        hfv] with p hp hpm using (mem_zeroComp_chart F idx z hp).mp hpm
    have hall := holomorphic_ball_c2_eq_zero hcd hv hcz
    filter_upwards [ball_mem_nhds z.1 (locRad_pos F z)] with p hp
      using (mem_zeroComp_chart F idx z hp).mpr (hall p hp)
  intro w hw
  by_contra hwn
  have hwS : w ∉ S := fun ⟨_, hfw⟩ => hwn hfw.self_of_nhds
  obtain ⟨x, _, hxS, hxC⟩ := isConnected_punctC2.isPreconnected S ({u | u ≠ 0} \ S)
    hS_open hSC_open
    (fun y hy => by by_cases h : y ∈ S; exact Or.inl h; exact Or.inr ⟨hy, h⟩)
    ⟨u₀, hu₀, ⟨hu₀, hev⟩⟩ ⟨w, hw, ⟨hw, hwS⟩⟩
  exact hxC.2 hxS

/-- Pigeonhole axis dichotomy for `zeroComp F idx` along the punctured `z₂`-axis `{0} x C*`:
if `zeroComp F idx` is neither all of `C^2 \ {0}` nor contains `{0} x C*`, then it is completely
disjoint from `{0} x C*`. -/
lemma zeroComp_axis2_disjoint (F : SingularHolomorphicFoliation hopfAtlas) (idx : Bool)
    (hnot_all : ¬ ({u : ℂ × ℂ | u ≠ 0} ⊆ zeroComp F idx))
    (hnot_axis : ¬ (∀ w : ℂ, w ≠ 0 → (0, w) ∈ zeroComp F idx)) :
    ∀ w : ℂ, w ≠ 0 → (0, w) ∉ zeroComp F idx := by
  let comp : WType → ℂ × ℂ → ℂ := fun z u =>
    if idx then (locVec F z u).2 else (locVec F z u).1
  have hcomp_diff : ∀ z : WType, DifferentiableOn ℂ (comp z) (ball z.1 (locRad F z)) := by
    intro z; cases idx <;> simp only [comp, Bool.false_eq_true, ↓reduceIte]
    · exact differentiable_fst.comp_differentiableOn (holomorphic_locVec F z)
    · exact differentiable_snd.comp_differentiableOn (holomorphic_locVec F z)
  have hcomp_iff : ∀ (z : WType) {u : ℂ × ℂ}, u ∈ ball z.1 (locRad F z) →
      (u ∈ zeroComp F idx ↔ comp z u = 0) :=
    fun z {_} hu => mem_zeroComp_chart F idx z hu
  -- Every point of `E = {w ≠ 0 | (0, w) ∈ zeroComp F idx}` is isolated in `C*`
  let E : Set ℂ := {w : ℂ | w ≠ 0 ∧ (0, w) ∈ zeroComp F idx}
  have hE_not_ev : ∀ w : ℂ, w ≠ 0 → ¬ (∀ᶠ ζ in nhds w, ζ ∈ E) := by
    intro w₀ hw₀ hev
    apply hnot_axis
    let S : Set ℂ := {w : ℂ | w ≠ 0 ∧ ∀ᶠ ζ in nhds w, ζ ∈ E}
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨hw, hfw⟩
      filter_upwards [isOpen_ne.mem_nhds hw, hfw.eventually_nhds] with ζ hζ hfζ using ⟨hζ, hfζ⟩
    have hSC_open : IsOpen ({w : ℂ | w ≠ 0} \ S) := by
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨hw, hwn⟩
      have hw' : w ≠ 0 := hw
      let z : WType := ⟨(0, w), by simp [hw']⟩
      filter_upwards [ball_mem_nhds w (locRad_pos F z)] with ζ hζ
      have h0ζ : ((0 : ℂ), ζ) ∈ ball z.1 (locRad F z) := by
        rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [show z.1.1 = 0 from rfl, dist_self]; exact locRad_pos F z) (mem_ball.mp hζ)
      have hζ0 : ζ ≠ 0 := fun h0 =>
        ball_wRad_ne_zero z (lt_of_lt_of_le (mem_ball.mp h0ζ) (locRad_le F z)) (by simp [h0])
      refine ⟨hζ0, fun ⟨_, hfζ⟩ => hwn ⟨hw, ?_⟩⟩
      have hfd : DifferentiableOn ℂ (fun ξ => comp z (0, ξ)) (ball w (locRad F z)) := fun ξ hξ =>
        ((hcomp_diff z (0, ξ) (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ))).differentiableAt
          (isOpen_ball.mem_nhds (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ)))).comp ξ
          (differentiableAt_const (0 : ℂ) |>.prodMk differentiableAt_id) |>.differentiableWithinAt
      have hfz : (fun ξ => comp z (0, ξ)) =ᶠ[nhds ζ] 0 := by
        filter_upwards [isOpen_ball.mem_nhds hζ, hfζ] with ξ hξ hξE
          using (hcomp_iff z (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ))).mp hξE.2
      have hall := holomorphic_c1_eq_zero_of_eventuallyEq isOpen_ball
        (convex_ball w (locRad F z)).isPreconnected hfd hζ hfz
      filter_upwards [ball_mem_nhds w (locRad_pos F z)] with ξ hξ
      have h0ξ : ((0 : ℂ), ξ) ∈ ball z.1 (locRad F z) := by
        rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [show z.1.1 = 0 from rfl, dist_self]; exact locRad_pos F z) (mem_ball.mp hξ)
      have hξ0 : ξ ≠ 0 := fun h0 =>
        ball_wRad_ne_zero z (lt_of_lt_of_le h0ξ (locRad_le F z)) (by simp [h0])
      exact ⟨hξ0, (hcomp_iff z h0ξ).mpr (hall ξ hξ)⟩
    intro w hw
    by_contra hwn
    have hwS : w ∉ S := fun ⟨_, hfw⟩ => hwn hfw.self_of_nhds.2
    obtain ⟨x, _, hxS, hxC⟩ := isConnected_punctC.isPreconnected S ({w | w ≠ 0} \ S)
      hS_open hSC_open
      (fun y hy => by by_cases h : y ∈ S; exact Or.inl h; exact Or.inr ⟨hy, h⟩)
      ⟨w₀, hw₀, ⟨hw₀, hev⟩⟩ ⟨w, hw, ⟨hw, hwS⟩⟩
    exact hxC.2 hxS
  have hE_iso : ∀ w ∈ E, ∃ ρ > (0 : ℝ), ∀ ζ ∈ E, dist ζ w < ρ → ζ = w := by
    rintro w ⟨hw, hwD⟩
    let z : WType := ⟨(0, w), by simp [hw]⟩
    have hfd : DifferentiableOn ℂ (fun ξ => comp z (0, ξ)) (ball w (locRad F z)) := fun ξ hξ =>
      ((hcomp_diff z (0, ξ) (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ))).differentiableAt
        (isOpen_ball.mem_nhds (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ)))).comp ξ
        (differentiableAt_const (0 : ℂ) |>.prodMk differentiableAt_id) |>.differentiableWithinAt
    have han : AnalyticAt ℂ (fun ξ => comp z (0, ξ)) w :=
      hfd.analyticAt (ball_mem_nhds w (locRad_pos F z))
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso; refine hE_not_ev w hw ?_
      filter_upwards [ball_mem_nhds w (locRad_pos F z), isOpen_ne.mem_nhds hw, h0] with ξ hξ hξ0 hξc
      exact ⟨hξ0, (hcomp_iff z (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ))).mpr hξc⟩
    · rw [eventually_nhdsWithin_iff] at hne
      obtain ⟨ρ, hρ, hρne⟩ := Metric.eventually_nhds_iff.mp hne
      refine ⟨min ρ (locRad F z), lt_min hρ (locRad_pos F z), fun ζ hζ hd => ?_⟩
      by_contra hne'
      exact hρne (lt_of_lt_of_le hd (min_le_left _ _)) hne'
        ((hcomp_iff z (by rw [mem_ball, Prod.dist_eq]
                          exact max_lt (by rw [dist_self]; exact locRad_pos F _) (lt_of_lt_of_le hd (min_le_right _ _)))).mp hζ.2)
  have hE_scale : ∀ (m : ℤ) {w : ℂ}, w ∈ E ↔ (3 : ℂ) ^ m * w ∈ E := by
    intro m w
    refine ⟨fun ⟨hw, hwD⟩ => ⟨mul_ne_zero (zpow_ne_zero m (by norm_num)) hw, ?_⟩,
            fun ⟨hw, hwD⟩ => ⟨fun h0 => by simp [h0] at hw, ?_⟩⟩
    · have := (zeroComp_gRaw_iff F idx m (u := (0, w)) (by simp [hw])).mpr hwD
      simpa [gRaw] using this
    · have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw
      have := (zeroComp_gRaw_iff F idx m (u := (0, w)) (by simp [hw0])).mp
        (by simpa [gRaw] using hwD)
      exact this
  -- `E` is discrete, hence finite on `{1 ≤ ‖w‖ ≤ 3}`, so pick `r₂ ∈ (1, 3)` avoiding `‖·‖ '' E`
  intro p₀ hp₀ hp₀D
  have hE_ann_fin : {w ∈ E | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3}.Finite := by
    have hK : IsCompact {w ∈ E | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3} := by
      refine isCompact_of_isClosed_isBounded ?_
        ((isBounded_closedBall (x := (0 : ℂ)) (r := 3)).subset fun w hw => by
          simpa using hw.2.2)
      rw [← isSeqClosed_iff_isClosed]
      intro seq w hmem hlim
      have h1 : 1 ≤ ‖w‖ := ge_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hlim)
        (fun n => (hmem n).2.1)
      have h2 : ‖w‖ ≤ 3 := le_of_tendsto' (continuous_norm.continuousAt.tendsto.comp hlim)
        (fun n => (hmem n).2.2)
      have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
      refine ⟨⟨hw0, ?_⟩, h1, h2⟩
      by_contra hwn
      have hopen := isOpen_punctC2_diff_zeroComp F idx
      have hev := (Continuous.prodMk_right (0 : ℂ) |>.tendsto w |>.comp hlim).eventually
        (hopen.mem_nhds ⟨by simp [hw0], hwn⟩)
      obtain ⟨n, hn⟩ := hev.exists
      exact hn.2 (hmem n).1.2
    refine hK.finite ?_
    refine ⟨discreteTopology_iff_isOpen_singleton.mpr ?_⟩
    rintro ⟨w, hwE, _⟩
    obtain ⟨ρ, hρ, hρw⟩ := hE_iso w hwE
    refine isOpen_induced_iff.mpr ⟨ball w ρ, isOpen_ball, ?_⟩
    ext ⟨ζ, hζE, _⟩
    simp only [mem_preimage, mem_ball, mem_singleton_iff, Subtype.mk.injEq]
    exact ⟨hρw ζ hζE, fun h => by subst h; exact mem_ball_self hρ⟩
  have hE_cnt : (norm '' E).Countable := by
    have hsub : E ⊆ ⋃ m : ℤ, (fun w : ℂ => (3 : ℂ) ^ m * w) '' {w ∈ E | 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 3} := by
      intro w hw
      have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw.1
      set k : ℤ := ⌊Real.log ‖w‖ / Real.log 3⌋
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hk1 : (k : ℝ) * Real.log 3 ≤ Real.log ‖w‖ :=
        (le_div_iff₀ hlog3).mp (Int.floor_le _)
      have hk2 : Real.log ‖w‖ < ((k : ℝ) + 1) * Real.log 3 :=
        (div_lt_iff₀ hlog3).mp (Int.lt_floor_add_one _)
      have h3k_le : (3 : ℝ) ^ k ≤ ‖w‖ := by
        rw [← Real.exp_log hwpos, ← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num)]
        exact Real.exp_le_exp.mpr (by linarith)
      have h3k_gt : ‖w‖ < 3 * (3 : ℝ) ^ k := by
        rw [← Real.exp_log hwpos, show 3 * (3 : ℝ) ^ k = (3 : ℝ) ^ (k + 1) by
          rw [zpow_add_one₀ (by norm_num)]; ring, ← Real.rpow_intCast,
          Real.rpow_def_of_pos (by norm_num)]
        exact Real.exp_lt_exp.mpr (by push_cast; linarith)
      refine mem_iUnion.mpr ⟨k, (3 : ℂ) ^ (-k) * w, ⟨(hE_scale (-k)).mp hw, ?_, ?_⟩, ?_⟩
      · rw [norm_mul, norm_zpow, Complex.norm_ofNat, zpow_neg]
        exact (le_inv_mul_iff₀ (by positivity)).mpr (by rwa [mul_one])
      · rw [norm_mul, norm_zpow, Complex.norm_ofNat, zpow_neg]
        exact (inv_mul_le_iff₀ (by positivity)).mpr (by linarith)
      · dsimp only; rw [← mul_assoc, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero, one_mul]
    exact ((countable_iUnion fun m => (hE_ann_fin.image _).countable).mono hsub).image norm
  have hex_r2 : ∃ r₂ ∈ Ioo (1 : ℝ) 3, r₂ ∉ norm '' E := by
    by_contra hall; push Not at hall
    -- Elementary Cantor nested-thirds uncountability of `Ioo (1 : ℝ) 3`
    have hcnt : (Ioo (1 : ℝ) 3).Countable := hE_cnt.mono hall
    have hneI : (Ioo (1 : ℝ) 3).Nonempty := ⟨2, by norm_num, by norm_num⟩
    obtain ⟨fn, hfn⟩ := (Set.countable_iff_exists_surjective hneI).mp hcnt
    let step : ℝ × ℝ → ℝ → ℝ × ℝ := fun ab x =>
      if x ≤ (2 * ab.1 + ab.2) / 3 then ((ab.1 + 2 * ab.2) / 3, ab.2)
      else (ab.1, (2 * ab.1 + ab.2) / 3)
    let iv : ℕ → ℝ × ℝ := fun n => Nat.rec ((3 / 2 : ℝ), (5 / 2 : ℝ)) (fun k p => step p (fn k).1) n
    have hiv : ∀ n, (iv n).1 < (iv n).2 ∧ (iv n).2 - (iv n).1 = (1 / 3 : ℝ) ^ n ∧
        (iv n).1 ≤ (iv (n + 1)).1 ∧ (iv (n + 1)).2 ≤ (iv n).2 ∧
        ((fn n).1 < (iv (n + 1)).1 ∨ (iv (n + 1)).2 < (fn n).1) := fun n => by
      have hlt_len : ∀ k, (iv k).1 < (iv k).2 ∧ (iv k).2 - (iv k).1 = (1 / 3 : ℝ) ^ k := by
        intro k; induction k with
        | zero => simp [iv]; norm_num
        | succ j ih =>
          have hs : iv (j + 1) = step (iv j) (fn j).1 := rfl
          rw [hs]; dsimp only [step]; split_ifs
          · exact ⟨by linarith [ih.1], by rw [pow_succ]; linarith [ih.2]⟩
          · exact ⟨by linarith [ih.1], by rw [pow_succ]; linarith [ih.2]⟩
      obtain ⟨h1, h2⟩ := hlt_len n
      have hs : iv (n + 1) = step (iv n) (fn n).1 := rfl
      rw [hs]; dsimp only [step]
      split_ifs with hc
      · exact ⟨h1, h2, by linarith, le_rfl, Or.inl (by linarith)⟩
      · exact ⟨h1, h2, le_rfl, by linarith, Or.inr (by linarith)⟩
    have ha_mono : Monotone (fun n => (iv n).1) := monotone_nat_of_le_succ fun n => (hiv n).2.2.1
    have hb_anti : ∀ {i j}, i ≤ j → (iv j).2 ≤ (iv i).2 := by
      intro i j hij
      have hmn := monotone_nat_of_le_succ (f := fun n => -(iv n).2) fun n =>
        neg_le_neg (hiv n).2.2.2.1
      exact neg_le_neg_iff.mp (hmn hij)
    have ha_le_b : ∀ n m, (iv n).1 ≤ (iv m).2 := fun n m => by
      rcases le_total n m with h | h
      · exact le_trans (ha_mono h) (hiv m).1.le
      · exact le_trans (hiv n).1.le (hb_anti h)
    set x_star : ℝ := sSup (Set.range fun n => (iv n).1)
    have hx_ge : ∀ n, (iv n).1 ≤ x_star := fun n =>
      le_csSup ⟨(iv 0).2, by rintro _ ⟨k, rfl⟩; exact ha_le_b k 0⟩ ⟨n, rfl⟩
    have hx_le : ∀ n, x_star ≤ (iv n).2 := fun n =>
      csSup_le ⟨(iv 0).1, 0, rfl⟩ (by rintro _ ⟨k, rfl⟩; exact ha_le_b k n)
    have hx_in : x_star ∈ Ioo (1 : ℝ) 3 := by
      have h0a : (iv 0).1 = 3 / 2 := rfl
      have h0b : (iv 0).2 = 5 / 2 := rfl
      exact ⟨by linarith [hx_ge 0], by linarith [hx_le 0]⟩
    obtain ⟨n, hn⟩ := hfn ⟨x_star, hx_in⟩
    have hxeq : (fn n).1 = x_star := congrArg Subtype.val hn
    rcases (hiv n).2.2.2.2 with hlt | hgt <;> linarith [hx_ge (n + 1), hx_le (n + 1)]
  obtain ⟨r₂, ⟨hr₂1, hr₂3⟩, hr₂_avoid⟩ := hex_r2
  have hr₂_pos : 0 < r₂ := by linarith
  -- Rescale `p₀` to `p ∈ E` with `r₂ / 3 < ‖p‖ < r₂`
  obtain ⟨p, hpE, hplo, hphi⟩ : ∃ p ∈ E, r₂ / 3 < ‖p‖ ∧ ‖p‖ < r₂ := by
    have hpos : 0 < ‖p₀‖ / r₂ := div_pos (norm_pos_iff.mpr hp₀) hr₂_pos
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    set m : ℤ := -⌊Real.log (‖p₀‖ / r₂) / Real.log 3⌋ - 1
    set p : ℂ := (3 : ℂ) ^ m * p₀
    have hpE : p ∈ E := (hE_scale m).mp ⟨hp₀, hp₀D⟩
    have hfl1 := (le_div_iff₀ hlog3).mp (Int.floor_le (Real.log (‖p₀‖ / r₂) / Real.log 3))
    have hfl2 := (div_lt_iff₀ hlog3).mp (Int.lt_floor_add_one (Real.log (‖p₀‖ / r₂) / Real.log 3))
    have hpn : ‖p‖ = (3 : ℝ) ^ m * ‖p₀‖ := by
      simp [p]
    have hlo : r₂ / 3 ≤ ‖p‖ := by
      have : Real.log (r₂ / 3) ≤ Real.log ‖p‖ := by
        set q : ℤ := ⌊Real.log (‖p₀‖ / r₂) / Real.log 3⌋
        have hmq : (m : ℝ) = -(q : ℝ) - 1 := by dsimp [m, q]; push_cast; ring
        have hfl1' : (q : ℝ) * Real.log 3 ≤ Real.log ‖p₀‖ - Real.log r₂ := by
          rw [← Real.log_div (norm_ne_zero_iff.mpr hp₀) hr₂_pos.ne']; exact hfl1
        have hlg : Real.log ‖p‖ = Real.log ‖p₀‖ - (q : ℝ) * Real.log 3 - Real.log 3 := by
          rw [hpn, Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hp₀),
            ← Real.rpow_intCast, Real.log_rpow (by norm_num), hmq]; ring
        rw [Real.log_div hr₂_pos.ne' (by norm_num), hlg]
        exact sub_le_sub_right (le_sub_iff_add_le.mpr (by linarith [hfl1'])) _
      exact (Real.log_le_log_iff (by positivity) (norm_pos_iff.mpr hpE.1)).mp this
    have hlo' : r₂ / 3 < ‖p‖ := lt_of_le_of_ne hlo fun heq =>
      hr₂_avoid ⟨(3 : ℂ) ^ (1 : ℤ) * p, (hE_scale 1).mp hpE, by
        rw [norm_mul, zpow_one, Complex.norm_ofNat, ← heq]; ring⟩
    have hhi : ‖p‖ < r₂ := by
      have : Real.log ‖p‖ < Real.log r₂ := by
        set q : ℤ := ⌊Real.log (‖p₀‖ / r₂) / Real.log 3⌋
        have hmq : (m : ℝ) = -(q : ℝ) - 1 := by dsimp [m, q]; push_cast; ring
        have hfl2' : Real.log ‖p₀‖ - Real.log r₂ < ((q : ℝ) + 1) * Real.log 3 := by
          rw [← Real.log_div (norm_ne_zero_iff.mpr hp₀) hr₂_pos.ne']; exact hfl2
        have hlg : Real.log ‖p‖ = Real.log ‖p₀‖ - ((q : ℝ) + 1) * Real.log 3 := by
          rw [hpn, Real.log_mul (by positivity) (norm_ne_zero_iff.mpr hp₀),
            ← Real.rpow_intCast, Real.log_rpow (by norm_num), hmq]; ring
        rw [hlg]; exact sub_lt_iff_lt_add'.mpr (sub_lt_iff_lt_add.mp hfl2')
      exact (Real.log_lt_log_iff (norm_pos_iff.mpr hpE.1) hr₂_pos).mp this
    exact ⟨p, hpE, hlo', hhi⟩
  -- Step 1: Compactness of `{0} x sphere 0 r₂` gives `δ₁ > 0` with `zeroComp` avoiding
  -- `ball 0 δ₁ x sphere 0 r₂`
  have hδ₁_ex : ∃ δ₁ > (0 : ℝ),
      ∀ u ∈ ball (0 : ℂ) δ₁, ∀ w ∈ sphere (0 : ℂ) r₂, (u, w) ∉ zeroComp F idx := by
    by_contra hno; push Not at hno
    have hseq : ∀ n : ℕ, ∃ u w, u ∈ ball (0 : ℂ) (1 / ((n : ℝ) + 1)) ∧
        w ∈ sphere (0 : ℂ) r₂ ∧ (u, w) ∈ zeroComp F idx := fun n => by
      obtain ⟨u, hu, w, hw, hD⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
      exact ⟨u, w, hu, hw, hD⟩
    choose u w hu hw hD using hseq
    obtain ⟨w_lim, hw_lim, φ, hφ_mono, hφ_lim⟩ := (isCompact_sphere (0 : ℂ) r₂).isSeqCompact hw
    have hu_lim : Tendsto (u ∘ φ) atTop (nhds 0) := by
      refine Metric.tendsto_atTop.mpr fun η hη => ?_
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      refine ⟨N, fun n hn => lt_trans (mem_ball.mp (hu (φ n))) (lt_of_le_of_lt
        (one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
          (by exact_mod_cast Nat.succ_le_succ (le_trans hn (hφ_mono.id_le n)))) hN)⟩
    have hw0 : w_lim ≠ 0 := by
      intro h0; subst h0; have := mem_sphere.mp hw_lim; rw [dist_self] at this; linarith
    have hnot : ((0 : ℂ), w_lim) ∉ zeroComp F idx := fun h =>
      hr₂_avoid ⟨w_lim, ⟨hw0, h⟩, by simpa using hw_lim⟩
    have hev := (hu_lim.prodMk_nhds hφ_lim).eventually
      ((isOpen_punctC2_diff_zeroComp F idx).mem_nhds ⟨by simp [hw0], hnot⟩)
    obtain ⟨n, hn⟩ := hev.exists
    exact hn.2 (hD (φ n))
  obtain ⟨δ₁, hδ₁, hsph_disj⟩ := hδ₁_ex
  -- Step 2: Persistence of a zero in `{r₂ / 3 < ‖w‖ < r₂}` for all `u ∈ ball 0 δ₂`
  have hδ₂_ex : ∃ δ₂ > (0 : ℝ),
      ∀ u ∈ ball (0 : ℂ) δ₂, ∃ w : ℂ, r₂ / 3 < ‖w‖ ∧ ‖w‖ < r₂ ∧ (u, w) ∈ zeroComp F idx := by
    let zp : WType := ⟨(0, p), by simp [hpE.1]⟩
    obtain ⟨ρ_iso, hρ_iso, hiso_p⟩ := hE_iso p hpE
    set R := min (locRad F zp) (min (‖p‖ - r₂ / 3) (r₂ - ‖p‖))
    have hR : 0 < R := lt_min (locRad_pos F zp) (lt_min (sub_pos.mpr hplo) (sub_pos.mpr hphi))
    set ρ := min (R / 2) (ρ_iso / 2)
    have hρ : 0 < ρ := lt_min (half_pos hR) (half_pos hρ_iso)
    have hρR : ρ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
    have hprod : ball (0 : ℂ) R ×ˢ ball p R ⊆ ball zp.1 (locRad F zp) := fun ⟨u, w⟩ ⟨hu, hw⟩ =>
      by rw [mem_ball, Prod.dist_eq]
         exact max_lt (lt_of_lt_of_le hu (min_le_left _ _)) (lt_of_lt_of_le hw (min_le_left _ _))
    have hsph_p : ∀ w ∈ sphere p ρ, comp zp (0, w) ≠ 0 := by
      intro w hw hc0
      have hwb : w ∈ ball p R := by rw [mem_ball, mem_sphere.mp hw]; exact hρR
      have hw0 : w ≠ 0 := by
        intro h0; subst h0
        have h1 : ‖p‖ < R := by simpa only [mem_ball, dist_zero_left] using hwb
        have h2 : R ≤ ‖p‖ - r₂ / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
        have : r₂ / 3 < 0 := by linarith
        linarith
      have hwE : w ∈ E := ⟨hw0, (hcomp_iff zp (hprod ⟨mem_ball_self hR, hwb⟩)).mpr hc0⟩
      have heq : w = p := hiso_p w hwE (by
        rw [mem_sphere.mp hw]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ_iso))
      have hsp : dist w p = ρ := mem_sphere.mp hw
      rw [heq, dist_self] at hsp; exact hρ.ne hsp
    obtain ⟨δ₂, hδ₂, hδ₂R, hsph_u, hsum_eq⟩ :=
      parametric_sum_orders_eq hR hρ hρR ((hcomp_diff zp).mono hprod) hsph_p
    refine ⟨δ₂, hδ₂, fun u hu => ?_⟩
    have hP0_d : DifferentiableOn ℂ (fun w => comp zp (0, w)) (ball p R) := fun w hw =>
      ((hcomp_diff zp _ (hprod ⟨mem_ball_self hR, hw⟩)).differentiableAt
        (isOpen_ball.mem_nhds (hprod ⟨mem_ball_self hR, hw⟩))).comp w
        (differentiableAt_const (0 : ℂ) |>.prodMk differentiableAt_id) |>.differentiableWithinAt
    have hPu_d : DifferentiableOn ℂ (fun w => comp zp (u, w)) (ball p R) := fun w hw =>
      ((hcomp_diff zp _ (hprod ⟨lt_of_lt_of_le hu hδ₂R, hw⟩)).differentiableAt
        (isOpen_ball.mem_nhds (hprod ⟨lt_of_lt_of_le hu hδ₂R, hw⟩))).comp w
        (differentiableAt_const u |>.prodMk differentiableAt_id) |>.differentiableWithinAt
    have hf0 := finite_zeros_in_ball hρ hρR hP0_d hsph_p
    have hfu := finite_zeros_in_ball hρ hρR hPu_d (hsph_u u hu)
    have hcp0 : comp zp (0, p) = 0 :=
      (hcomp_iff zp (hprod ⟨mem_ball_self hR, mem_ball_self hR⟩)).mp hpE.2
    have hpos0 : 1 ≤ ordNat (fun w => comp zp (0, w)) p :=
      (ordNat_pos_and_factor isOpen_ball hP0_d (mem_ball_self hR) hcp0 fun h0 => by
        have hpt : p + (ρ : ℂ) ∈ sphere p ρ := by simp [abs_of_pos hρ]
        exact hsph_p _ hpt (holomorphic_c1_eq_zero_of_eventuallyEq isOpen_ball
          (convex_ball p R).isPreconnected hP0_d (mem_ball_self hR) h0 _
          (closedBall_subset_ball hρR (sphere_subset_closedBall hpt)))).1
    have hpos_u : 0 < ∑ a ∈ hfu.toFinset, ordNat (fun w => comp zp (u, w)) a := by
      rw [hsum_eq u hu hfu hf0]
      exact lt_of_lt_of_le Nat.zero_lt_one (le_trans hpos0
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (hf0.mem_toFinset.mpr ⟨mem_ball_self hρ, hcp0⟩)))
    obtain ⟨w, hw⟩ := Finset.nonempty_of_ne_empty (s := hfu.toFinset)
      (fun he => by rw [he, Finset.sum_empty] at hpos_u; omega)
    obtain ⟨hwb, hcw⟩ := hfu.mem_toFinset.mp hw
    have hwR : dist w p < R := lt_trans hwb hρR
    have hR1 : R ≤ ‖p‖ - r₂ / 3 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hR2 : R ≤ r₂ - ‖p‖ := le_trans (min_le_right _ _) (min_le_right _ _)
    refine ⟨w, ?_, ?_, (hcomp_iff zp (hprod ⟨ball_subset_ball hδ₂R hu, mem_ball.mpr hwR⟩)).mpr hcw⟩
    · have := norm_sub_norm_le p w; rw [dist_eq_norm, norm_sub_rev] at hwR; linarith
    · have := norm_sub_norm_le w p; rw [dist_eq_norm] at hwR; linarith
  obtain ⟨δ₂, hδ₂, hpersist⟩ := hδ₂_ex
  set δ₀ := min δ₁ δ₂
  have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  -- Step 3: Total multiplicity `M(u)` on `ball 0 r₂` is well-defined and locally constant on
  -- `U₀ = {u ∈ ball 0 δ₀ | u ≠ 0}` (connected!)
  let U₀ : Set ℂ := {u : ℂ | u ∈ ball (0 : ℂ) δ₀ ∧ u ≠ 0}
  have hU₀_open : IsOpen U₀ := isOpen_ball.inter isOpen_ne
  have hU₀_conn : IsPreconnected U₀ := by
    have hto : ∀ x : ℂ, ‖x‖ < δ₀ → x ≠ 0 →
        JoinedIn U₀ (((δ₀ / 2 : ℝ) : ℂ)) x := fun x hx1 hx2 => by
      -- First rotate `δ₀ / 2` to `(δ₀ / 2) * exp(arg x * I)`, then scale radially to `x`
      have hrot : JoinedIn U₀ (((δ₀ / 2 : ℝ) : ℂ))
          (((δ₀ / 2 : ℝ) : ℂ) * exp ((arg x : ℂ) * I)) :=
        ⟨{ toFun := fun t : Icc (0 : ℝ) 1 =>
             ((δ₀ / 2 : ℝ) : ℂ) * exp (((t : ℝ) : ℂ) * (arg x : ℂ) * I)
           continuous_toFun := by fun_prop
           source' := by simp
           target' := by simp },
         fun t => by
           refine ⟨?_, mul_ne_zero (ofReal_ne_zero.mpr (by linarith)) (exp_ne_zero _)⟩
           change ((δ₀ / 2 : ℝ) : ℂ) * exp (((t : ℝ) : ℂ) * (arg x : ℂ) * I) ∈ _
           rw [mem_ball_zero_iff, norm_mul, show ((t.1 : ℂ) * (arg x : ℂ) * I) =
             ((t.1 * arg x : ℝ) : ℂ) * I by push_cast; ring,
             norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
           linarith⟩
      have hrad : JoinedIn U₀ (((δ₀ / 2 : ℝ) : ℂ) * exp ((arg x : ℂ) * I)) x :=
        ⟨{ toFun := fun t : Icc (0 : ℝ) 1 =>
             (((1 - t.1) * (δ₀ / 2) + t.1 * ‖x‖ : ℝ) : ℂ) * exp ((arg x : ℂ) * I)
           continuous_toFun := by fun_prop
           source' := by simp
           target' := by simp [norm_mul_exp_arg_mul_I x] },
         fun t => by
           have hrp : 0 < (1 - t.1) * (δ₀ / 2) + t.1 * ‖x‖ := by
             have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx2
             have ht0 : 0 ≤ t.1 := t.2.1; have ht1 : t.1 ≤ 1 := t.2.2
             by_cases h : t.1 ≤ 1 / 2
             · nlinarith
             · nlinarith
           have hrl : (1 - t.1) * (δ₀ / 2) + t.1 * ‖x‖ < δ₀ := by
             have ht0 : 0 ≤ t.1 := t.2.1; have ht1 : t.1 ≤ 1 := t.2.2
             by_cases h0 : t.1 = 0
             · rw [h0]; linarith
             · have htp : 0 < t.1 := lt_of_le_of_ne ht0 (Ne.symm h0)
               linarith [mul_lt_mul_of_pos_left hx1 htp,
                 mul_le_mul_of_nonneg_left (half_le_self hδ₀.le) (sub_nonneg.mpr ht1)]
           refine ⟨?_, mul_ne_zero (ofReal_ne_zero.mpr hrp.ne') (exp_ne_zero _)⟩
           change (((1 - t.1) * (δ₀ / 2) + t.1 * ‖x‖ : ℝ) : ℂ) * exp ((arg x : ℂ) * I) ∈ _
           rw [mem_ball_zero_iff, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
             Real.norm_of_nonneg hrp.le]
           exact hrl⟩
      exact hrot.trans hrad
    have hpc : IsPathConnected U₀ :=
      ⟨((δ₀ / 2 : ℝ) : ℂ), ⟨by simp [abs_of_pos hδ₀, half_lt_self hδ₀],
        ofReal_ne_zero.mpr (half_pos hδ₀).ne'⟩,
        fun {b} hb => hto b (mem_ball_zero_iff.mp hb.1) hb.2⟩
    exact hpc.isConnected.isPreconnected
  -- No slice `w ↦ comp z (u, w)` vanishes locally for `u ∈ U₀` and `w ∈ closedBall 0 r₂`
  have hslice_not_zero : ∀ u ∈ U₀, ∀ w ∈ closedBall (0 : ℂ) r₂,
      ¬ (∀ᶠ ζ in nhds w, (u, ζ) ∈ zeroComp F idx) := by
    intro u ⟨hu1, hu2⟩ w₀ hw₀ hev
    let S : Set ℂ := {w ∈ closedBall (0 : ℂ) r₂ | ∀ᶠ ζ in nhds w, (u, ζ) ∈ zeroComp F idx}
    -- Extend to `ball 0 (r₂ + 1)` (connected open!)
    let T : Set ℂ := {w ∈ ball (0 : ℂ) (r₂ + 1) | ∀ᶠ ζ in nhds w, (u, ζ) ∈ zeroComp F idx}
    have hT_open : IsOpen T := by
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨hw, hfw⟩
      filter_upwards [isOpen_ball.mem_nhds hw, hfw.eventually_nhds] with ζ hζ hfζ using ⟨hζ, hfζ⟩
    have hTC_open : IsOpen (ball (0 : ℂ) (r₂ + 1) \ T) := by
      rw [isOpen_iff_mem_nhds]
      rintro w ⟨hw, hwn⟩
      let z : WType := ⟨(u, w), fun h => hu2 (congrArg Prod.fst h)⟩
      filter_upwards [isOpen_ball.mem_nhds hw, ball_mem_nhds w (locRad_pos F z)] with ζ hζ1 hζ2
      refine ⟨hζ1, fun ⟨_, hfζ⟩ => hwn ⟨hw, ?_⟩⟩
      have hfd : DifferentiableOn ℂ (fun ξ => comp z (u, ξ)) (ball w (locRad F z)) := fun ξ hξ =>
        ((hcomp_diff z _ (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ))).differentiableAt
          (isOpen_ball.mem_nhds (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ)))).comp ξ
          (differentiableAt_const u |>.prodMk differentiableAt_id) |>.differentiableWithinAt
      have hfz : (fun ξ => comp z (u, ξ)) =ᶠ[nhds ζ] 0 := by
        filter_upwards [isOpen_ball.mem_nhds hζ2, hfζ] with ξ hξ hD
          using (hcomp_iff z (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ))).mp hD
      have hall := holomorphic_c1_eq_zero_of_eventuallyEq isOpen_ball
        (convex_ball w (locRad F z)).isPreconnected hfd hζ2 hfz
      filter_upwards [ball_mem_nhds w (locRad_pos F z)] with ξ hξ
        using (hcomp_iff z (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ))).mpr (hall ξ hξ)
    have hpt : (r₂ : ℂ) ∈ sphere (0 : ℂ) r₂ := by simp [abs_of_pos hr₂_pos]
    have hpt_b : (r₂ : ℂ) ∈ ball (0 : ℂ) (r₂ + 1) := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr₂_pos.le]; linarith
    have hpt_nT : (r₂ : ℂ) ∉ T := fun ⟨_, hf⟩ =>
      hsph_disj u (ball_subset_ball (min_le_left _ _) hu1) _ hpt hf.self_of_nhds
    obtain ⟨x, _, hxT, hxC⟩ := (convex_ball (0 : ℂ) (r₂ + 1)).isPreconnected T
      (ball 0 (r₂ + 1) \ T) hT_open hTC_open
      (fun y hy => by by_cases h : y ∈ T; exact Or.inl h; exact Or.inr ⟨hy, h⟩)
      ⟨w₀, closedBall_subset_ball (by linarith) hw₀,
        ⟨closedBall_subset_ball (by linarith) hw₀, hev⟩⟩
      ⟨r₂, hpt_b, ⟨hpt_b, hpt_nT⟩⟩
    exact hxC.2 hxT
  -- Finiteness of `Z(u) = {w ∈ ball 0 r₂ | (u, w) ∈ zeroComp F idx}` for every `u ∈ U₀`
  have hZu_fin : ∀ u ∈ U₀, {w ∈ ball (0 : ℂ) r₂ | (u, w) ∈ zeroComp F idx}.Finite := by
    intro u hu
    have heq : {w ∈ ball (0 : ℂ) r₂ | (u, w) ∈ zeroComp F idx} =
        {w ∈ closedBall (0 : ℂ) r₂ | (u, w) ∈ zeroComp F idx} := by
      ext w; simp only [mem_ball, mem_closedBall]
      refine ⟨fun ⟨h1, h2⟩ => ⟨h1.le, h2⟩, fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h1 fun he =>
        (hsph_disj u (ball_subset_ball (min_le_left _ _) hu.1) w (mem_sphere.mpr he) h2).elim, h2⟩⟩
    rw [heq]
    have hK : IsCompact {w ∈ closedBall (0 : ℂ) r₂ | (u, w) ∈ zeroComp F idx} := by
      refine isCompact_of_isClosed_isBounded ?_ (isBounded_closedBall.subset (sep_subset _ _))
      rw [← isSeqClosed_iff_isClosed]
      intro seq w hmem hlim
      refine ⟨isClosed_closedBall.isSeqClosed (fun n => (hmem n).1) hlim, ?_⟩
      by_contra hwn
      have hev := ((Continuous.prodMk_right u).tendsto w |>.comp hlim).eventually
        ((isOpen_punctC2_diff_zeroComp F idx).mem_nhds
          ⟨fun h => hu.2 (congrArg Prod.fst h), hwn⟩)
      obtain ⟨n, hn⟩ := hev.exists
      exact hn.2 (hmem n).2
    refine hK.finite ?_
    refine ⟨discreteTopology_iff_isOpen_singleton.mpr ?_⟩
    rintro ⟨w, hw1, hw2⟩
    let z : WType := ⟨(u, w), fun h => hu.2 (congrArg Prod.fst h)⟩
    have hfd : DifferentiableOn ℂ (fun ξ => comp z (u, ξ)) (ball w (locRad F z)) := fun ξ hξ =>
      ((hcomp_diff z _ (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ))).differentiableAt
        (isOpen_ball.mem_nhds (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ)))).comp ξ
        (differentiableAt_const u |>.prodMk differentiableAt_id) |>.differentiableWithinAt
    rcases (hfd.analyticAt (ball_mem_nhds w (locRad_pos F z))).eventually_eq_zero_or_eventually_ne_zero
      with h0 | hne
    · exfalso; refine hslice_not_zero u hu w hw1 ?_
      filter_upwards [ball_mem_nhds w (locRad_pos F z), h0] with ξ hξ hc0
        using (hcomp_iff z (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ))).mpr hc0
    · rw [eventually_nhdsWithin_iff] at hne
      obtain ⟨ρ, hρ, hρne⟩ := Metric.eventually_nhds_iff.mp hne
      refine isOpen_induced_iff.mpr ⟨ball w (min ρ (locRad F z)), isOpen_ball, ?_⟩
      ext ⟨ζ, _, hζD⟩
      simp only [mem_preimage, mem_ball, mem_singleton_iff, Subtype.mk.injEq]
      refine ⟨fun hd => by
        by_contra hne'
        exact hρne (lt_of_lt_of_le hd (min_le_left _ _)) hne'
          ((hcomp_iff z (by rw [mem_ball, Prod.dist_eq]
                            rw [dist_self]
                            exact max_lt (locRad_pos F _) (lt_of_lt_of_le hd (min_le_right _ _)))).mp hζD),
        fun he => by subst he; exact mem_ball_self (lt_min hρ (locRad_pos F z))⟩
  -- Pointwise multiplicity `ptMult u w` (independent of chart choice!)
  let ptMult : ℂ → ℂ → ℕ := fun u w =>
    if hu : u ≠ 0 then
      ordNat (fun ξ => comp ⟨(u, w), fun h => hu (congrArg Prod.fst h)⟩ (u, ξ)) w
    else 0
  have hptMult_chart : ∀ {u w : ℂ} (hu : u ≠ 0) (z : WType),
      (u, w) ∈ ball z.1 (locRad F z) →
      ptMult u w = ordNat (fun ξ => comp z (u, ξ)) w := by
    intro u w hu z hmem
    let zw : WType := ⟨(u, w), fun h => hu (congrArg Prod.fst h)⟩
    simp only [ptMult, dif_pos hu, ordNat]
    obtain ⟨δ, φ, hδ, _, _, hφ_d, hφ_ne, hφ_eq⟩ :=
      locVec_equivariant F z zw 0 hmem (by rw [gRaw_zero]; exact mem_ball_self (locRad_pos F zw))
    have hcomp_eq : ∀ ξ ∈ ball w δ, comp z (u, ξ) = φ (u, ξ) * comp zw (u, ξ) := by
      intro ξ hξ
      have hb : (u, ξ) ∈ ball (u, w) δ := by rw [mem_ball, Prod.dist_eq]; simpa using hξ
      have h0 := hφ_eq (u, ξ) hb; simp only [gRaw_zero] at h0
      cases idx <;> simp only [comp, Bool.false_eq_true, ↓reduceIte]
      · exact congrArg Prod.fst h0
      · exact congrArg Prod.snd h0
    have hφ_an : AnalyticAt ℂ (fun ξ => φ (u, ξ)) w := by
      have hd : DifferentiableOn ℂ (fun ξ => φ (u, ξ)) (ball w δ) := fun ξ hξ => by
        have hb : (u, ξ) ∈ ball (u, w) δ := by rw [mem_ball, Prod.dist_eq]; simpa using hξ
        exact ((hφ_d _ hb).differentiableAt (isOpen_ball.mem_nhds hb)).comp ξ
          (differentiableAt_const u |>.prodMk differentiableAt_id) |>.differentiableWithinAt
      exact hd.analyticAt (ball_mem_nhds w hδ)
    have hzw_an : AnalyticAt ℂ (fun ξ => comp zw (u, ξ)) w := by
      have hd : DifferentiableOn ℂ (fun ξ => comp zw (u, ξ)) (ball w (locRad F zw)) := fun ξ hξ => by
        have hb : (u, ξ) ∈ ball zw.1 (locRad F zw) := by
          rw [mem_ball, Prod.dist_eq, dist_self]; exact max_lt (locRad_pos F _) (mem_ball.mp hξ)
        exact ((hcomp_diff zw _ hb).differentiableAt (isOpen_ball.mem_nhds hb)).comp ξ
          (differentiableAt_const u |>.prodMk differentiableAt_id) |>.differentiableWithinAt
      exact hd.analyticAt (ball_mem_nhds w (locRad_pos F zw))
    have hev : (fun ξ => comp z (u, ξ)) =ᶠ[nhds w]
        fun ξ => φ (u, ξ) * comp zw (u, ξ) :=
      eventually_of_mem (ball_mem_nhds w hδ) hcomp_eq
    have hord_φ : analyticOrderAt (fun ξ => φ (u, ξ)) w = 0 :=
      hφ_an.analyticOrderAt_eq_zero.mpr (hφ_ne (u, w) (mem_ball_self hδ))
    have hmul := analyticOrderAt_mul hφ_an hzw_an
    change analyticOrderAt (fun ξ => φ (u, ξ) * comp zw (u, ξ)) w = _ at hmul
    rw [analyticOrderAt_congr hev, hmul, hord_φ, zero_add]
  have hptMult_pos : ∀ u ∈ U₀, ∀ w ∈ ball (0 : ℂ) r₂, (u, w) ∈ zeroComp F idx →
      1 ≤ ptMult u w := by
    intro u hu w hwb hwD
    let zw : WType := ⟨(u, w), fun h => hu.2 (congrArg Prod.fst h)⟩
    simp only [ptMult, dif_pos hu.2]
    have hd : DifferentiableOn ℂ (fun ξ => comp zw (u, ξ)) (ball w (locRad F zw)) := fun ξ hξ => by
      have hb : (u, ξ) ∈ ball zw.1 (locRad F zw) := by
        rw [mem_ball, Prod.dist_eq, dist_self]; exact max_lt (locRad_pos F zw) (mem_ball.mp hξ)
      exact ((hcomp_diff zw _ hb).differentiableAt (isOpen_ball.mem_nhds hb)).comp ξ
        (differentiableAt_const u |>.prodMk differentiableAt_id) |>.differentiableWithinAt
    exact (ordNat_pos_and_factor isOpen_ball hd (mem_ball_self (locRad_pos F zw))
      ((hcomp_iff zw (mem_ball_self (locRad_pos F zw))).mp hwD)
      fun h0 => hslice_not_zero u hu w (ball_subset_closedBall hwb) <| by
        filter_upwards [ball_mem_nhds w (locRad_pos F zw), h0] with ξ hξ hc
          using (hcomp_iff zw (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ))).mpr hc).1
  classical
  let totMult : ℂ → ℕ := fun u =>
    if hu : u ∈ U₀ then ∑ w ∈ (hZu_fin u hu).toFinset, ptMult u w else 0
  -- Local constancy of `totMult` on `U₀`!
  have htot_loc : ∀ u₀ ∈ U₀, ∀ᶠ u in nhds u₀, totMult u = totMult u₀ := by
    intro u₀ hu₀
    classical
    set Z₀ := (hZu_fin u₀ hu₀).toFinset
    -- Choose pairwise disjoint discs `ball w (ρ w) ⊆ ball 0 r₂` for each `w ∈ Z₀`
    have hsep_rad : ∃ ρ : ℂ → ℝ, ∀ w ∈ Z₀,
        let zw : WType := ⟨(u₀, w), fun h => hu₀.2 (congrArg Prod.fst h)⟩
        0 < ρ w ∧ ρ w < locRad F zw ∧ ball w (ρ w) ⊆ ball 0 r₂ ∧
        (∀ w' ∈ Z₀, w' ≠ w → Disjoint (ball w (ρ w)) (ball w' (ρ w'))) ∧
        (∀ ζ ∈ closedBall w (ρ w), ζ ≠ w → (u₀, ζ) ∉ zeroComp F idx) := by
      -- For each `w ∈ Z₀`, choose `ρ w < (1/3) min_{w' ≠ w} dist w w'` and `< min(locRad, r₂ - ‖w‖)`
      have hsingle : ∀ w ∈ Z₀, ∃ rw : ℝ,
          let zw : WType := ⟨(u₀, w), fun h => hu₀.2 (congrArg Prod.fst h)⟩
          0 < rw ∧ rw < locRad F zw ∧ ball w rw ⊆ ball 0 r₂ ∧
          (∀ w' ∈ Z₀, w' ≠ w → rw < dist w w' / 2) ∧
          (∀ ζ ∈ closedBall w rw, ζ ≠ w → (u₀, ζ) ∉ zeroComp F idx) := by
        intro w hw
        have hw' := (hZu_fin u₀ hu₀).mem_toFinset.mp hw
        let zw : WType := ⟨(u₀, w), fun h => hu₀.2 (congrArg Prod.fst h)⟩
        have hfd : DifferentiableOn ℂ (fun ξ => comp zw (u₀, ξ)) (ball w (locRad F zw)) :=
          fun ξ hξ =>
            ((hcomp_diff zw _ (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ))).differentiableAt
              (isOpen_ball.mem_nhds (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ)))).comp ξ
              (differentiableAt_const u₀ |>.prodMk differentiableAt_id) |>.differentiableWithinAt
        have hiso : ∃ r_i > (0 : ℝ), ∀ ζ ∈ ball w r_i, ζ ≠ w → (u₀, ζ) ∉ zeroComp F idx := by
          rcases (hfd.analyticAt (ball_mem_nhds w (locRad_pos F zw))).eventually_eq_zero_or_eventually_ne_zero
            with h0 | hne
          · exfalso; refine hslice_not_zero u₀ hu₀ w (ball_subset_closedBall hw'.1) ?_
            filter_upwards [ball_mem_nhds w (locRad_pos F zw), h0] with ξ hξ hc
              using (hcomp_iff zw (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (mem_ball.mp hξ))).mpr hc
          · rw [eventually_nhdsWithin_iff] at hne
            obtain ⟨ri, hri, hrine⟩ := Metric.eventually_nhds_iff.mp hne
            refine ⟨min ri (locRad F zw), lt_min hri (locRad_pos F zw), fun ζ hζ hne' hD =>
              hrine (lt_of_lt_of_le hζ (min_le_left _ _)) hne'
                ((hcomp_iff zw (by rw [mem_ball, Prod.dist_eq]; exact max_lt (by rw [dist_self]; exact locRad_pos F _) (lt_of_lt_of_le hζ (min_le_right _ _)))).mp hD)⟩
        obtain ⟨ri, hri, hri_iso⟩ := hiso
        have hsep : ∃ rs > (0 : ℝ), ∀ w' ∈ Z₀, w' ≠ w → rs < dist w w' / 2 := by
          by_cases he : Z₀.erase w = ∅
          · refine ⟨1, zero_lt_one, fun w' hw' hne =>
              False.elim (Finset.notMem_empty w' (he ▸ Finset.mem_erase.mpr ⟨hne, hw'⟩))⟩
          · obtain ⟨w₁, hw₁, hmin⟩ := Finset.exists_min_image (Z₀.erase w)
              (fun w' => dist w w' / 3) (Finset.nonempty_iff_ne_empty.mpr he)
            have hw₁_pos : 0 < dist w w₁ / 3 :=
              div_pos (dist_pos.mpr (Finset.ne_of_mem_erase hw₁).symm) (by norm_num)
            refine ⟨dist w w₁ / 3, hw₁_pos, fun w' hw' hne => ?_⟩
            have hle := hmin w' (Finset.mem_erase.mpr ⟨hne, hw'⟩)
            have hdp : 0 < dist w w' := dist_pos.mpr hne.symm
            linarith
        obtain ⟨rs, hrs, hrs_lt⟩ := hsep
        have hrem : 0 < r₂ - ‖w‖ := sub_pos.mpr (by simpa using hw'.1)
        set rw := min (min (locRad F zw / 2) (r₂ - ‖w‖)) (min (ri / 2) rs)
        have hrw : 0 < rw := lt_min (lt_min (half_pos (locRad_pos F zw)) hrem)
          (lt_min (half_pos hri) hrs)
        refine ⟨rw, hrw,
          lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _))
            (half_lt_self (locRad_pos F zw)),
          fun ζ hζ => by
            rw [mem_ball_zero_iff]
            have h1 : dist ζ w < r₂ - ‖w‖ :=
              lt_of_lt_of_le hζ (le_trans (min_le_left _ _) (min_le_right _ _))
            have := norm_sub_norm_le ζ w; rw [dist_eq_norm] at h1; linarith,
          fun w' hw' hne => lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _))
            (hrs_lt w' hw' hne),
          fun ζ hζ hne => hri_iso ζ (lt_of_le_of_lt hζ
            (lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hri))) hne⟩
      refine ⟨fun w => if hw : w ∈ Z₀ then Classical.choose (hsingle w hw) else 0, fun w hw => ?_⟩
      simp only [dif_pos hw]
      have hs := Classical.choose_spec (hsingle w hw)
      refine ⟨hs.1, hs.2.1, hs.2.2.1, fun w' hw' hne => ?_, hs.2.2.2.2⟩
      simp only [dif_pos hw']
      have hs' := Classical.choose_spec (hsingle w' hw')
      refine Metric.ball_disjoint_ball ?_
      have h1 := hs.2.2.2.1 w' hw' hne
      have h2 := hs'.2.2.2.1 w hw hne.symm
      rw [dist_comm w' w] at h2; linarith
    obtain ⟨ρ, hρ⟩ := hsep_rad
    -- On each `w ∈ Z₀`, parametric order constancy gives `η_w > 0`
    have hloc_w : ∀ w ∈ Z₀, ∃ η > (0 : ℝ), ∀ u ∈ ball u₀ η, u ∈ U₀ →
        ∀ (hfu : {ζ ∈ ball w (ρ w) | (u, ζ) ∈ zeroComp F idx}.Finite),
          ∑ a ∈ hfu.toFinset, ptMult u a = ptMult u₀ w := by
      intro w hw
      obtain ⟨hρ1, hρ2, _, _, hρ5⟩ := hρ w hw
      let zw : WType := ⟨(u₀, w), fun h => hu₀.2 (congrArg Prod.fst h)⟩
      set R := locRad F zw
      have hR : 0 < R := locRad_pos F zw
      have hprod : ball u₀ R ×ˢ ball w R ⊆ ball zw.1 R := fun ⟨u, ζ⟩ ⟨hu, hζ⟩ => by
        rw [mem_ball, Prod.dist_eq]; exact max_lt hu hζ
      have hsph_w : ∀ ζ ∈ sphere w (ρ w), comp zw (u₀, ζ) ≠ 0 := fun ζ hζ hc0 =>
        hρ5 ζ (sphere_subset_closedBall hζ)
          (fun he => by have := mem_sphere.mp hζ; rw [he, dist_self] at this; linarith)
          ((hcomp_iff zw (hprod ⟨mem_ball_self hR, by rw [mem_ball, mem_sphere.mp hζ]; exact hρ2⟩)).mpr hc0)
      obtain ⟨η, hη, hηR, _, hsum⟩ :=
        parametric_sum_orders_eq hR hρ1 hρ2 ((hcomp_diff zw).mono hprod) hsph_w
      refine ⟨η, hη, fun u hu huU hfu => ?_⟩
      have hfu' : {ζ ∈ ball w (ρ w) | comp zw (u, ζ) = 0}.Finite :=
        hfu.subset fun ζ ⟨h1, h2⟩ => ⟨h1,
          (hcomp_iff zw (hprod ⟨lt_of_lt_of_le hu hηR, lt_trans h1 hρ2⟩)).mpr h2⟩
      have hfs_eq : hfu.toFinset = hfu'.toFinset := by
        ext ζ; simp only [Finite.mem_toFinset]
        exact and_congr_right fun h1 => hcomp_iff zw (hprod ⟨lt_of_lt_of_le hu hηR, lt_trans h1 hρ2⟩)
      have hf0' : {ζ ∈ ball w (ρ w) | comp zw (u₀, ζ) = 0}.Finite :=
        (Set.finite_singleton w).subset fun ζ ⟨h1, h2⟩ => by
          by_contra hne
          exact hρ5 ζ (ball_subset_closedBall h1) hne
            ((hcomp_iff zw (hprod ⟨mem_ball_self hR, lt_trans h1 hρ2⟩)).mpr h2)
      have hf0_eq : hf0'.toFinset = {w} := by
        ext ζ; simp only [Finite.mem_toFinset, Finset.mem_singleton]
        refine ⟨fun ⟨h1, h2⟩ => by
          by_contra hne
          exact hρ5 ζ (ball_subset_closedBall h1) hne
            ((hcomp_iff zw (hprod ⟨mem_ball_self hR, lt_trans h1 hρ2⟩)).mpr h2),
          fun he => by
            subst he
            exact ⟨mem_ball_self hρ1, (hcomp_iff zw (mem_ball_self hR)).mp
              ((hZu_fin u₀ hu₀).mem_toFinset.mp hw).2⟩⟩
      calc ∑ a ∈ hfu.toFinset, ptMult u a
          = ∑ a ∈ hfu'.toFinset, ordNat (fun ξ => comp zw (u, ξ)) a := by
              rw [hfs_eq]
              refine Finset.sum_congr rfl fun a ha => ?_
              have ha1 := (hfu'.mem_toFinset.mp ha).1
              exact hptMult_chart huU.2 zw (hprod ⟨lt_of_lt_of_le hu hηR, lt_trans ha1 hρ2⟩)
        _ = ∑ a ∈ hf0'.toFinset, ordNat (fun ξ => comp zw (u₀, ξ)) a := hsum u hu hfu' hf0'
        _ = ordNat (fun ξ => comp zw (u₀, ξ)) w := by rw [hf0_eq, Finset.sum_singleton]
        _ = ptMult u₀ w := by dsimp only [ptMult]; rw [dif_pos hu₀.2]
    -- Compact complement `K = closedBall 0 r₂ \ ⋃_{w ∈ Z₀} ball w (ρ w)` has no zeros for `u` near `u₀`
    let K : Set ℂ := closedBall 0 r₂ \ ⋃ w ∈ Z₀, ball w (ρ w)
    have hK_comp : IsCompact K :=
      (isCompact_closedBall 0 r₂).diff (isOpen_biUnion fun _ _ => isOpen_ball)
    have hK_disj : ∃ ηK > (0 : ℝ), ∀ u ∈ ball u₀ ηK, ∀ ζ ∈ K, (u, ζ) ∉ zeroComp F idx := by
      by_contra hno; push Not at hno
      choose u hu ζ hζ hD using fun n : ℕ => hno (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨ζ_l, hζ_l, φ, hφ_m, hφ_l⟩ := hK_comp.isSeqCompact hζ
      have hu_l : Tendsto (u ∘ φ) atTop (nhds u₀) := by
        refine Metric.tendsto_atTop.mpr fun ε hε => ?_
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn => lt_trans (mem_ball.mp (hu (φ n))) (lt_of_le_of_lt
          (one_div_le_one_div_of_le (Nat.cast_add_one_pos N)
            (by exact_mod_cast Nat.succ_le_succ (le_trans hn (hφ_m.id_le n)))) hN)⟩
      have hnot : (u₀, ζ_l) ∉ zeroComp F idx := fun h => by
        rcases lt_or_eq_of_le (mem_closedBall.mp hζ_l.1) with hlt | heq
        · have hmem : ζ_l ∈ Z₀ := (hZu_fin u₀ hu₀).mem_toFinset.mpr ⟨hlt, h⟩
          exact hζ_l.2 (mem_biUnion hmem (mem_ball_self (hρ ζ_l hmem).1))
        · exact hsph_disj u₀ (ball_subset_ball (min_le_left _ _) hu₀.1) ζ_l (mem_sphere.mpr heq) h
      have hev := (hu_l.prodMk_nhds hφ_l).eventually
        ((isOpen_punctC2_diff_zeroComp F idx).mem_nhds
          ⟨fun h => hu₀.2 (congrArg Prod.fst h), hnot⟩)
      obtain ⟨n, hn⟩ := hev.exists
      exact hn.2 (hD (φ n))
    obtain ⟨ηK, hηK, hK_no⟩ := hK_disj
    have hfin_ev : ∀ᶠ u in nhds u₀, ∀ w ∈ Z₀, u ∈ U₀ →
        ∀ (hfu : {ζ ∈ ball w (ρ w) | (u, ζ) ∈ zeroComp F idx}.Finite),
          ∑ a ∈ hfu.toFinset, ptMult u a = ptMult u₀ w := by
      rw [Filter.eventually_all_finset]
      intro w hw
      obtain ⟨η, hη, hηw⟩ := hloc_w w hw
      exact eventually_of_mem (ball_mem_nhds u₀ hη) hηw
    filter_upwards [hU₀_open.mem_nhds hu₀, ball_mem_nhds u₀ hηK, hfin_ev] with u huU huK hall
    simp only [totMult, dif_pos huU, dif_pos hu₀]
    -- Partition `(hZu_fin u huU).toFinset` into `biUnion` over `w ∈ Z₀`
    let part : ℂ → Finset ℂ := fun w =>
      (hZu_fin u huU).toFinset.filter (fun a => a ∈ ball w (ρ w))
    have hbiu : (hZu_fin u huU).toFinset = Z₀.biUnion part := by
      ext a; simp only [Finset.mem_biUnion, part, Finset.mem_filter, Finite.mem_toFinset,
]
      refine ⟨fun ⟨ha1, ha2⟩ => ?_, fun ⟨w, _, ⟨ha1, ha2⟩, _⟩ => ⟨ha1, ha2⟩⟩
      have hnotK : a ∉ K := fun haK => hK_no u huK a haK ha2
      have : a ∈ ⋃ w ∈ Z₀, ball w (ρ w) := by
        by_contra hnu; exact hnotK ⟨ball_subset_closedBall ha1, hnu⟩
      simp only [mem_iUnion] at this
      obtain ⟨w, hw, haw⟩ := this
      exact ⟨w, hw, ⟨ha1, ha2⟩, haw⟩
    have hdisj : (Z₀ : Set ℂ).PairwiseDisjoint part := fun w₁ hw₁ w₂ hw₂ hne =>
      Finset.disjoint_left.mpr fun a ha₁ ha₂ =>
        Set.disjoint_left.mp ((hρ w₁ hw₁).2.2.2.1 w₂ hw₂ hne.symm)
          (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2
    rw [hbiu, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hfu : {ζ ∈ ball w (ρ w) | (u, ζ) ∈ zeroComp F idx}.Finite :=
      (hZu_fin u huU).subset fun ζ ⟨h1, h2⟩ => ⟨(hρ w hw).2.2.1 h1, h2⟩
    have hpeq : part w = hfu.toFinset := by
      ext a; simp only [part, Finset.mem_filter, Finite.mem_toFinset]
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h3, h2⟩ => ⟨⟨(hρ w hw).2.2.1 h3, h2⟩, h3⟩⟩
    rw [hpeq]
    exact hall w hw huU hfu
  -- Connectedness of `U₀` forces `totMult u = M₀` for all `u ∈ U₀`
  let u_base : ℂ := ((δ₀ / 2 : ℝ) : ℂ)
  have hub : u_base ∈ U₀ :=
    ⟨by simp [u_base, abs_of_pos hδ₀, half_lt_self hδ₀],
     ofReal_ne_zero.mpr (by linarith)⟩
  set M₀ : ℕ := totMult u_base
  have htot_const : ∀ u ∈ U₀, totMult u = M₀ := by
    let S : Set ℂ := {u ∈ U₀ | totMult u = M₀}
    have hSo : IsOpen S := by
      rw [isOpen_iff_mem_nhds]
      rintro u ⟨hu, he⟩
      filter_upwards [hU₀_open.mem_nhds hu, htot_loc u hu] with v hv hve using ⟨hv, hve.trans he⟩
    have hSCo : IsOpen (U₀ \ S) := by
      rw [isOpen_iff_mem_nhds]
      rintro u ⟨hu, hne⟩
      filter_upwards [hU₀_open.mem_nhds hu, htot_loc u hu] with v hv hve
        using ⟨hv, fun ⟨_, he⟩ => hne ⟨hu, hve.symm.trans he⟩⟩
    intro u hu
    by_contra hne
    obtain ⟨x, _, hxS, hxC⟩ := hU₀_conn S (U₀ \ S) hSo hSCo
      (fun y hy => by by_cases h : y ∈ S; exact Or.inl h; exact Or.inr ⟨hy, h⟩)
      ⟨u_base, hub, ⟨hub, rfl⟩⟩ ⟨u, hu, ⟨hu, fun ⟨_, he⟩ => hne he⟩⟩
    exact hxC.2 hxS
  -- Step 4: Pigeonhole contradiction at `u_* = 2^(-M₀) * (δ₀ / 2)`!
  set u_star : ℂ := (((δ₀ / 2) / (2 : ℝ) ^ M₀ : ℝ) : ℂ)
  have hus_pos : 0 < (δ₀ / 2) / (2 : ℝ) ^ M₀ := by positivity
  have hus_lt : (δ₀ / 2) / (2 : ℝ) ^ M₀ < δ₀ := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ M₀ := one_le_pow₀ (by norm_num)
    exact lt_of_le_of_lt (div_le_self (by linarith) h1) (half_lt_self hδ₀)
  have hus : u_star ∈ U₀ :=
    ⟨by rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hus_pos.le]; exact hus_lt,
     ofReal_ne_zero.mpr hus_pos.ne'⟩
  -- Construct `M₀ + 1` distinct zeros of `zeroComp F idx` on `{u_star} x ball 0 r₂`
  have hpts : ∀ n : Fin (M₀ + 1), ∃ wn : ℂ,
      r₂ / (3 : ℝ) ^ ((n : ℕ) + 1) < ‖wn‖ ∧
      ‖wn‖ < r₂ / (3 : ℝ) ^ (n : ℕ) ∧
      (u_star, wn) ∈ zeroComp F idx := by
    intro n
    have h2n : (2 : ℂ) ^ (n : ℕ) * u_star ∈ ball (0 : ℂ) δ₂ := by
      rw [mem_ball_zero_iff, norm_mul, norm_pow, Complex.norm_ofNat, norm_real,
        Real.norm_of_nonneg hus_pos.le]
      have hle : (2 : ℝ) ^ (n : ℕ) ≤ (2 : ℝ) ^ M₀ :=
        pow_le_pow_right₀ (by norm_num) (Nat.lt_succ_iff.mp n.2)
      calc (2 : ℝ) ^ (n : ℕ) * (δ₀ / 2 / (2 : ℝ) ^ M₀)
          ≤ (2 : ℝ) ^ M₀ * (δ₀ / 2 / (2 : ℝ) ^ M₀) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = δ₀ / 2 := mul_div_cancel₀ _ (by positivity)
        _ < δ₀ := half_lt_self hδ₀
        _ ≤ δ₂ := min_le_right _ _
    obtain ⟨w, hw1, hw2, hwD⟩ := hpersist _ h2n
    refine ⟨(3 : ℂ) ^ (-(n : ℤ)) * w, ?_, ?_, ?_⟩
    · rw [norm_mul, norm_zpow, Complex.norm_ofNat, zpow_neg, zpow_natCast, pow_succ]
      have h3p : (0 : ℝ) < (3 : ℝ) ^ (n : ℕ) := by positivity
      calc r₂ / ((3 : ℝ) ^ (n : ℕ) * 3) = ((3 : ℝ) ^ (n : ℕ))⁻¹ * (r₂ / 3) := by ring
        _ < ((3 : ℝ) ^ (n : ℕ))⁻¹ * ‖w‖ := mul_lt_mul_of_pos_left hw1 (inv_pos.mpr h3p)
    · rw [norm_mul, norm_zpow, Complex.norm_ofNat, zpow_neg, zpow_natCast, div_eq_inv_mul]
      exact mul_lt_mul_of_pos_left hw2 (by positivity)
    · have hne : ((2 : ℂ) ^ (n : ℕ) * u_star, w) ≠ 0 := fun h => by
        have := congrArg Prod.snd h; dsimp at this; rw [this, norm_zero] at hw1; linarith
      have hg := (zeroComp_gRaw_iff F idx (-(n : ℤ)) hne).mpr hwD
      have h1 : (2 : ℂ) ^ (-(n : ℤ)) * ((2 : ℂ) ^ (n : ℕ) * u_star) = u_star := by
        rw [← mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero,
          one_mul]
      simpa [gRaw, h1] using hg
  choose wn hwn_lo hwn_hi hwn_D using hpts
  have hwn_inj : Function.Injective wn := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hle : (3 : ℝ) ^ ((i : ℕ) + 1) ≤ (3 : ℝ) ^ (j : ℕ) :=
        pow_le_pow_right₀ (by norm_num) hlt
      have h1 : r₂ / (3 : ℝ) ^ (j : ℕ) ≤ r₂ / (3 : ℝ) ^ ((i : ℕ) + 1) :=
        div_le_div_of_nonneg_left hr₂_pos.le (by positivity) hle
      have h2 := hwn_lo i; have h3 := hwn_hi j; rw [hij] at h2; linarith
    · have hle : (3 : ℝ) ^ ((j : ℕ) + 1) ≤ (3 : ℝ) ^ (i : ℕ) :=
        pow_le_pow_right₀ (by norm_num) hgt
      have h1 : r₂ / (3 : ℝ) ^ (i : ℕ) ≤ r₂ / (3 : ℝ) ^ ((j : ℕ) + 1) :=
        div_le_div_of_nonneg_left hr₂_pos.le (by positivity) hle
      have h2 := hwn_lo j; have h3 := hwn_hi i; rw [hij] at h3; linarith
  have hwn_mem : ∀ i : Fin (M₀ + 1), wn i ∈ (hZu_fin u_star hus).toFinset := fun i => by
    refine (hZu_fin u_star hus).mem_toFinset.mpr ⟨?_, hwn_D i⟩
    rw [mem_ball_zero_iff]
    exact lt_of_lt_of_le (hwn_hi i) (div_le_self hr₂_pos.le (one_le_pow₀ (by norm_num)))
  classical
  have hcard : M₀ + 1 ≤ (hZu_fin u_star hus).toFinset.card := by
    calc M₀ + 1 = (Finset.univ.image wn).card := by
          rw [Finset.card_image_of_injective _ hwn_inj, Finset.card_fin]
      _ ≤ (hZu_fin u_star hus).toFinset.card :=
          Finset.card_le_card fun _ hx => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hwn_mem i
  have hle_tot : (hZu_fin u_star hus).toFinset.card ≤ totMult u_star := by
    simp only [totMult, dif_pos hus]
    calc (hZu_fin u_star hus).toFinset.card
        = ∑ _ ∈ (hZu_fin u_star hus).toFinset, 1 := by simp
      _ ≤ ∑ w ∈ (hZu_fin u_star hus).toFinset, ptMult u_star w :=
          Finset.sum_le_sum fun w hw => by
            obtain ⟨h1, h2⟩ := (hZu_fin u_star hus).mem_toFinset.mp hw
            exact hptMult_pos u_star hus w h1 h2
  have heqM := htot_const u_star hus
  omega

/-- The three possible canonical model vector fields on `C^2 \ {0}` for a singular holomorphic
foliation of `HopfM = (C^2 \ {0}) / <(2, 3)>`. -/
inductive FoliationModel : Type
  | horiz : FoliationModel
  | vert : FoliationModel
  | diag : ℂ → FoliationModel

def modelVec : FoliationModel → ℂ × ℂ → ℂ × ℂ
  | .horiz, _ => (1, 0)
  | .vert, _ => (0, 1)
  | .diag c, z => (c * z.1, z.2)

/-- Complete classification theorem: every singular holomorphic foliation `F` on `HopfM` is
everywhere non-singular (`singSet F = ∅`) and everywhere tangent to `horiz`, `vert`, or `diag c`
(`c ≠ 0`). -/
theorem classify_foliation (F : SingularHolomorphicFoliation hopfAtlas) :
    singSet F = ∅ ∧
    ∃ m : FoliationModel,
      (∀ c, m = .diag c → c ≠ 0) ∧
      ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
        ∃ μ : ℂ, μ ≠ 0 ∧ locVec F z u = μ • modelVec m u := by
  -- Check proportionality to a model `m` first; then `singSet F = ∅` follows from no isolated zero!
  suffices hmod : ∃ m : FoliationModel,
      (∀ c, m = .diag c → c ≠ 0) ∧
      ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
        ∃ μ : ℂ, locVec F z u = μ • modelVec m u by
    obtain ⟨m, hmc, hprop⟩ := hmod
    have hnonsing : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z), locVec F z u ≠ 0 := by
      intro z u hu h0
      obtain ⟨ρ, hρ, hiso⟩ := isolated_zeros_locVec F z hu h0
      have hu0 : u ≠ 0 := ball_wRad_ne_zero z (lt_of_lt_of_le hu (locRad_le F z))
      cases m with
      | horiz =>
        have hP : DifferentiableOn ℂ (fun v => (locVec F z v).1) (ball z.1 (locRad F z)) :=
          differentiable_fst.comp_differentiableOn (holomorphic_locVec F z)
        exact holomorphic_c2_no_isolated_zero isOpen_ball hP hu (by simp [h0]) hρ
          fun v hv hd hv1 => by
            obtain ⟨μ, hμ⟩ := hprop z v hv
            have hμ0 : μ = 0 := by simpa [modelVec, hv1] using (congrArg Prod.fst hμ).symm
            exact hiso v hv hd (by simp [hμ, hμ0])
      | vert =>
        have hQ : DifferentiableOn ℂ (fun v => (locVec F z v).2) (ball z.1 (locRad F z)) :=
          differentiable_snd.comp_differentiableOn (holomorphic_locVec F z)
        exact holomorphic_c2_no_isolated_zero isOpen_ball hQ hu (by simp [h0]) hρ
          fun v hv hd hv2 => by
            obtain ⟨μ, hμ⟩ := hprop z v hv
            have hμ0 : μ = 0 := by simpa [modelVec, hv2] using (congrArg Prod.snd hμ).symm
            exact hiso v hv hd (by simp [hμ, hμ0])
      | diag c =>
        have hc : c ≠ 0 := hmc c rfl
        by_cases hu1 : u.1 ≠ 0
        · let U : Set (ℂ × ℂ) := {v ∈ ball z.1 (locRad F z) | v.1 ≠ 0}
          have hUo : IsOpen U := isOpen_ball.inter (isOpen_ne.preimage continuous_fst)
          have hP : DifferentiableOn ℂ (fun v => (locVec F z v).1) U :=
            (differentiable_fst.comp_differentiableOn (holomorphic_locVec F z)).mono (sep_subset _ _)
          exact holomorphic_c2_no_isolated_zero hUo hP ⟨hu, hu1⟩ (by simp [h0]) hρ
            fun v ⟨hv, hv1⟩ hd hp0 => by
              obtain ⟨μ, hμ⟩ := hprop z v hv
              have h1 : μ * (c * v.1) = 0 := by
                have := congrArg Prod.fst hμ; rw [hp0] at this; simpa [modelVec] using this.symm
              have hμ0 : μ = 0 := (mul_eq_zero.mp h1).resolve_right (mul_ne_zero hc hv1)
              exact hiso v hv hd (by simp [hμ, hμ0])
        · push Not at hu1
          have hu2 : u.2 ≠ 0 := fun h2 => hu0 (Prod.ext hu1 h2)
          let U : Set (ℂ × ℂ) := {v ∈ ball z.1 (locRad F z) | v.2 ≠ 0}
          have hUo : IsOpen U := isOpen_ball.inter (isOpen_ne.preimage continuous_snd)
          have hQ : DifferentiableOn ℂ (fun v => (locVec F z v).2) U :=
            (differentiable_snd.comp_differentiableOn (holomorphic_locVec F z)).mono (sep_subset _ _)
          exact holomorphic_c2_no_isolated_zero hUo hQ ⟨hu, hu2⟩ (by simp [h0]) hρ
            fun v ⟨hv, hv2⟩ hd hq0 => by
              obtain ⟨μ, hμ⟩ := hprop z v hv
              have h2 : μ * v.2 = 0 := by
                have := congrArg Prod.snd hμ; rw [hq0] at this; simpa [modelVec] using this.symm
              have hμ0 : μ = 0 := (mul_eq_zero.mp h2).resolve_right hv2
              exact hiso v hv hd (by simp [hμ, hμ0])
    refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_, m, hmc, fun z u hu => ?_⟩
    · obtain ⟨z, rfl⟩ := hopfPi_surjective p
      exact hnonsing z z.1 (mem_ball_self (locRad_pos F z))
        ((locVec_zero_iff_singSet F z).mpr hp)
    · obtain ⟨μ, hμ⟩ := hprop z u hu
      exact ⟨μ, fun h0 => hnonsing z u hu (by simp [hμ, h0]), hμ⟩
  -- Now prove `hmod` by splitting on `zeroComp F false` (P = 0) and `zeroComp F true` (Q = 0)!
  by_cases hD1 : {u : ℂ × ℂ | u ≠ 0} ⊆ zeroComp F false
  · refine ⟨.vert, by simp, fun z u hu => ⟨(locVec F z u).2, ?_⟩⟩
    have hu0 : u ≠ 0 := ball_wRad_ne_zero z (lt_of_lt_of_le hu (locRad_le F z))
    have h1 : (locVec F z u).1 = 0 := by
      simpa using (mem_zeroComp_chart F false z hu).mp (hD1 hu0)
    ext <;> simp [modelVec, h1]
  · by_cases hD2 : {u : ℂ × ℂ | u ≠ 0} ⊆ zeroComp F true
    · refine ⟨.horiz, by simp, fun z u hu => ⟨(locVec F z u).1, ?_⟩⟩
      have hu0 : u ≠ 0 := ball_wRad_ne_zero z (lt_of_lt_of_le hu (locRad_le F z))
      have h2 : (locVec F z u).2 = 0 := by
        simpa using (mem_zeroComp_chart F true z hu).mp (hD2 hu0)
      ext <;> simp [modelVec, h2]
    · -- Neither `D₁` nor `D₂` is all of `C^2 \ {0}`.
      by_cases hax1 : ∀ w : ℂ, w ≠ 0 → (0, w) ∈ zeroComp F false
      · -- `{0} x C* ⊆ D₁`, so `{0} x C* ⊄ D₂` (otherwise `(0, 1)` would be a non-isolated zero!)
        have hnot_ax2 : ¬ (∀ w : ℂ, w ≠ 0 → (0, w) ∈ zeroComp F true) := by
          intro hax2
          have h01_1 : (locVec F pt01 pt01.1).1 = 0 := by
            simpa using (mem_zeroComp_chart F false pt01
              (mem_ball_self (locRad_pos F pt01))).mp (hax1 1 one_ne_zero)
          have h01_2 : (locVec F pt01 pt01.1).2 = 0 := by
            simpa using (mem_zeroComp_chart F true pt01
              (mem_ball_self (locRad_pos F pt01))).mp (hax2 1 one_ne_zero)
          obtain ⟨ρ, hρ, hiso⟩ := isolated_zeros_locVec F pt01
            (mem_ball_self (locRad_pos F pt01)) (Prod.ext h01_1 h01_2)
          let ε : ℝ := min (1 / 2) (min (ρ / 2) (locRad F pt01 / 2))
          have hε : 0 < ε := lt_min (by norm_num) (lt_min (half_pos hρ)
            (half_pos (locRad_pos F pt01)))
          set w : ℂ := 1 + (ε : ℂ)
          have hw0 : w ≠ 0 := by
            intro h; have hre : (1 : ℝ) + ε = 0 := by simpa [w] using congrArg Complex.re h
            linarith
          have hwb : ((0 : ℂ), w) ∈ ball pt01.1 (locRad F pt01) := by
            rw [mem_ball, Prod.dist_eq]
            have hd1 : dist w 1 = ε := by
              simp [w, dist_eq_norm, abs_of_pos hε]
            simp only [pt01, dist_self, hd1, max_eq_right hε.le]
            exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _))
              (half_lt_self (locRad_pos F pt01))
          have hwd : dist ((0 : ℂ), w) pt01.1 < ρ := by
            rw [Prod.dist_eq]
            have hd1 : dist w 1 = ε := by
              simp [w, dist_eq_norm, abs_of_pos hε]
            simp only [pt01, dist_self, hd1, max_eq_right hε.le]
            exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hρ)
          have hw1 : (locVec F pt01 (0, w)).1 = 0 := by
            simpa using (mem_zeroComp_chart F false pt01 hwb).mp (hax1 w hw0)
          have hw2 : (locVec F pt01 (0, w)).2 = 0 := by
            simpa using (mem_zeroComp_chart F true pt01 hwb).mp (hax2 w hw0)
          have heq := congrArg Prod.snd (hiso (0, w) hwb hwd (Prod.ext hw1 hw2))
          have : (ε : ℂ) = 0 := by simpa [w, pt01] using heq
          exact hε.ne' (ofReal_eq_zero.mp this)
        have hdisj2 := zeroComp_axis2_disjoint F true hD2 hnot_ax2
        -- Define holomorphic ratio `H = P / Q` on `Ω = (C^2 \ {0}) \ D₂` (contains `{0} x C*`)!
        let Ω : Set (ℂ × ℂ) := {u : ℂ × ℂ | u ≠ 0} \ zeroComp F true
        have hΩ : IsOpen Ω := isOpen_punctC2_diff_zeroComp F true
        have haxΩ : ∀ w : ℂ, w ≠ 0 → (0, w) ∈ Ω := fun w hw =>
          ⟨by simp [hw], hdisj2 w hw⟩
        classical
        let H : ℂ × ℂ → ℂ := fun u =>
          if hu : u ≠ 0 then (locVec F ⟨u, hu⟩ u).1 / (locVec F ⟨u, hu⟩ u).2 else 0
        have hH_chart : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z), u ∈ Ω →
            H u = (locVec F z u).1 / (locVec F z u).2 := by
          intro z u hu huΩ
          have hHu : H u = (locVec F ⟨u, huΩ.1⟩ u).1 / (locVec F ⟨u, huΩ.1⟩ u).2 := dif_pos huΩ.1
          rw [hHu]
          let w : WType := ⟨u, huΩ.1⟩
          obtain ⟨δ, φ, hδ, _, _, _, hφ_ne, hφ_eq⟩ :=
            locVec_equivariant F z w 0 hu
              (by rw [gRaw_zero]; exact mem_ball_self (locRad_pos F w))
          have h0 := hφ_eq u (mem_ball_self hδ); simp only [gRaw_zero] at h0
          have h1 : (locVec F z u).1 = φ u * (locVec F w u).1 := congrArg Prod.fst h0
          have h2 : (locVec F z u).2 = φ u * (locVec F w u).2 := congrArg Prod.snd h0
          rw [h1, h2, mul_div_mul_left _ _ (hφ_ne u (mem_ball_self hδ))]
        have hH_diff : DifferentiableOn ℂ H Ω := by
          intro u huΩ
          let z : WType := ⟨u, huΩ.1⟩
          have hQne : (locVec F z u).2 ≠ 0 := fun h0 =>
            huΩ.2 ((mem_zeroComp_chart F true z (mem_ball_self (locRad_pos F z))).mpr h0)
          have hlv := (holomorphic_locVec F z u (mem_ball_self (locRad_pos F z))).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self (locRad_pos F z)))
          have h1d : HasFDerivAt (fun v => (locVec F z v).1)
              ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ (locVec F z) u)) u :=
            (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp u hlv.hasFDerivAt
          have h2d : HasFDerivAt (fun v => (locVec F z v).2)
              ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ (locVec F z) u)) u :=
            (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp u hlv.hasFDerivAt
          have hqd : DifferentiableAt ℂ (fun v => (locVec F z v).1 / (locVec F z v).2) u :=
            (h1d.differentiableAt.mul (h2d.differentiableAt.inv hQne)).congr_of_eventuallyEq
              (Eventually.of_forall fun v => div_eq_mul_inv _ _)
          exact (hqd.congr_of_eventuallyEq
            (eventually_of_mem (Filter.inter_mem (ball_mem_nhds z.1 (locRad_pos F z)) (hΩ.mem_nhds huΩ))
              fun v ⟨hv1, hv2⟩ => hH_chart z v hv1 hv2)).differentiableWithinAt
        have hH_scale : ∀ u ∈ Ω, ((2 : ℂ) * u.1, (3 : ℂ) * u.2) ∈ Ω →
            H (2 * u.1, 3 * u.2) = (2 / 3 : ℂ) * H u := by
          intro u hu hgu
          let z₁ : WType := ⟨u, hu.1⟩
          let z₂ : WType := ⟨gRaw 1 u, gRaw_ne_zero 1 hu.1⟩
          obtain ⟨δ, φ, hδ, _, _, _, hφ_ne, hφ_eq⟩ :=
            locVec_equivariant F z₁ z₂ 1 (mem_ball_self (locRad_pos F z₁))
              (mem_ball_self (locRad_pos F z₂))
          have h0 := hφ_eq u (mem_ball_self hδ)
          have h1 : 2 * (locVec F z₁ u).1 = φ u * (locVec F z₂ (gRaw 1 u)).1 := by
            simpa [gRaw] using congrArg Prod.fst h0
          have h2 : 3 * (locVec F z₁ u).2 = φ u * (locVec F z₂ (gRaw 1 u)).2 := by
            simpa [gRaw] using congrArg Prod.snd h0
          have hneφ : φ u ≠ 0 := hφ_ne u (mem_ball_self hδ)
          have hQ1 : (locVec F z₁ u).2 ≠ 0 := fun hq =>
            hu.2 ((mem_zeroComp_chart F true z₁ (mem_ball_self (locRad_pos F z₁))).mpr hq)
          have hg1 : ((2 : ℂ) * u.1, (3 : ℂ) * u.2) = gRaw 1 u := by simp [gRaw]
          have hQ2 : (locVec F z₂ (gRaw 1 u)).2 ≠ 0 := fun hq =>
            (hg1 ▸ hgu).2 ((mem_zeroComp_chart F true z₂ (mem_ball_self (locRad_pos F z₂))).mpr hq)
          rw [hg1, hH_chart z₂ (gRaw 1 u) (mem_ball_self (locRad_pos F z₂)) (hg1 ▸ hgu),
            hH_chart z₁ u (mem_ball_self (locRad_pos F z₁)) hu]
          have hzero : (locVec F z₂ (gRaw 1 u)).1 * (3 * (locVec F z₁ u).2) =
              2 * (locVec F z₁ u).1 * (locVec F z₂ (gRaw 1 u)).2 := by
            apply mul_left_cancel₀ hneφ
            calc φ u * ((locVec F z₂ (gRaw 1 u)).1 * (3 * (locVec F z₁ u).2))
                = (φ u * (locVec F z₂ (gRaw 1 u)).1) * (3 * (locVec F z₁ u).2) := by ring
              _ = (2 * (locVec F z₁ u).1) * (φ u * (locVec F z₂ (gRaw 1 u)).2) := by rw [← h1, h2]
              _ = φ u * (2 * (locVec F z₁ u).1 * (locVec F z₂ (gRaw 1 u)).2) := by ring
          rw [div_eq_iff hQ2]
          calc (locVec F z₂ (gRaw 1 u)).1
              = (locVec F z₂ (gRaw 1 u)).1 * (3 * (locVec F z₁ u).2) / (3 * (locVec F z₁ u).2) := by
                  rw [mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) hQ1)]
            _ = (2 * (locVec F z₁ u).1 * (locVec F z₂ (gRaw 1 u)).2) / (3 * (locVec F z₁ u).2) := by
                  rw [hzero]
            _ = 2 / 3 * ((locVec F z₁ u).1 / (locVec F z₁ u).2) * (locVec F z₂ (gRaw 1 u)).2 := by
                  field_simp [hQ1]
        obtain ⟨c, hc_germ⟩ :=
          (germ_scaling_along_axis2 hΩ haxΩ hH_diff hH_scale (Or.inr rfl)).2 rfl
        -- First deduce `u.2 * P(u) = c * u.1 * Q(u)` near `(0, 1)`, hence everywhere on `C^2 \ {0}`!
        have hrel_near : ∀ᶠ u in nhds pt01.1,
            u.2 * (locVec F pt01 u).1 - c * u.1 * (locVec F pt01 u).2 = 0 := by
          -- First vanish on a small open ball in `Ω` near `(0, 1)` by 1D analyticity on each `w`!
          have hopen01 := Filter.inter_mem (ball_mem_nhds pt01.1 (locRad_pos F pt01))
            (hΩ.mem_nhds (haxΩ 1 one_ne_zero))
          obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff.mp hopen01
          have hr1 : 0 < min r (1 / 2) := lt_min hr (by norm_num)
          set r' := min r (1 / 2)
          have hslice0 : ∀ u ∈ ball pt01.1 r',
              u.2 * (locVec F pt01 u).1 - c * u.1 * (locVec F pt01 u).2 = 0 := by
            intro u hu
            have hu1 : dist u.1 0 < r' := lt_of_le_of_lt (le_max_left _ _)
              (by rwa [mem_ball, Prod.dist_eq] at hu)
            have hu2 : dist u.2 1 < r' := lt_of_le_of_lt (le_max_right _ _)
              (by rwa [mem_ball, Prod.dist_eq] at hu)
            have hw0 : u.2 ≠ 0 := by
              intro h0; rw [h0, dist_zero_left, norm_one] at hu2
              have : r' ≤ 1 / 2 := min_le_right _ _; linarith
            let g : ℂ → ℂ := fun z₁ =>
              u.2 * (locVec F pt01 (z₁, u.2)).1 - c * z₁ * (locVec F pt01 (z₁, u.2)).2
            have hgd : DifferentiableOn ℂ g (ball 0 r') := fun z₁ hz₁ => by
              have hm : (z₁, u.2) ∈ ball pt01.1 (locRad F pt01) :=
                (hrsub (by rw [Prod.dist_eq]
                           exact lt_of_lt_of_le (max_lt hz₁ hu2) (min_le_left _ _))).1
              have hlv : DifferentiableAt ℂ (fun ζ => locVec F pt01 (ζ, u.2)) z₁ :=
                DifferentiableAt.comp (g := locVec F pt01) z₁
                  ((holomorphic_locVec F pt01 (z₁, u.2) hm).differentiableAt
                    (isOpen_ball.mem_nhds hm))
                  (differentiableAt_id.prodMk (differentiableAt_const u.2))
              exact ((hlv.fst.const_mul u.2).sub
                ((differentiableAt_id.const_mul c).mul hlv.snd)).differentiableWithinAt
            have hg0 : g =ᶠ[nhds (0 : ℂ)] 0 := by
              filter_upwards [ball_mem_nhds (0 : ℂ) hr1, hc_germ u.2 hw0] with z₁ hz₁ hHz
              have hdm : dist (z₁, u.2) pt01.1 < r := by
                rw [Prod.dist_eq]; exact lt_of_lt_of_le (max_lt hz₁ hu2) (min_le_left _ _)
              obtain ⟨hm1, hm2⟩ := hrsub hdm
              rw [hH_chart pt01 (z₁, u.2) hm1 hm2] at hHz
              have hQne : (locVec F pt01 (z₁, u.2)).2 ≠ 0 := fun hq =>
                hm2.2 ((mem_zeroComp_chart F true pt01 hm1).mpr hq)
              have h1 := (div_eq_iff hQne).mp hHz
              dsimp [g]
              calc u.2 * (locVec F pt01 (z₁, u.2)).1 - c * z₁ * (locVec F pt01 (z₁, u.2)).2
                  = u.2 * (c * z₁ * u.2⁻¹ * (locVec F pt01 (z₁, u.2)).2) -
                      c * z₁ * (locVec F pt01 (z₁, u.2)).2 := by rw [h1]
                _ = 0 := by field_simp [hw0]; ring
            exact holomorphic_c1_eq_zero_of_eventuallyEq isOpen_ball
              (convex_ball 0 r').isPreconnected hgd (mem_ball_self hr1) hg0 u.1 hu1
          exact eventually_of_mem (ball_mem_nhds pt01.1 hr1) hslice0
        -- Propagate `u.2 * P(u) - c * u.1 * Q(u) = 0` to every chart on connected `C^2 \ {0}`!
        have hrel_all : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
            u.2 * (locVec F z u).1 - c * u.1 * (locVec F z u).2 = 0 := by
          let S : Set (ℂ × ℂ) := {u : ℂ × ℂ | ∃ hu : u ≠ 0,
            ∀ᶠ v in nhds u, v.2 * (locVec F ⟨u, hu⟩ v).1 - c * v.1 * (locVec F ⟨u, hu⟩ v).2 = 0}
          have hrel_tr : ∀ (z₁ z₂ : WType) {v : ℂ × ℂ},
              v ∈ ball z₁.1 (locRad F z₁) → v ∈ ball z₂.1 (locRad F z₂) →
              v.2 * (locVec F z₁ v).1 - c * v.1 * (locVec F z₁ v).2 = 0 →
              v.2 * (locVec F z₂ v).1 - c * v.1 * (locVec F z₂ v).2 = 0 := by
            intro z₁ z₂ v hv1 hv2 h0
            obtain ⟨δ, φ, hδ, _, _, _, hφ_ne, hφ_eq⟩ :=
              locVec_equivariant F z₁ z₂ 0 hv1 (by simpa [gRaw_zero] using hv2)
            have he := hφ_eq v (mem_ball_self hδ); simp only [gRaw_zero] at he
            have h1 : (locVec F z₁ v).1 = φ v * (locVec F z₂ v).1 := congrArg Prod.fst he
            have h2 : (locVec F z₁ v).2 = φ v * (locVec F z₂ v).2 := congrArg Prod.snd he
            have hm : φ v * (v.2 * (locVec F z₂ v).1 - c * v.1 * (locVec F z₂ v).2) = 0 := by
              linear_combination h0 - v.2 * h1 + c * v.1 * h2
            exact (mul_eq_zero.mp hm).resolve_left (hφ_ne v (mem_ball_self hδ))
          have hSo : IsOpen S := by
            rw [isOpen_iff_mem_nhds]
            rintro u ⟨hu, hfu⟩
            let zu : WType := ⟨u, hu⟩
            filter_upwards [ball_mem_nhds zu.1 (locRad_pos F zu), hfu.eventually_nhds] with v hv hfv
            have hv0 : v ≠ 0 := ball_wRad_ne_zero zu (lt_of_lt_of_le hv (locRad_le F zu))
            refine ⟨hv0, ?_⟩
            filter_upwards [isOpen_ball.mem_nhds hv,
              ball_mem_nhds v (locRad_pos F ⟨v, hv0⟩), hfv] with w hw1 hw2 hw0
              using hrel_tr zu ⟨v, hv0⟩ hw1 hw2 hw0
          have hSCo : IsOpen ({u : ℂ × ℂ | u ≠ 0} \ S) := by
            rw [isOpen_iff_mem_nhds]
            rintro u ⟨hu, hun⟩
            let zu : WType := ⟨u, hu⟩
            filter_upwards [ball_mem_nhds zu.1 (locRad_pos F zu)] with v hv
            have hv0 : v ≠ 0 := ball_wRad_ne_zero zu (lt_of_lt_of_le hv (locRad_le F zu))
            refine ⟨hv0, fun ⟨_, hfv⟩ => hun ⟨hu, ?_⟩⟩
            let Rfn : ℂ × ℂ → ℂ := fun w => w.2 * (locVec F zu w).1 - c * w.1 * (locVec F zu w).2
            have hRd : DifferentiableOn ℂ Rfn (ball zu.1 (locRad F zu)) := fun w hw => by
              have hlv := (holomorphic_locVec F zu w hw).differentiableAt (isOpen_ball.mem_nhds hw)
              exact ((differentiableAt_snd.mul (differentiable_fst.differentiableAt.comp w hlv)).sub
                ((differentiableAt_fst.const_mul c).mul
                  (differentiable_snd.differentiableAt.comp w hlv))).differentiableWithinAt
            have hRv : Rfn =ᶠ[nhds v] 0 := by
              filter_upwards [isOpen_ball.mem_nhds hv,
                ball_mem_nhds v (locRad_pos F ⟨v, hv0⟩), hfv] with w hw1 hw2 hw0
                using hrel_tr ⟨v, hv0⟩ zu hw2 hw1 hw0
            have hall := holomorphic_ball_c2_eq_zero hRd hv hRv
            exact eventually_of_mem (ball_mem_nhds zu.1 (locRad_pos F zu)) hall
          have hallS : ∀ u : ℂ × ℂ, u ≠ 0 → u ∈ S := fun u hu => by
            by_contra hun
            obtain ⟨x, _, hxS, hxC⟩ := isConnected_punctC2.isPreconnected S ({v | v ≠ 0} \ S)
              hSo hSCo (fun y hy => by by_cases h : y ∈ S; exact Or.inl h; exact Or.inr ⟨hy, h⟩)
              ⟨pt01.1, pt01.2, ⟨pt01.2, hrel_near⟩⟩ ⟨u, hu, ⟨hu, hun⟩⟩
            exact hxC.2 hxS
          intro z u hu
          have hu0 : u ≠ 0 := ball_wRad_ne_zero z (lt_of_lt_of_le hu (locRad_le F z))
          obtain ⟨_, hfu⟩ := hallS u hu0
          exact hrel_tr ⟨u, hu0⟩ z (mem_ball_self (locRad_pos F ⟨u, hu0⟩)) hu hfu.self_of_nhds
        have hc_ne : c ≠ 0 := by
          intro hc0
          apply hD1
          refine zeroComp_eq_all_of_eventually F false pt01.2 ?_
          have h2ne : ∀ᶠ u in nhds pt01.1, u.2 ≠ 0 :=
            (continuous_snd.continuousAt (x := pt01.1)).eventually_ne (by simp [pt01])
          filter_upwards [ball_mem_nhds pt01.1 (locRad_pos F pt01), h2ne] with u hu hu2
          have hr := hrel_all pt01 u hu
          simp only [hc0, zero_mul, sub_zero] at hr
          exact (mem_zeroComp_chart F false pt01 hu).mpr ((mul_eq_zero.mp hr).resolve_left hu2)
        refine ⟨.diag c, fun c' h => by cases h; exact hc_ne, fun z u hu => ?_⟩
        have hr : u.2 * (locVec F z u).1 = c * u.1 * (locVec F z u).2 :=
          sub_eq_zero.mp (hrel_all z u hu)
        have hu0 : u ≠ 0 := ball_wRad_ne_zero z (lt_of_lt_of_le hu (locRad_le F z))
        by_cases hu2 : u.2 ≠ 0
        · refine ⟨(locVec F z u).2 / u.2, Prod.ext ?_ ?_⟩
          · simp only [modelVec, Prod.smul_mk, smul_eq_mul]
            field_simp [hu2]; linear_combination hr
          · simp only [modelVec, Prod.smul_mk, smul_eq_mul, div_mul_cancel₀ _ hu2]
        · push Not at hu2
          have hu1 : u.1 ≠ 0 := fun h1 => hu0 (Prod.ext h1 hu2)
          have hq0 : (locVec F z u).2 = 0 := by
            rw [hu2, zero_mul] at hr
            exact (mul_eq_zero.mp hr.symm).resolve_left (mul_ne_zero hc_ne hu1)
          refine ⟨(locVec F z u).1 / (c * u.1), Prod.ext ?_ ?_⟩
          · simp only [modelVec, Prod.smul_mk, smul_eq_mul, div_mul_cancel₀ _ (mul_ne_zero hc_ne hu1)]
          · simp [modelVec, hu2, hq0]
      · -- `{0} x C* ⊄ D₁`: pigeonhole gives `D₁ ∩ ({0} x C*) = ∅`, then `Q / P` scaling gives `D₂ = all`!
        exfalso
        have hdisj1 := zeroComp_axis2_disjoint F false hD1 hax1
        let Ω : Set (ℂ × ℂ) := {u : ℂ × ℂ | u ≠ 0} \ zeroComp F false
        have hΩ : IsOpen Ω := isOpen_punctC2_diff_zeroComp F false
        have haxΩ : ∀ w : ℂ, w ≠ 0 → (0, w) ∈ Ω := fun w hw => ⟨by simp [hw], hdisj1 w hw⟩
        classical
        let H : ℂ × ℂ → ℂ := fun u =>
          if hu : u ≠ 0 then (locVec F ⟨u, hu⟩ u).2 / (locVec F ⟨u, hu⟩ u).1 else 0
        have hH_chart : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z), u ∈ Ω →
            H u = (locVec F z u).2 / (locVec F z u).1 := by
          intro z u hu huΩ
          have hHu : H u = (locVec F ⟨u, huΩ.1⟩ u).2 / (locVec F ⟨u, huΩ.1⟩ u).1 := dif_pos huΩ.1
          rw [hHu]
          let w : WType := ⟨u, huΩ.1⟩
          obtain ⟨δ, φ, hδ, _, _, _, hφ_ne, hφ_eq⟩ :=
            locVec_equivariant F z w 0 hu
              (by rw [gRaw_zero]; exact mem_ball_self (locRad_pos F w))
          have h0 := hφ_eq u (mem_ball_self hδ); simp only [gRaw_zero] at h0
          rw [show (locVec F z u).1 = φ u * (locVec F w u).1 from congrArg Prod.fst h0,
            show (locVec F z u).2 = φ u * (locVec F w u).2 from congrArg Prod.snd h0,
            mul_div_mul_left _ _ (hφ_ne u (mem_ball_self hδ))]
        have hH_diff : DifferentiableOn ℂ H Ω := by
          intro u huΩ
          let z : WType := ⟨u, huΩ.1⟩
          have hPne : (locVec F z u).1 ≠ 0 := fun h0 =>
            huΩ.2 ((mem_zeroComp_chart F false z (mem_ball_self (locRad_pos F z))).mpr h0)
          have hlv := (holomorphic_locVec F z u (mem_ball_self (locRad_pos F z))).differentiableAt
            (isOpen_ball.mem_nhds (mem_ball_self (locRad_pos F z)))
          have h1d : HasFDerivAt (fun v => (locVec F z v).1)
              ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (fderiv ℂ (locVec F z) u)) u :=
            (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp u hlv.hasFDerivAt
          have h2d : HasFDerivAt (fun v => (locVec F z v).2)
              ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ (locVec F z) u)) u :=
            (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp u hlv.hasFDerivAt
          have hqd : DifferentiableAt ℂ (fun v => (locVec F z v).2 / (locVec F z v).1) u :=
            (h2d.differentiableAt.mul (h1d.differentiableAt.inv hPne)).congr_of_eventuallyEq
              (Eventually.of_forall fun v => div_eq_mul_inv _ _)
          exact (hqd.congr_of_eventuallyEq
            (eventually_of_mem (Filter.inter_mem (ball_mem_nhds z.1 (locRad_pos F z))
              (hΩ.mem_nhds huΩ))
              fun v ⟨hv1, hv2⟩ => hH_chart z v hv1 hv2)).differentiableWithinAt
        have hH_scale : ∀ u ∈ Ω, ((2 : ℂ) * u.1, (3 : ℂ) * u.2) ∈ Ω →
            H (2 * u.1, 3 * u.2) = (3 / 2 : ℂ) * H u := by
          intro u hu hgu
          let z₁ : WType := ⟨u, hu.1⟩
          let z₂ : WType := ⟨gRaw 1 u, gRaw_ne_zero 1 hu.1⟩
          obtain ⟨δ, φ, hδ, _, _, _, hφ_ne, hφ_eq⟩ :=
            locVec_equivariant F z₁ z₂ 1 (mem_ball_self (locRad_pos F z₁))
              (mem_ball_self (locRad_pos F z₂))
          have h0 := hφ_eq u (mem_ball_self hδ)
          have h1 : 2 * (locVec F z₁ u).1 = φ u * (locVec F z₂ (gRaw 1 u)).1 := by
            simpa [gRaw] using congrArg Prod.fst h0
          have h2 : 3 * (locVec F z₁ u).2 = φ u * (locVec F z₂ (gRaw 1 u)).2 := by
            simpa [gRaw] using congrArg Prod.snd h0
          have hP1 : (locVec F z₁ u).1 ≠ 0 := fun hp =>
            hu.2 ((mem_zeroComp_chart F false z₁ (mem_ball_self (locRad_pos F z₁))).mpr hp)
          have hg1 : ((2 : ℂ) * u.1, (3 : ℂ) * u.2) = gRaw 1 u := by simp [gRaw]
          have hP2 : (locVec F z₂ (gRaw 1 u)).1 ≠ 0 := fun hp =>
            (hg1 ▸ hgu).2 ((mem_zeroComp_chart F false z₂ (mem_ball_self (locRad_pos F z₂))).mpr hp)
          rw [hg1, hH_chart z₂ (gRaw 1 u) (mem_ball_self (locRad_pos F z₂)) (hg1 ▸ hgu),
            hH_chart z₁ u (mem_ball_self (locRad_pos F z₁)) hu]
          have hzero : (locVec F z₂ (gRaw 1 u)).2 * (2 * (locVec F z₁ u).1) =
              3 * (locVec F z₁ u).2 * (locVec F z₂ (gRaw 1 u)).1 := by
            apply mul_left_cancel₀ (hφ_ne u (mem_ball_self hδ))
            calc φ u * ((locVec F z₂ (gRaw 1 u)).2 * (2 * (locVec F z₁ u).1))
                = (φ u * (locVec F z₂ (gRaw 1 u)).2) * (2 * (locVec F z₁ u).1) := by ring
              _ = (3 * (locVec F z₁ u).2) * (φ u * (locVec F z₂ (gRaw 1 u)).1) := by rw [← h2, h1]
              _ = φ u * (3 * (locVec F z₁ u).2 * (locVec F z₂ (gRaw 1 u)).1) := by ring
          rw [div_eq_iff hP2]
          calc (locVec F z₂ (gRaw 1 u)).2
              = (locVec F z₂ (gRaw 1 u)).2 * (2 * (locVec F z₁ u).1) / (2 * (locVec F z₁ u).1) := by
                  rw [mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hP1)]
            _ = (3 * (locVec F z₁ u).2 * (locVec F z₂ (gRaw 1 u)).1) / (2 * (locVec F z₁ u).1) := by
                  rw [hzero]
            _ = 3 / 2 * ((locVec F z₁ u).2 / (locVec F z₁ u).1) * (locVec F z₂ (gRaw 1 u)).1 := by
                  field_simp [hP1]
        have hzero_germ :=
          (germ_scaling_along_axis2 hΩ haxΩ hH_diff hH_scale (Or.inl rfl)).1 rfl
        apply hD2
        refine zeroComp_eq_all_of_eventually F true pt01.2 ?_
        obtain ⟨r, hr, hrsub⟩ := Metric.eventually_nhds_iff.mp
          (Filter.inter_mem (ball_mem_nhds pt01.1 (locRad_pos F pt01)) (hΩ.mem_nhds (haxΩ 1 one_ne_zero)))
        set r' := min r (1 / 2)
        have hr' : 0 < r' := lt_min hr (by norm_num)
        refine eventually_of_mem (ball_mem_nhds pt01.1 hr') fun u hu => ?_
        have hu1 : dist u.1 0 < r' := lt_of_le_of_lt (le_max_left _ _)
          (by rwa [mem_ball, Prod.dist_eq] at hu)
        have hu2 : dist u.2 1 < r' := lt_of_le_of_lt (le_max_right _ _)
          (by rwa [mem_ball, Prod.dist_eq] at hu)
        have hw0 : u.2 ≠ 0 := by
          intro h0; rw [h0, dist_zero_left, norm_one] at hu2
          have : r' ≤ 1 / 2 := min_le_right _ _; linarith
        have hgd : DifferentiableOn ℂ (fun z₁ => H (z₁, u.2)) (ball 0 r') := fun z₁ hz₁ =>
          ((hH_diff _ (hrsub (by rw [Prod.dist_eq]
                                 exact lt_of_lt_of_le (max_lt hz₁ hu2) (min_le_left _ _))).2)
            |>.differentiableAt (hΩ.mem_nhds
              (hrsub (by rw [Prod.dist_eq]
                         exact lt_of_lt_of_le (max_lt hz₁ hu2) (min_le_left _ _))).2)).comp z₁
            (differentiableAt_id.prodMk (differentiableAt_const u.2)) |>.differentiableWithinAt
        have hHu : H u = 0 := holomorphic_c1_eq_zero_of_eventuallyEq isOpen_ball
          (convex_ball 0 r').isPreconnected hgd (mem_ball_self hr') (hzero_germ u.2 hw0) u.1 hu1
        obtain ⟨hm1, hm2⟩ := hrsub (lt_of_lt_of_le hu (min_le_left _ _))
        rw [hH_chart pt01 u hm1 hm2] at hHu
        have hPne : (locVec F pt01 u).1 ≠ 0 := fun hp =>
          hm2.2 ((mem_zeroComp_chart F false pt01 hm1).mpr hp)
        exact (mem_zeroComp_chart F true pt01 hm1).mpr ((div_eq_zero_iff.mp hHu).resolve_right hPne)

/-! ### Section 4: Foliated charts and intersection of axis leaves with `hopfA` -/


lemma plaqueConnected_symm {M : Type} [TopologicalSpace M] {atlas : ComplexSurfaceAtlas M}
    {F : SingularHolomorphicFoliation atlas} {p q : M} (h : PlaqueConnected F p q) :
    PlaqueConnected F q p := by
  obtain ⟨hp, hq, k, P, hP, hp0, hql, hadj⟩ := h
  refine ⟨hq, hp, k, fun s => P s.rev, fun s => hP s.rev, by simpa using hql,
    by simpa using hp0, fun s => ?_⟩
  let s' : Fin k := s.rev
  have h1 : s.castSucc.rev = s'.succ := Fin.rev_castSucc s
  have h2 : s.succ.rev = s'.castSucc := Fin.rev_succ s
  change (P s.castSucc.rev ∩ P s.succ.rev).Nonempty
  rw [h1, h2, inter_comm]
  exact hadj s'

lemma plaqueConnected_trans {M : Type} [TopologicalSpace M] {atlas : ComplexSurfaceAtlas M}
    {F : SingularHolomorphicFoliation atlas} {p q r : M}
    (h1 : PlaqueConnected F p q) (h2 : PlaqueConnected F q r) :
    PlaqueConnected F p r := by
  obtain ⟨hp, hq, k₁, P₁, hP₁, hp0, hq1, hadj₁⟩ := h1
  obtain ⟨_, hr, k₂, P₂, hP₂, hq2, hr2, hadj₂⟩ := h2
  let Q : Fin (k₁ + k₂ + 1 + 1) → Set M := fun s =>
    if hs : (s : ℕ) ≤ k₁ then P₁ ⟨s, Nat.lt_succ_of_le hs⟩
    else P₂ ⟨(s : ℕ) - (k₁ + 1), by omega⟩
  refine ⟨hp, hr, k₁ + k₂ + 1, Q, fun s => ?_, ?_, ?_, fun s => ?_⟩
  · dsimp only [Q]; split_ifs <;> [exact hP₁ _; exact hP₂ _]
  · simp only [Q, Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hp0
  · dsimp only [Q]
    have hnot : ¬ (k₁ + k₂ + 1 ≤ k₁) := by omega
    simp only [Fin.val_last, dif_neg hnot]
    have hidx : (⟨k₁ + k₂ + 1 - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = Fin.last k₂ := by
      ext; dsimp; omega
    rwa [hidx]
  · by_cases hlt : (s : ℕ) < k₁
    · have h1' : (s.castSucc : ℕ) ≤ k₁ := by simp; omega
      have h2' : (s.succ : ℕ) ≤ k₁ := by simp; omega
      dsimp only [Q]; rw [dif_pos h1', dif_pos h2']
      exact hadj₁ ⟨s, hlt⟩
    · by_cases heq : (s : ℕ) = k₁
      · have h1' : (s.castSucc : ℕ) ≤ k₁ := by simp [heq]
        have h2' : ¬ ((s.succ : ℕ) ≤ k₁) := by simp [heq]
        dsimp only [Q]; rw [dif_pos h1', dif_neg h2']
        have hi1 : (⟨(s.castSucc : ℕ), Nat.lt_succ_of_le h1'⟩ : Fin (k₁ + 1)) = Fin.last k₁ := by
          ext; simp [heq]
        have hi2 : (⟨(s.succ : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = 0 := by
          ext; simp [heq]
        rw [hi1, hi2]; exact ⟨q, hq1, hq2⟩
      · have h1' : ¬ ((s.castSucc : ℕ) ≤ k₁) := by simp; omega
        have h2' : ¬ ((s.succ : ℕ) ≤ k₁) := by simp; omega
        dsimp only [Q]; rw [dif_neg h1', dif_neg h2']
        let j : Fin k₂ := ⟨(s : ℕ) - (k₁ + 1), by omega⟩
        have hi1 : (⟨(s.castSucc : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.castSucc := by
          ext; simp [j]
        have hi2 : (⟨(s.succ : ℕ) - (k₁ + 1), by omega⟩ : Fin (k₂ + 1)) = j.succ := by
          ext; simp [j]; omega
        rw [hi1, hi2]; exact hadj₂ j

lemma plaqueConnected_of_plaque {M : Type} [TopologicalSpace M] {atlas : ComplexSurfaceAtlas M}
    {F : SingularHolomorphicFoliation atlas} {P : Set M} (hP : IsPlaque F P)
    {p q : M} (hp : p ∈ P) (hq : q ∈ P) : PlaqueConnected F p q := by
  have hsub : P ⊆ regSet F := by
    obtain ⟨φ, V, c, hφ, _, _, hVt, rfl⟩ := hP
    rintro _ ⟨w, hw, rfl⟩; exact hφ.1 (φ.map_target (hVt hw))
  exact ⟨hsub hp, hsub hq, 0, fun _ => P, fun _ => hP, hp, hq, fun s => Fin.elim0 s⟩

/-- Transfer `locVec` proportionality to any foliation chart `α` at a point `hopfPi u ∈ F.dom α`. -/
lemma modelVec_to_foliation_vec {F : SingularHolomorphicFoliation hopfAtlas}
    {m : FoliationModel}
    (hprop : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
      ∃ μ : ℂ, μ ≠ 0 ∧ locVec F z u = μ • modelVec m u)
    (u : WType) (α : F.Idx) (hα : hopfPi u ∈ F.dom α) (k : ℤ)
    (hk : hopfChart (F.chartIdx α) (hopfPi u) = gRaw k u.1) :
    ∃ c : ℂ, c ≠ 0 ∧ gRaw k (modelVec m u.1) =
      c • F.vec α (hopfChart (F.chartIdx α) (hopfPi u)) := by
  have hu_mem : u.1 ∈ ball u.1 (locRad F u) := mem_ball_self (locRad_pos F u)
  obtain ⟨μ, hμ_ne, hμ_eq⟩ := hprop u u.1 hu_mem
  set α₁ := (pullData F u).1.2.1
  set k₁ := (pullData F u).1.2.2
  have hdom₁ : hopfPi u ∈ F.dom α₁ := pullData_dom F u hu_mem
  have hch₁ : hopfChart (F.chartIdx α₁) (hopfPi u) = gRaw k₁ u.1 := pullData_chart F u hu_mem
  obtain ⟨g, _, hg_ne, hg_eq⟩ := F.compat α₁ α
  have hU : gRaw k₁ u.1 ∈ (hopfChart (F.chartIdx α₁)) '' (F.dom α₁ ∩ F.dom α) :=
    ⟨hopfPi u, ⟨hdom₁, hα⟩, hch₁⟩
  -- Local transition `(hopfChart (F.chartIdx α)) ∘ (hopfChart (F.chartIdx α₁)).symm =ᶠ gRaw (k - k₁)`
  have hsrc₁ : hopfPi u ∈ (hopfChart (F.chartIdx α₁)).source := F.dom_sub α₁ hdom₁
  have hsrc₂ : hopfPi u ∈ (hopfChart (F.chartIdx α)).source := F.dom_sub α hα
  have hsymm₁ : (hopfChart (F.chartIdx α₁)).symm (gRaw k₁ u.1) = hopfPi u := by
    rw [← hch₁]; exact (hopfChart (F.chartIdx α₁)).left_inv hsrc₁
  have ht₁ : gRaw k₁ u.1 ∈ (hopfChart (F.chartIdx α₁)).target := by
    have := (hopfChart (F.chartIdx α₁)).map_source hsrc₁; rwa [hch₁] at this
  have hs₂ : (hopfChart (F.chartIdx α₁)).symm (gRaw k₁ u.1) ∈
      (hopfChart (F.chartIdx α)).source := by rwa [hsymm₁]
  obtain ⟨l, hl⟩ := hopfChart_overlap_local (F.chartIdx α₁) (F.chartIdx α) ⟨ht₁, hs₂⟩
  have hlev : gRaw l (gRaw k₁ u.1) = gRaw k u.1 := by
    have h0 := hl.self_of_nhds
    dsimp only [Function.comp_apply] at h0
    rw [hsymm₁, hk] at h0; exact h0.symm
  have hlk : l = k - k₁ := by
    rw [← gRaw_add] at hlev
    have h0 : gRaw (l + k₁ - k) u.1 = u.1 := by
      have := congrArg (gRaw (-k)) hlev
      rw [← gRaw_add, ← gRaw_add, neg_add_cancel, gRaw_zero] at this
      have he : -k + (l + k₁) = l + k₁ - k := by omega
      rwa [he] at this
    have hz : l + k₁ - k = 0 := gRaw_disjoint_ball_wRad u
      (mem_ball_self (wRad_pos u)) (mem_ball_self (wRad_pos u)) h0
    omega
  subst hlk
  have hfd : fderiv ℂ ((hopfChart (F.chartIdx α)) ∘ (hopfChart (F.chartIdx α₁)).symm)
      (gRaw k₁ u.1) = fderiv ℂ (gRaw (k - k₁)) (gRaw k₁ u.1) := hl.fderiv_eq
  have hcompat := hg_eq (gRaw k₁ u.1) hU
  change fderiv ℂ ((hopfChart (F.chartIdx α)) ∘ (hopfChart (F.chartIdx α₁)).symm)
      (gRaw k₁ u.1) (F.vec α₁ (gRaw k₁ u.1)) =
    g (gRaw k₁ u.1) • F.vec α (hopfChart (F.chartIdx α)
      ((hopfChart (F.chartIdx α₁)).symm (gRaw k₁ u.1))) at hcompat
  rw [hfd, fderiv_gRaw, hsymm₁] at hcompat
  have hgsmul : ∀ (a : ℂ) (v : ℂ × ℂ), gRaw k (a • v) = a • gRaw k v := fun a v => by
    ext <;> simp [gRaw, mul_left_comm]
  have hmv : modelVec m u.1 = μ⁻¹ • gRaw (-k₁) (F.vec α₁ (gRaw k₁ u.1)) := by
    calc modelVec m u.1 = μ⁻¹ • (μ • modelVec m u.1) := by rw [inv_smul_smul₀ hμ_ne]
      _ = μ⁻¹ • locVec F u u.1 := by rw [← hμ_eq]
      _ = μ⁻¹ • gRaw (-k₁) (F.vec α₁ (gRaw k₁ u.1)) := rfl
  refine ⟨μ⁻¹ * g (gRaw k₁ u.1), mul_ne_zero (inv_ne_zero hμ_ne) (hg_ne _ hU), ?_⟩
  rw [hmv, hgsmul, ← gRaw_add, show k + -k₁ = k - k₁ by omega, hcompat, smul_smul]

/-- Construct a holomorphic foliated chart on `HopfM` from a local holomorphic flow-box
`Φ : V ≃ U₀ ⊆ ball z₀.1 (wRad z₀)` with `fderiv ℂ Φ w (1, 0) = modelVec m (Φ w)`. -/
lemma isFoliatedChart_of_flowBox {F : SingularHolomorphicFoliation hopfAtlas}
    (hsing : singSet F = ∅) {m : FoliationModel}
    (hprop : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
      ∃ μ : ℂ, μ ≠ 0 ∧ locVec F z u = μ • modelVec m u)
    (z₀ : WType) {V U₀ : Set (ℂ × ℂ)} (hVo : IsOpen V) (hUo : IsOpen U₀)
    (hUsub : U₀ ⊆ ball z₀.1 (wRad z₀))
    {Φ Ψ : ℂ × ℂ → ℂ × ℂ}
    (hΦ : MapsTo Φ V U₀) (hΨ : MapsTo Ψ U₀ V)
    (hleft : ∀ u ∈ U₀, Φ (Ψ u) = u) (hright : ∀ w ∈ V, Ψ (Φ w) = w)
    (hΦd : DifferentiableOn ℂ Φ V) (hΨd : DifferentiableOn ℂ Ψ U₀)
    (htang : ∀ w ∈ V, fderiv ℂ Φ w (1, 0) = modelVec m (Φ w)) :
    ∃ φ : OpenPartialHomeomorph HopfM (ℂ × ℂ),
      IsFoliatedChart F φ ∧ φ.target = V ∧
      ∀ (w : ℂ × ℂ) (hw : w ∈ V),
        φ.symm w = hopfPi ⟨Φ w, ball_wRad_ne_zero z₀ (hUsub (hΦ hw))⟩ := by
  let box : OpenPartialHomeomorph (ℂ × ℂ) (ℂ × ℂ) :=
    { toFun := Ψ
      invFun := Φ
      source := U₀
      target := V
      map_source' := hΨ
      map_target' := hΦ
      left_inv' := fun u hu => hleft u hu
      right_inv' := fun w hw => hright w hw
      open_source := hUo
      open_target := hVo
      continuousOn_toFun := hΨd.continuousOn
      continuousOn_invFun := hΦd.continuousOn }
  let φ : OpenPartialHomeomorph HopfM (ℂ × ℂ) := (hopfChart z₀).trans box
  have htar : φ.target = V := by
    ext w
    change w ∈ V ∧ Φ w ∈ ball z₀.1 (wRad z₀) ↔ w ∈ V
    exact ⟨fun h => h.1, fun hw => ⟨hw, hUsub (hΦ hw)⟩⟩
  have hsymm : ∀ (w : ℂ × ℂ) (hw : w ∈ V),
      φ.symm w = hopfPi ⟨Φ w, ball_wRad_ne_zero z₀ (hUsub (hΦ hw))⟩ := by
    intro w hw
    change hopfChartInv z₀ (Φ w) = _
    exact hopfChartInv_eq z₀ (hUsub (hΦ hw))
  refine ⟨φ, ⟨?_, ?_, ?_, ?_⟩, htar, hsymm⟩
  · intro p _; simp [regSet, hsing]
  · intro i u hu
    have hu' : u ∈ (hopfChart i).target ∩ (hopfChart i).symm ⁻¹' (hopfChart z₀).source :=
      ⟨hu.1, hu.2.1⟩
    have huU : hopfChart z₀ ((hopfChart i).symm u) ∈ U₀ := hu.2.2
    obtain ⟨k, hk⟩ := hopfChart_overlap_local i z₀ hu'
    have hku : gRaw k u ∈ U₀ := hk.self_of_nhds ▸ huU
    have hcomp : DifferentiableAt ℂ (Ψ ∘ gRaw k) u :=
      ((hΨd _ hku).differentiableAt (hUo.mem_nhds hku)).comp u (differentiable_gRaw k u)
    exact (hcomp.congr_of_eventuallyEq (hk.mono fun v hv => congrArg Ψ hv))
      |>.differentiableWithinAt
  · intro i w hw
    have hwV : w ∈ V := (htar ▸ hw.1)
    have hΦt : Φ w ∈ (hopfChart z₀).target ∩ (hopfChart z₀).symm ⁻¹' (hopfChart i).source :=
      ⟨hUsub (hΦ hwV), hw.2⟩
    obtain ⟨k, hk⟩ := hopfChart_overlap_local z₀ i hΦt
    have hcomp : DifferentiableAt ℂ (gRaw k ∘ Φ) w :=
      (differentiable_gRaw k (Φ w)).comp w ((hΦd w hwV).differentiableAt (hVo.mem_nhds hwV))
    have hev : ((hopfChart i) ∘ φ.symm) =ᶠ[nhds w] (gRaw k ∘ Φ) :=
      (((hΦd w hwV).differentiableAt (hVo.mem_nhds hwV)).continuousAt.tendsto).eventually hk
    exact (hcomp.congr_of_eventuallyEq hev).differentiableWithinAt
  · intro α w hw hdom
    have hwV : w ∈ V := htar ▸ hw
    have hsrc : φ.symm w ∈ (hopfChart (F.chartIdx α)).source := F.dom_sub α hdom
    have hΦt : Φ w ∈ (hopfChart z₀).target ∩
        (hopfChart z₀).symm ⁻¹' (hopfChart (F.chartIdx α)).source := ⟨hUsub (hΦ hwV), hsrc⟩
    obtain ⟨k, hk⟩ := hopfChart_overlap_local z₀ (F.chartIdx α) hΦt
    have hΦda : DifferentiableAt ℂ Φ w := (hΦd w hwV).differentiableAt (hVo.mem_nhds hwV)
    have hev : ((hopfChart (F.chartIdx α)) ∘ φ.symm) =ᶠ[nhds w] (gRaw k ∘ Φ) :=
      hΦda.continuousAt.tendsto.eventually hk
    let uw : WType := ⟨Φ w, ball_wRad_ne_zero z₀ (hUsub (hΦ hwV))⟩
    have hpw : φ.symm w = hopfPi uw := hsymm w hwV
    have hch : hopfChart (F.chartIdx α) (hopfPi uw) = gRaw k uw.1 := by
      change hopfChart (F.chartIdx α) (hopfPi uw) = gRaw k (Φ w)
      rw [← hpw]; exact hk.self_of_nhds
    obtain ⟨c, _, hc⟩ := modelVec_to_foliation_vec hprop uw α (hpw ▸ hdom) k hch
    refine ⟨c, ?_⟩
    change fderiv ℂ ((hopfChart (F.chartIdx α)) ∘ φ.symm) w (1, 0) =
      c • F.vec α (hopfChart (F.chartIdx α) (φ.symm w))
    rw [hev.fderiv_eq, fderiv_comp w (differentiable_gRaw k (Φ w)) hΦda,
      ContinuousLinearMap.comp_apply, htang w hwV, fderiv_gRaw, hpw]
    exact hc

/-- Small ball around `1 : ℂ` lies in `Complex.slitPlane`. -/
lemma continuousAt_clog_helper {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousAt Complex.log z :=
  (Complex.hasDerivAt_log hz).continuousAt

lemma mem_slitPlane_of_dist_one {z : ℂ} (hz : dist z 1 < 1 / 2) : z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  left
  have h1 : |z.re - 1| ≤ ‖z - 1‖ := Complex.abs_re_le_norm (z - 1)
  have h2 : ‖z - 1‖ < 1 / 2 := mem_ball_iff_norm.mp hz
  rw [abs_le] at h1
  have : z.re - 1 = (z - 1).re := by simp
  linarith

/-- Local exponential bound: for `‖w‖ ≤ 1 / 2`, `‖exp w - 1‖ ≤ 2 * ‖w‖`. -/
lemma norm_exp_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) : ‖exp w - 1‖ ≤ 2 * ‖w‖ :=
  Complex.norm_exp_sub_one_le (by linarith)

/-- Every point of the first coordinate axis `C₁ = {[(a, 0)] : a ≠ 0}` is plaque-connected to
`hopfPi pt10 ∈ hopfA` when `m = .horiz` or `m = .diag c` (`c ≠ 0`). -/
lemma axis1_plaqueConnected_pt10 {F : SingularHolomorphicFoliation hopfAtlas}
    (hsing : singSet F = ∅) {m : FoliationModel}
    (hm : m = .horiz ∨ ∃ c : ℂ, c ≠ 0 ∧ m = .diag c)
    (hprop : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
      ∃ μ : ℂ, μ ≠ 0 ∧ locVec F z u = μ • modelVec m u) :
    ∀ (a : ℂ) (ha : a ≠ 0),
      PlaqueConnected F (hopfPi pt10) (hopfPi ⟨(a, 0), by simp [ha]⟩) := by
  -- For every `a ≠ 0`, build a small radius `δ > 0` such that all `a' ∈ ball a δ` share a plaque!
  have hloc : ∀ (a : ℂ) (ha : a ≠ 0), ∃ (δ : ℝ) (P : Set HopfM),
      0 < δ ∧ IsPlaque F P ∧
      ∀ (b : ℂ) (hb : b ∈ ball a δ),
        ∃ hb0 : b ≠ 0, hopfPi ⟨(b, 0), by simp [hb0]⟩ ∈ P := by
    intro a ha
    let za : WType := ⟨(a, 0), by simp [ha]⟩
    have hna : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have hwza : wRad za = ‖a‖ / 5 := by simp [wRad, za]
    rcases hm with rfl | ⟨c, hc, rfl⟩
    · -- Horizontal model `.horiz`: `Φ(w₁, w₂) = (a + w₁, w₂)` on `ball 0 r₀ ×ˢ ball 0 r₀`
      let r₀ : ℝ := ‖a‖ / 10
      have hr₀ : 0 < r₀ := by positivity
      let V : Set (ℂ × ℂ) := ball 0 r₀ ×ˢ ball 0 r₀
      let U₀ : Set (ℂ × ℂ) := ball a r₀ ×ˢ ball 0 r₀
      have hUsub : U₀ ⊆ ball za.1 (wRad za) := fun u ⟨hu1, hu2⟩ => by
        rw [mem_ball, Prod.dist_eq, hwza]
        exact max_lt (lt_trans hu1 (by dsimp [r₀]; linarith))
          (lt_trans (by simpa [za] using hu2) (by dsimp [r₀]; linarith))
      obtain ⟨φ, hφ, htar, hsymm⟩ := isFoliatedChart_of_flowBox hsing hprop za
        (isOpen_ball.prod isOpen_ball) (isOpen_ball.prod isOpen_ball) hUsub
        (Φ := fun w => (a + w.1, w.2)) (Ψ := fun u => (u.1 - a, u.2))
        (V := V) (U₀ := U₀)
        (fun w ⟨hw1, hw2⟩ => ⟨by simpa [dist_eq_norm] using mem_ball_zero_iff.mp hw1, hw2⟩)
        (fun u ⟨hu1, hu2⟩ => ⟨by simpa [mem_ball_zero_iff, dist_eq_norm] using hu1, hu2⟩)
        (fun u _ => by ext <;> simp) (fun w _ => by ext <;> simp)
        (fun _ _ => ((differentiableAt_fst.const_add a).prodMk differentiableAt_snd)
          |>.differentiableWithinAt)
        (fun _ _ => ((differentiableAt_fst.sub_const a).prodMk differentiableAt_snd)
          |>.differentiableWithinAt)
        (fun w _ => by
          have hd : HasFDerivAt (fun p : ℂ × ℂ => (a + p.1, p.2))
              ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod (ContinuousLinearMap.snd ℂ ℂ ℂ)) w :=
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.const_add a).prodMk
              (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt
          rw [hd.fderiv]; rfl)
      let P : Set HopfM := φ.symm '' (ball (0 : ℂ) r₀ ×ˢ ({(0 : ℂ)} : Set ℂ))
      have hP : IsPlaque F P := ⟨φ, ball 0 r₀, 0, hφ, isOpen_ball,
        (convex_ball 0 r₀).isConnected (nonempty_ball.mpr hr₀),
        by rw [htar]; rintro ⟨w₁, w₂⟩ ⟨hw₁, hw₂⟩
           simp only [mem_singleton_iff] at hw₂; subst hw₂; exact ⟨hw₁, mem_ball_self hr₀⟩, rfl⟩
      refine ⟨r₀, P, hr₀, hP, fun b hb => ?_⟩
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        have : ‖a‖ < ‖a‖ / 10 := by simpa [r₀, dist_comm] using mem_ball.mp hb
        linarith
      have hba : b - a ∈ ball (0 : ℂ) r₀ := by simpa [mem_ball_zero_iff, dist_eq_norm] using hb
      refine ⟨hb0, ⟨(b - a, 0), ⟨hba, rfl⟩, ?_⟩⟩
      rw [hsymm (b - a, 0) ⟨hba, mem_ball_self hr₀⟩]
      congr 1; ext <;> simp
    · -- Diagonal model `.diag c` (`c ≠ 0`): `Φ(w₁, w₂) = (a * exp(c * w₁), w₂ * exp w₁)`
      have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
      let r₁ : ℝ := min (1 / 4) (1 / (20 * ‖c‖))
      have hr₁ : 0 < r₁ := lt_min (by norm_num) (by positivity)
      let U₁ : Set ℂ := {u₁ : ℂ | ‖u₁ / a - 1‖ < 1 / 2 ∧ c⁻¹ * log (u₁ / a) ∈ ball (0 : ℂ) r₁}
      have hU₁_open : IsOpen U₁ := by
        rw [isOpen_iff_mem_nhds]
        rintro u₁ ⟨hu1, hu2⟩
        have hslit : u₁ / a ∈ Complex.slitPlane :=
          mem_slitPlane_of_dist_one (by rwa [dist_eq_norm])
        have hcd : ContinuousAt (fun x : ℂ => c⁻¹ * log (x / a)) u₁ :=
          continuousAt_const.mul ((continuousAt_clog_helper hslit).comp
            (f := fun x : ℂ => x / a) (by fun_prop))
        have hc1 : Continuous (fun x : ℂ => ‖x / a - 1‖) := by fun_prop
        filter_upwards [(hc1.tendsto u₁).eventually (gt_mem_nhds hu1),
          hcd.eventually (isOpen_ball.mem_nhds hu2)] with x hx1 hx2 using ⟨hx1, hx2⟩
      let r₂ : ℝ := ‖a‖ / 20
      have hr₂ : 0 < r₂ := by positivity
      let V : Set (ℂ × ℂ) := ball (0 : ℂ) r₁ ×ˢ ball (0 : ℂ) r₂
      let U₀ : Set (ℂ × ℂ) := {u : ℂ × ℂ | u.1 ∈ U₁ ∧
        u.2 * exp (-(c⁻¹ * log (u.1 / a))) ∈ ball (0 : ℂ) r₂}
      have hU₀_open : IsOpen U₀ := by
        rw [isOpen_iff_mem_nhds]
        rintro u ⟨hu1, hu2⟩
        have hslit : u.1 / a ∈ Complex.slitPlane :=
          mem_slitPlane_of_dist_one (by rw [dist_eq_norm]; exact hu1.1)
        have hc2 : ContinuousAt
            (fun p : ℂ × ℂ => p.2 * exp (-(c⁻¹ * log (p.1 / a)))) u :=
          continuousAt_snd.mul (Complex.continuous_exp.continuousAt.comp
            ((continuousAt_const.mul ((continuousAt_clog_helper hslit).comp
              (f := fun p : ℂ × ℂ => p.1 / a) (by fun_prop))).neg))
        filter_upwards [(hU₁_open.preimage continuous_fst).mem_nhds hu1,
          hc2.eventually (isOpen_ball.mem_nhds hu2)] with p hp1 hp2 using ⟨hp1, hp2⟩
      let Φ : ℂ × ℂ → ℂ × ℂ := fun w => (a * exp (c * w.1), w.2 * exp w.1)
      let Ψ : ℂ × ℂ → ℂ × ℂ := fun u =>
        (c⁻¹ * log (u.1 / a), u.2 * exp (-(c⁻¹ * log (u.1 / a))))
      have hcw_le : ∀ w₁ ∈ ball (0 : ℂ) r₁, ‖c * w₁‖ < 1 / 12 := fun w₁ hw₁ => by
        have h1 : ‖w₁‖ < 1 / (20 * ‖c‖) :=
          lt_of_lt_of_le (mem_ball_zero_iff.mp hw₁) (min_le_right _ _)
        rw [norm_mul]
        calc ‖c‖ * ‖w₁‖ < ‖c‖ * (1 / (20 * ‖c‖)) := mul_lt_mul_of_pos_left h1 hnc
          _ = 1 / 20 := by field_simp [hnc.ne']
          _ < 1 / 12 := by norm_num
      have hlog_exp : ∀ w₁ ∈ ball (0 : ℂ) r₁, log (exp (c * w₁)) = c * w₁ := fun w₁ hw₁ => by
        have hlt := hcw_le w₁ hw₁
        have him1 : (c * w₁).im < Real.pi :=
          lt_of_le_of_lt (Complex.im_le_norm _) (by linarith [Real.two_le_pi])
        have him2 : -Real.pi < (c * w₁).im := by
          have := Complex.abs_im_le_norm (c * w₁)
          rw [abs_le] at this; linarith [Real.two_le_pi]
        exact Complex.log_exp him2 him1.le
      have hΦ_maps : MapsTo Φ V U₀ := fun w ⟨hw1, hw2⟩ => by
        have hcw := hcw_le w.1 hw1
        have hdiv : a * exp (c * w.1) / a = exp (c * w.1) := mul_div_cancel_left₀ _ ha
        have hexp1 : ‖exp (c * w.1) - 1‖ < 1 / 6 :=
          lt_of_le_of_lt (norm_exp_sub_one_le (by linarith)) (by linarith)
        have hclog : c⁻¹ * log (exp (c * w.1)) = w.1 := by
          rw [hlog_exp w.1 hw1, inv_mul_cancel_left₀ hc]
        refine ⟨⟨by rw [hdiv]; linarith, by rwa [hdiv, hclog]⟩, ?_⟩
        dsimp only [Φ]; rw [hdiv, hclog, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
        exact hw2
      have hUsub : U₀ ⊆ ball za.1 (wRad za) := fun u ⟨⟨hu1a, hu1b⟩, hu2⟩ => by
        have hu10 : u.1 ≠ 0 := by
          intro h0; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hu1a; linarith
        have hexp_u : a * exp (c * (c⁻¹ * log (u.1 / a))) = u.1 := by
          rw [mul_inv_cancel_left₀ hc, exp_log (div_ne_zero hu10 ha), mul_div_cancel₀ _ ha]
        have hcw := hcw_le _ hu1b
        have hd1 : dist u.1 a < ‖a‖ / 5 := by
          rw [dist_eq_norm, ← hexp_u, show a * exp (c * (c⁻¹ * log (u.1 / a))) - a =
            a * (exp (c * (c⁻¹ * log (u.1 / a))) - 1) by ring, norm_mul]
          have he : ‖exp (c * (c⁻¹ * log (u.1 / a))) - 1‖ ≤ 1 / 6 :=
            le_trans (norm_exp_sub_one_le (by linarith)) (by linarith)
          nlinarith
        have hd2 : dist u.2 0 < ‖a‖ / 5 := by
          set w₁ := c⁻¹ * log (u.1 / a)
          have hw₁ : ‖w₁‖ ≤ 1 / 4 := le_trans (mem_ball_zero_iff.mp hu1b).le (min_le_left _ _)
          have hew : ‖exp w₁‖ ≤ 2 := by
            have := norm_exp_sub_one_le (by linarith : ‖w₁‖ ≤ 1 / 2)
            have htr := norm_sub_norm_le (exp w₁) 1
            rw [norm_one] at htr; linarith
          have hu2_eq : u.2 = (u.2 * exp (-w₁)) * exp w₁ := by
            rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
          rw [dist_zero_right, hu2_eq, norm_mul]
          have h2lt : ‖u.2 * exp (-w₁)‖ < ‖a‖ / 20 := mem_ball_zero_iff.mp hu2
          have hnn : 0 ≤ ‖u.2 * exp (-w₁)‖ := norm_nonneg _
          have hen : 0 ≤ ‖exp w₁‖ := norm_nonneg _
          nlinarith
        rw [mem_ball, Prod.dist_eq, hwza]; exact max_lt hd1 hd2
      have hΨ_maps : MapsTo Ψ U₀ V := fun u ⟨⟨_, hu1b⟩, hu2⟩ => ⟨hu1b, hu2⟩
      have hleft : ∀ u ∈ U₀, Φ (Ψ u) = u := fun u ⟨⟨hu1a, _⟩, _⟩ => by
        have hu10 : u.1 ≠ 0 := by
          intro h0; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hu1a; linarith
        ext
        · dsimp [Φ, Ψ]
          rw [mul_inv_cancel_left₀ hc, exp_log (div_ne_zero hu10 ha), mul_div_cancel₀ _ ha]
        · dsimp [Φ, Ψ]; rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
      have hright : ∀ w ∈ V, Ψ (Φ w) = w := fun w ⟨hw1, _⟩ => by
        have hdiv : a * exp (c * w.1) / a = exp (c * w.1) := mul_div_cancel_left₀ _ ha
        have hclog : c⁻¹ * log (exp (c * w.1)) = w.1 := by
          rw [hlog_exp w.1 hw1, inv_mul_cancel_left₀ hc]
        ext
        · dsimp [Φ, Ψ]; rw [hdiv, hclog]
        · dsimp [Φ, Ψ]; rw [hdiv, hclog, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      have hΦd : DifferentiableOn ℂ Φ V := fun w _ =>
        (((differentiableAt_fst.const_mul c).cexp.const_mul a).prodMk
          (differentiableAt_snd.mul differentiableAt_fst.cexp)).differentiableWithinAt
      have hΨd : DifferentiableOn ℂ Ψ U₀ := fun u ⟨⟨hu1a, _⟩, _⟩ => by
        have hslit : u.1 / a ∈ Complex.slitPlane :=
          mem_slitPlane_of_dist_one (by rw [dist_eq_norm]; exact hu1a)
        have hdiv_f : HasFDerivAt (fun p : ℂ × ℂ => p.1 / a)
            (a⁻¹ • ContinuousLinearMap.fst ℂ ℂ ℂ) u :=
          (((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := u)).const_mul a⁻¹)
            |>.congr_of_eventuallyEq (Eventually.of_forall fun p => div_eq_inv_mul p.1 a)
        have hld0 : HasFDerivAt (Complex.log ∘ fun p : ℂ × ℂ => p.1 / a)
            ((u.1 / a)⁻¹ • (a⁻¹ • ContinuousLinearMap.fst ℂ ℂ ℂ)) u :=
          (Complex.hasDerivAt_log hslit).comp_hasFDerivAt u hdiv_f
        have hld : DifferentiableAt ℂ (fun p : ℂ × ℂ => c⁻¹ * log (p.1 / a)) u :=
          hld0.differentiableAt.const_mul c⁻¹
        exact (hld.prodMk (differentiableAt_snd.mul hld.neg.cexp)).differentiableWithinAt
      have htang : ∀ w ∈ V, fderiv ℂ Φ w (1, 0) = modelVec (.diag c) (Φ w) := fun w _ => by
        have hd1 : HasFDerivAt (fun p : ℂ × ℂ => a * exp (c * p.1))
            ((a * (exp (c * w.1) * c)) • ContinuousLinearMap.fst ℂ ℂ ℂ) w := by
          have h1 : HasFDerivAt (fun p : ℂ × ℂ => c * p.1)
              (c • ContinuousLinearMap.fst ℂ ℂ ℂ) w :=
            (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.const_mul c
          have h2 := (Complex.hasDerivAt_exp (c * w.1)).comp_hasFDerivAt w h1
          exact (h2.const_mul a).congr_fderiv (ContinuousLinearMap.ext fun p => by simp [mul_comm, mul_left_comm])
        have hd2 : HasFDerivAt (fun p : ℂ × ℂ => p.2 * exp p.1)
            (w.2 • (exp w.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) +
              exp w.1 • ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
          have he : HasFDerivAt (fun p : ℂ × ℂ => exp p.1)
              (exp w.1 • ContinuousLinearMap.fst ℂ ℂ ℂ) w :=
            (Complex.hasDerivAt_exp w.1).comp_hasFDerivAt w
              (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt
          exact (((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := w)).mul he).congr_fderiv
            (ContinuousLinearMap.ext fun p => by simp [mul_comm, mul_left_comm])
        rw [(hd1.prodMk hd2).fderiv]
        ext <;> simp [Φ, modelVec, mul_comm, mul_left_comm]
      obtain ⟨φ, hφ, htar, hsymm⟩ := isFoliatedChart_of_flowBox hsing hprop za
        (isOpen_ball.prod isOpen_ball) hU₀_open hUsub hΦ_maps hΨ_maps hleft hright hΦd hΨd htang
      let P : Set HopfM := φ.symm '' (ball (0 : ℂ) r₁ ×ˢ ({(0 : ℂ)} : Set ℂ))
      have hP : IsPlaque F P := ⟨φ, ball 0 r₁, 0, hφ, isOpen_ball,
        (convex_ball 0 r₁).isConnected (nonempty_ball.mpr hr₁),
        by rw [htar]; rintro ⟨w₁, w₂⟩ ⟨hw₁, hw₂⟩
           simp only [mem_singleton_iff] at hw₂; subst hw₂; exact ⟨hw₁, mem_ball_self hr₂⟩, rfl⟩
      have haU₁ : a ∈ U₁ := by simp [U₁, div_self ha, hr₁]
      obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU₁_open a haU₁
      refine ⟨δ, P, hδ, hP, fun b hb => ?_⟩
      obtain ⟨hb1, hb2⟩ := hδU hb
      have hb0 : b ≠ 0 := by
        intro h0; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hb1; linarith
      refine ⟨hb0, ⟨(c⁻¹ * log (b / a), 0), ⟨hb2, rfl⟩, ?_⟩⟩
      rw [hsymm _ ⟨hb2, mem_ball_self hr₂⟩]
      congr 1; apply Subtype.ext
      dsimp only [Φ]
      rw [mul_inv_cancel_left₀ hc, exp_log (div_ne_zero hb0 ha), mul_div_cancel₀ _ ha, zero_mul]
  -- Open-closed argument on connected `ℂ \ {0}`
  let S : Set ℂ := {a : ℂ | ∃ ha : a ≠ 0,
    PlaqueConnected F (hopfPi pt10) (hopfPi ⟨(a, 0), by simp [ha]⟩)}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro a ⟨ha, hpa⟩
    obtain ⟨δ, P, hδ, hP, hmem⟩ := hloc a ha
    obtain ⟨_, haP⟩ := hmem a (mem_ball_self hδ)
    filter_upwards [ball_mem_nhds a hδ] with b hb
    obtain ⟨hb0, hbP⟩ := hmem b hb
    exact ⟨hb0, plaqueConnected_trans hpa (plaqueConnected_of_plaque hP haP hbP)⟩
  have hSC_open : IsOpen ({a : ℂ | a ≠ 0} \ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro a ⟨ha, han⟩
    obtain ⟨δ, P, hδ, hP, hmem⟩ := hloc a ha
    obtain ⟨_, haP⟩ := hmem a (mem_ball_self hδ)
    filter_upwards [ball_mem_nhds a hδ] with b hb
    obtain ⟨hb0, hbP⟩ := hmem b hb
    exact ⟨hb0, fun ⟨_, hpb⟩ =>
      han ⟨ha, plaqueConnected_trans hpb (plaqueConnected_of_plaque hP hbP haP)⟩⟩
  have h1S : (1 : ℂ) ∈ S := by
    obtain ⟨δ, P, hδ, hP, hmem⟩ := hloc 1 one_ne_zero
    obtain ⟨_, h1P⟩ := hmem 1 (mem_ball_self hδ)
    exact ⟨one_ne_zero, plaqueConnected_of_plaque hP h1P h1P⟩
  intro a ha
  by_contra han
  have haS : a ∉ S := fun ⟨_, h⟩ => han h
  obtain ⟨x, _, hxS, hxC⟩ := isConnected_punctC.isPreconnected S ({b | b ≠ 0} \ S)
    hS_open hSC_open (fun y hy => by by_cases h : y ∈ S; exact Or.inl h; exact Or.inr ⟨hy, h⟩)
    ⟨1, one_ne_zero, h1S⟩ ⟨a, ha, ⟨ha, haS⟩⟩
  exact hxC.2 hxS

/-- Every point of the second coordinate axis `C₂ = {[(0, b)] : b ≠ 0}` is plaque-connected to
`hopfPi pt01 ∈ hopfA` when `m = .vert` or `m = .diag c` (`c ≠ 0`). -/
lemma axis2_plaqueConnected_pt01 {F : SingularHolomorphicFoliation hopfAtlas}
    (hsing : singSet F = ∅) {m : FoliationModel}
    (hm : m = .vert ∨ ∃ c : ℂ, c ≠ 0 ∧ m = .diag c)
    (hprop : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
      ∃ μ : ℂ, μ ≠ 0 ∧ locVec F z u = μ • modelVec m u) :
    ∀ (b : ℂ) (hb : b ≠ 0),
      PlaqueConnected F (hopfPi pt01) (hopfPi ⟨(0, b), by simp [hb]⟩) := by
  have hloc : ∀ (b : ℂ) (hb : b ≠ 0), ∃ (δ : ℝ) (P : Set HopfM),
      0 < δ ∧ IsPlaque F P ∧
      ∀ (a : ℂ) (ha : a ∈ ball b δ),
        ∃ ha0 : a ≠ 0, hopfPi ⟨(0, a), by simp [ha0]⟩ ∈ P := by
    intro b hb
    let zb : WType := ⟨(0, b), by simp [hb]⟩
    have hnb : 0 < ‖b‖ := norm_pos_iff.mpr hb
    have hwzb : wRad zb = ‖b‖ / 5 := by simp [wRad, zb]
    rcases hm with rfl | ⟨c, hc, rfl⟩
    · -- Vertical model `.vert`: `Φ(w₁, w₂) = (w₂, b + w₁)`
      let r₀ : ℝ := ‖b‖ / 10
      have hr₀ : 0 < r₀ := by positivity
      let V : Set (ℂ × ℂ) := ball 0 r₀ ×ˢ ball 0 r₀
      let U₀ : Set (ℂ × ℂ) := ball 0 r₀ ×ˢ ball b r₀
      have hUsub : U₀ ⊆ ball zb.1 (wRad zb) := fun u ⟨hu1, hu2⟩ => by
        rw [mem_ball, Prod.dist_eq, hwzb]
        exact max_lt (lt_trans (by simpa [zb] using hu1) (by dsimp [r₀]; linarith))
          (lt_trans hu2 (by dsimp [r₀]; linarith))
      obtain ⟨φ, hφ, htar, hsymm⟩ := isFoliatedChart_of_flowBox hsing hprop zb
        (isOpen_ball.prod isOpen_ball) (isOpen_ball.prod isOpen_ball) hUsub
        (Φ := fun w => (w.2, b + w.1)) (Ψ := fun u => (u.2 - b, u.1))
        (V := V) (U₀ := U₀)
        (fun w ⟨hw1, hw2⟩ => ⟨hw2, by simpa [dist_eq_norm] using mem_ball_zero_iff.mp hw1⟩)
        (fun u ⟨hu1, hu2⟩ => ⟨by simpa [mem_ball_zero_iff, dist_eq_norm] using hu2, hu1⟩)
        (fun u _ => by ext <;> simp) (fun w _ => by ext <;> simp)
        (fun _ _ => (differentiableAt_snd.prodMk (differentiableAt_fst.const_add b))
          |>.differentiableWithinAt)
        (fun _ _ => ((differentiableAt_snd.sub_const b).prodMk differentiableAt_fst)
          |>.differentiableWithinAt)
        (fun w _ => by
          have hd : HasFDerivAt (fun p : ℂ × ℂ => (p.2, b + p.1))
              ((ContinuousLinearMap.snd ℂ ℂ ℂ).prod (ContinuousLinearMap.fst ℂ ℂ ℂ)) w :=
            (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.prodMk
              ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.const_add b)
          rw [hd.fderiv]; rfl)
      let P : Set HopfM := φ.symm '' (ball (0 : ℂ) r₀ ×ˢ ({(0 : ℂ)} : Set ℂ))
      have hP : IsPlaque F P := ⟨φ, ball 0 r₀, 0, hφ, isOpen_ball,
        (convex_ball 0 r₀).isConnected (nonempty_ball.mpr hr₀),
        by rw [htar]; rintro ⟨w₁, w₂⟩ ⟨hw₁, hw₂⟩
           simp only [mem_singleton_iff] at hw₂; subst hw₂; exact ⟨hw₁, mem_ball_self hr₀⟩, rfl⟩
      refine ⟨r₀, P, hr₀, hP, fun a ha => ?_⟩
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        have : ‖b‖ < ‖b‖ / 10 := by simpa [r₀, dist_comm] using mem_ball.mp ha
        linarith
      have hab : a - b ∈ ball (0 : ℂ) r₀ := by simpa [mem_ball_zero_iff, dist_eq_norm] using ha
      refine ⟨ha0, ⟨(a - b, 0), ⟨hab, rfl⟩, ?_⟩⟩
      rw [hsymm (a - b, 0) ⟨hab, mem_ball_self hr₀⟩]
      congr 1; ext <;> simp
    · -- Diagonal model `.diag c` (`c ≠ 0`): `Φ(w₁, w₂) = (w₂ * exp(c * w₁), b * exp w₁)`
      have hnc : 0 < ‖c‖ := norm_pos_iff.mpr hc
      let r₁ : ℝ := min (1 / 20) (1 / (4 * ‖c‖))
      have hr₁ : 0 < r₁ := lt_min (by norm_num) (by positivity)
      let U₂ : Set ℂ := {u₂ : ℂ | ‖u₂ / b - 1‖ < 1 / 2 ∧ log (u₂ / b) ∈ ball (0 : ℂ) r₁}
      have hU₂_open : IsOpen U₂ := by
        rw [isOpen_iff_mem_nhds]
        rintro u₂ ⟨hu1, hu2⟩
        have hslit : u₂ / b ∈ Complex.slitPlane :=
          mem_slitPlane_of_dist_one (by rwa [dist_eq_norm])
        have hcd : ContinuousAt (fun x : ℂ => log (x / b)) u₂ :=
          (continuousAt_clog_helper hslit).comp (f := fun x : ℂ => x / b) (by fun_prop)
        have hc1 : Continuous (fun x : ℂ => ‖x / b - 1‖) := by fun_prop
        filter_upwards [(hc1.tendsto u₂).eventually (gt_mem_nhds hu1),
          hcd.eventually (isOpen_ball.mem_nhds hu2)] with x hx1 hx2 using ⟨hx1, hx2⟩
      let r₂ : ℝ := ‖b‖ / 20
      have hr₂ : 0 < r₂ := by positivity
      let V : Set (ℂ × ℂ) := ball (0 : ℂ) r₁ ×ˢ ball (0 : ℂ) r₂
      let U₀ : Set (ℂ × ℂ) := {u : ℂ × ℂ | u.2 ∈ U₂ ∧
        u.1 * exp (-(c * log (u.2 / b))) ∈ ball (0 : ℂ) r₂}
      have hU₀_open : IsOpen U₀ := by
        rw [isOpen_iff_mem_nhds]
        rintro u ⟨hu1, hu2⟩
        have hslit : u.2 / b ∈ Complex.slitPlane :=
          mem_slitPlane_of_dist_one (by rw [dist_eq_norm]; exact hu1.1)
        have hc2 : ContinuousAt
            (fun p : ℂ × ℂ => p.1 * exp (-(c * log (p.2 / b)))) u :=
          continuousAt_fst.mul (Complex.continuous_exp.continuousAt.comp
            ((continuousAt_const.mul ((continuousAt_clog_helper hslit).comp
              (f := fun p : ℂ × ℂ => p.2 / b) (by fun_prop))).neg))
        filter_upwards [(hU₂_open.preimage continuous_snd).mem_nhds hu1,
          hc2.eventually (isOpen_ball.mem_nhds hu2)] with p hp1 hp2 using ⟨hp1, hp2⟩
      let Φ : ℂ × ℂ → ℂ × ℂ := fun w => (w.2 * exp (c * w.1), b * exp w.1)
      let Ψ : ℂ × ℂ → ℂ × ℂ := fun u => (log (u.2 / b), u.1 * exp (-(c * log (u.2 / b))))
      have hlog_exp : ∀ w₁ ∈ ball (0 : ℂ) r₁, log (exp w₁) = w₁ := fun w₁ hw₁ => by
        have hlt : ‖w₁‖ < 1 / 20 := lt_of_lt_of_le (mem_ball_zero_iff.mp hw₁) (min_le_left _ _)
        have him := Complex.abs_im_le_norm w₁
        rw [abs_le] at him
        exact Complex.log_exp (by linarith [Real.two_le_pi]) (by linarith [Real.two_le_pi])
      have hΦ_maps : MapsTo Φ V U₀ := fun w ⟨hw1, hw2⟩ => by
        have hlt : ‖w.1‖ < 1 / 20 := lt_of_lt_of_le (mem_ball_zero_iff.mp hw1) (min_le_left _ _)
        have hdiv : b * exp w.1 / b = exp w.1 := mul_div_cancel_left₀ _ hb
        have hexp1 : ‖exp w.1 - 1‖ < 1 / 6 :=
          lt_of_le_of_lt (norm_exp_sub_one_le (by linarith)) (by linarith)
        refine ⟨⟨by rw [hdiv]; linarith, by rwa [hdiv, hlog_exp w.1 hw1]⟩, ?_⟩
        dsimp only [Φ]
        rw [hdiv, hlog_exp w.1 hw1, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
        exact hw2
      have hUsub : U₀ ⊆ ball zb.1 (wRad zb) := fun u ⟨⟨hu2a, hu2b⟩, hu1⟩ => by
        have hu20 : u.2 ≠ 0 := by
          intro h0; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hu2a; linarith
        set w₁ := log (u.2 / b)
        have hw₁ : ‖w₁‖ < 1 / 20 := lt_of_lt_of_le (mem_ball_zero_iff.mp hu2b) (min_le_left _ _)
        have hcw₁ : ‖c * w₁‖ ≤ 1 / 4 := by
          have h1 : ‖w₁‖ ≤ 1 / (4 * ‖c‖) :=
            le_trans (mem_ball_zero_iff.mp hu2b).le (min_le_right _ _)
          rw [norm_mul]
          calc ‖c‖ * ‖w₁‖ ≤ ‖c‖ * (1 / (4 * ‖c‖)) := mul_le_mul_of_nonneg_left h1 hnc.le
            _ = 1 / 4 := by field_simp [hnc.ne']
        have hd2 : dist u.2 b < ‖b‖ / 5 := by
          have heq : b * exp w₁ = u.2 := by
            dsimp [w₁]; rw [exp_log (div_ne_zero hu20 hb), mul_div_cancel₀ _ hb]
          rw [dist_eq_norm, ← heq, show b * exp w₁ - b = b * (exp w₁ - 1) by ring, norm_mul]
          have he : ‖exp w₁ - 1‖ ≤ 1 / 10 :=
            le_trans (norm_exp_sub_one_le (by linarith)) (by linarith)
          nlinarith
        have hd1 : dist u.1 0 < ‖b‖ / 5 := by
          have hew : ‖exp (c * w₁)‖ ≤ 2 := by
            have := norm_exp_sub_one_le (by linarith : ‖c * w₁‖ ≤ 1 / 2)
            have htr := norm_sub_norm_le (exp (c * w₁)) 1
            rw [norm_one] at htr; linarith
          have hu1_eq : u.1 = (u.1 * exp (-(c * w₁))) * exp (c * w₁) := by
            rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
          rw [dist_zero_right, hu1_eq, norm_mul]
          have h1lt : ‖u.1 * exp (-(c * w₁))‖ < ‖b‖ / 20 := mem_ball_zero_iff.mp hu1
          have hnn : 0 ≤ ‖u.1 * exp (-(c * w₁))‖ := norm_nonneg _
          have hen : 0 ≤ ‖exp (c * w₁)‖ := norm_nonneg _
          nlinarith
        rw [mem_ball, Prod.dist_eq, hwzb]; exact max_lt hd1 hd2
      have hΨ_maps : MapsTo Ψ U₀ V := fun u ⟨⟨_, hu2b⟩, hu1⟩ => ⟨hu2b, hu1⟩
      have hleft : ∀ u ∈ U₀, Φ (Ψ u) = u := fun u ⟨⟨hu2a, _⟩, _⟩ => by
        have hu20 : u.2 ≠ 0 := by
          intro h0; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hu2a; linarith
        ext
        · dsimp [Φ, Ψ]; rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
        · dsimp [Φ, Ψ]; rw [exp_log (div_ne_zero hu20 hb), mul_div_cancel₀ _ hb]
      have hright : ∀ w ∈ V, Ψ (Φ w) = w := fun w ⟨hw1, _⟩ => by
        have hdiv : b * exp w.1 / b = exp w.1 := mul_div_cancel_left₀ _ hb
        ext
        · dsimp [Φ, Ψ]; rw [hdiv, hlog_exp w.1 hw1]
        · dsimp [Φ, Ψ]; rw [hdiv, hlog_exp w.1 hw1, mul_assoc, ← exp_add, add_neg_cancel,
            exp_zero, mul_one]
      have hΦd : DifferentiableOn ℂ Φ V := fun w _ =>
        ((differentiableAt_snd.mul ((differentiableAt_fst.const_mul c).cexp)).prodMk
          (differentiableAt_fst.cexp.const_mul b)).differentiableWithinAt
      have hΨd : DifferentiableOn ℂ Ψ U₀ := fun u ⟨⟨hu2a, _⟩, _⟩ => by
        have hslit : u.2 / b ∈ Complex.slitPlane :=
          mem_slitPlane_of_dist_one (by rw [dist_eq_norm]; exact hu2a)
        have hdiv_f : HasFDerivAt (fun p : ℂ × ℂ => p.2 / b)
            (b⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ) u :=
          (((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := u)).const_mul b⁻¹)
            |>.congr_of_eventuallyEq (Eventually.of_forall fun p => div_eq_inv_mul p.2 b)
        have hld0 : HasFDerivAt (Complex.log ∘ fun p : ℂ × ℂ => p.2 / b)
            ((u.2 / b)⁻¹ • (b⁻¹ • ContinuousLinearMap.snd ℂ ℂ ℂ)) u :=
          (Complex.hasDerivAt_log hslit).comp_hasFDerivAt u hdiv_f
        have hld : DifferentiableAt ℂ (fun p : ℂ × ℂ => log (p.2 / b)) u :=
          hld0.differentiableAt
        exact (hld.prodMk (differentiableAt_fst.mul (hld.const_mul c).neg.cexp))
          |>.differentiableWithinAt
      have htang : ∀ w ∈ V, fderiv ℂ Φ w (1, 0) = modelVec (.diag c) (Φ w) := fun w _ => by
        have hce : HasFDerivAt (fun p : ℂ × ℂ => exp (c * p.1))
            ((exp (c * w.1) * c) • ContinuousLinearMap.fst ℂ ℂ ℂ) w := by
          exact ((Complex.hasDerivAt_exp (c * w.1)).comp_hasFDerivAt w
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.const_mul c)).congr_fderiv
            (ContinuousLinearMap.ext fun p => by simp [mul_comm, mul_left_comm])
        have hd1 : HasFDerivAt (fun p : ℂ × ℂ => p.2 * exp (c * p.1))
            (w.2 • ((exp (c * w.1) * c) • ContinuousLinearMap.fst ℂ ℂ ℂ) +
              exp (c * w.1) • ContinuousLinearMap.snd ℂ ℂ ℂ) w := by
          exact (((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt (x := w)).mul hce).congr_fderiv
            (ContinuousLinearMap.ext fun p => by simp [mul_comm, mul_left_comm])
        have hd2 : HasFDerivAt (fun p : ℂ × ℂ => b * exp p.1)
            ((b * exp w.1) • ContinuousLinearMap.fst ℂ ℂ ℂ) w := by
          exact (((Complex.hasDerivAt_exp w.1).comp_hasFDerivAt w
            (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt).const_mul b).congr_fderiv
            (ContinuousLinearMap.ext fun p => by simp [mul_comm, mul_left_comm])
        rw [(hd1.prodMk hd2).fderiv]
        ext <;> simp [Φ, modelVec, mul_comm, mul_left_comm]
      obtain ⟨φ, hφ, htar, hsymm⟩ := isFoliatedChart_of_flowBox hsing hprop zb
        (isOpen_ball.prod isOpen_ball) hU₀_open hUsub hΦ_maps hΨ_maps hleft hright hΦd hΨd htang
      let P : Set HopfM := φ.symm '' (ball (0 : ℂ) r₁ ×ˢ ({(0 : ℂ)} : Set ℂ))
      have hP : IsPlaque F P := ⟨φ, ball 0 r₁, 0, hφ, isOpen_ball,
        (convex_ball 0 r₁).isConnected (nonempty_ball.mpr hr₁),
        by rw [htar]; rintro ⟨w₁, w₂⟩ ⟨hw₁, hw₂⟩
           simp only [mem_singleton_iff] at hw₂; subst hw₂; exact ⟨hw₁, mem_ball_self hr₂⟩, rfl⟩
      have hbU₂ : b ∈ U₂ := by simp [U₂, div_self hb, hr₁]
      obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU₂_open b hbU₂
      refine ⟨δ, P, hδ, hP, fun a ha => ?_⟩
      obtain ⟨ha1, ha2⟩ := hδU ha
      have ha0 : a ≠ 0 := by
        intro h0; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at ha1; linarith
      refine ⟨ha0, ⟨(log (a / b), 0), ⟨ha2, rfl⟩, ?_⟩⟩
      rw [hsymm _ ⟨ha2, mem_ball_self hr₂⟩]
      congr 1; apply Subtype.ext
      dsimp only [Φ]
      rw [zero_mul, exp_log (div_ne_zero ha0 hb), mul_div_cancel₀ _ hb]
  let S : Set ℂ := {b : ℂ | ∃ hb : b ≠ 0,
    PlaqueConnected F (hopfPi pt01) (hopfPi ⟨(0, b), by simp [hb]⟩)}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨hb, hpb⟩
    obtain ⟨δ, P, hδ, hP, hmem⟩ := hloc b hb
    obtain ⟨_, hbP⟩ := hmem b (mem_ball_self hδ)
    filter_upwards [ball_mem_nhds b hδ] with a ha
    obtain ⟨ha0, haP⟩ := hmem a ha
    exact ⟨ha0, plaqueConnected_trans hpb (plaqueConnected_of_plaque hP hbP haP)⟩
  have hSC_open : IsOpen ({b : ℂ | b ≠ 0} \ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro b ⟨hb, hbn⟩
    obtain ⟨δ, P, hδ, hP, hmem⟩ := hloc b hb
    obtain ⟨_, hbP⟩ := hmem b (mem_ball_self hδ)
    filter_upwards [ball_mem_nhds b hδ] with a ha
    obtain ⟨ha0, haP⟩ := hmem a ha
    exact ⟨ha0, fun ⟨_, hpa⟩ =>
      hbn ⟨hb, plaqueConnected_trans hpa (plaqueConnected_of_plaque hP haP hbP)⟩⟩
  have h1S : (1 : ℂ) ∈ S := by
    obtain ⟨δ, P, hδ, hP, hmem⟩ := hloc 1 one_ne_zero
    obtain ⟨_, h1P⟩ := hmem 1 (mem_ball_self hδ)
    exact ⟨one_ne_zero, plaqueConnected_of_plaque hP h1P h1P⟩
  intro b hb
  by_contra hbn
  have hbS : b ∉ S := fun ⟨_, h⟩ => hbn h
  obtain ⟨x, _, hxS, hxC⟩ := isConnected_punctC.isPreconnected S ({a | a ≠ 0} \ S)
    hS_open hSC_open (fun y hy => by by_cases h : y ∈ S; exact Or.inl h; exact Or.inr ⟨hy, h⟩)
    ⟨1, one_ne_zero, h1S⟩ ⟨b, hb, ⟨hb, hbS⟩⟩
  exact hxC.2 hxS

/-! ### Section 5: Triviality of holonomy on all off-axis leaves and main theorem -/

/-- Exact kernel characterization of the transverse derivative of any holomorphic foliated chart:
for `hopfPi u ∈ φ.source`, `v ∈ ker d(Prod.snd ∘ φ ∘ (hopfChart u).symm)_{u.1}` iff `v` is a
complex scalar multiple of `modelVec m u.1`. -/
lemma foliatedChart_snd_fderiv_iff {F : SingularHolomorphicFoliation hopfAtlas}
    {m : FoliationModel}
    (hprop : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
      ∃ μ : ℂ, μ ≠ 0 ∧ locVec F z u = μ • modelVec m u)
    {φ : OpenPartialHomeomorph HopfM (ℂ × ℂ)} (hφ : IsFoliatedChart F φ)
    (u : WType) (hu : hopfPi u ∈ φ.source) (v : ℂ × ℂ) :
    fderiv ℂ (fun x : ℂ × ℂ => (φ ((hopfChart u).symm x)).2) u.1 v = 0 ↔
      ∃ a : ℂ, v = a • modelVec m u.1 := by
  let ψ : ℂ × ℂ → ℂ × ℂ := φ ∘ (hopfChart u).symm
  let χ : ℂ × ℂ → ℂ × ℂ := (hopfChart u) ∘ φ.symm
  set w₀ : ℂ × ℂ := φ (hopfPi u)
  have hw₀ : w₀ ∈ φ.target := φ.map_source hu
  have hu_src : hopfPi u ∈ (hopfChart u).source := ⟨u, mem_ball_self (wRad_pos u), rfl⟩
  have hu_eq : hopfChart u (hopfPi u) = u.1 :=
    hopfChartFun_apply u (mem_ball_self (wRad_pos u))
  have hu_symm : (hopfChart u).symm u.1 = hopfPi u := by
    change hopfChartInv u u.1 = hopfPi u
    rw [hopfChartInv_eq u (mem_ball_self (wRad_pos u))]
  have hw_symm : φ.symm w₀ = hopfPi u := φ.left_inv hu
  have hUψ : IsOpen ((hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ.source) :=
    (hopfChart u).continuousOn_invFun.isOpen_inter_preimage (hopfChart u).open_target φ.open_source
  have hUχ : IsOpen (φ.target ∩ φ.symm ⁻¹' (hopfChart u).source) :=
    φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target (hopfChart u).open_source
  have hu_in : u.1 ∈ (hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ.source :=
    ⟨mem_ball_self (wRad_pos u), mem_preimage.mpr (by rwa [hu_symm])⟩
  have hw_in : w₀ ∈ φ.target ∩ φ.symm ⁻¹' (hopfChart u).source :=
    ⟨hw₀, mem_preimage.mpr (by rwa [hw_symm])⟩
  have hψd : DifferentiableAt ℂ ψ u.1 := (hφ.2.1 u u.1 hu_in).differentiableAt (hUψ.mem_nhds hu_in)
  have hχd : DifferentiableAt ℂ χ w₀ := (hφ.2.2.1 u w₀ hw_in).differentiableAt (hUχ.mem_nhds hw_in)
  have hψw : ψ u.1 = w₀ := by dsimp [ψ]; rw [hu_symm]
  have hχu : χ w₀ = u.1 := by dsimp [χ]; rw [hw_symm, hu_eq]
  -- Left inverses `ψ ∘ χ =ᶠ id` near `w₀` and `χ ∘ ψ =ᶠ id` near `u.1`
  have hψχ : (ψ ∘ χ) =ᶠ[nhds w₀] id := by
    filter_upwards [hUχ.mem_nhds hw_in] with w ⟨hw1, hw2⟩
    dsimp [ψ, χ]; rw [(hopfChart u).left_inv hw2, φ.right_inv hw1]
  have hχψ : (χ ∘ ψ) =ᶠ[nhds u.1] id := by
    filter_upwards [hUψ.mem_nhds hu_in] with x ⟨hx1, hx2⟩
    dsimp [ψ, χ]; rw [φ.left_inv hx2, (hopfChart u).right_inv hx1]
  have hcomp1 : ∀ y : ℂ × ℂ, fderiv ℂ ψ u.1 (fderiv ℂ χ w₀ y) = y := fun y => by
    have h1 := congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ × ℂ => L y) hψχ.fderiv_eq
    rw [fderiv_comp w₀ (hχu ▸ hψd) hχd, ContinuousLinearMap.comp_apply, fderiv_id,
      ContinuousLinearMap.id_apply, hχu] at h1
    exact h1
  have hcomp2 : ∀ x : ℂ × ℂ, fderiv ℂ χ w₀ (fderiv ℂ ψ u.1 x) = x := fun x => by
    have h1 := congrArg (fun L : ℂ × ℂ →L[ℂ] ℂ × ℂ => L x) hχψ.fderiv_eq
    rw [fderiv_comp u.1 (hψw ▸ hχd) hψd, ContinuousLinearMap.comp_apply, fderiv_id,
      ContinuousLinearMap.id_apply, hψw] at h1
    exact h1
  -- Show `fderiv ℂ χ w₀ (1, 0) = λ • modelVec m u.1` with `λ ≠ 0`
  have htang : ∃ lam : ℂ, lam ≠ 0 ∧ fderiv ℂ χ w₀ (1, 0) = lam • modelVec m u.1 := by
    have hu_b : u.1 ∈ ball u.1 (locRad F u) := mem_ball_self (locRad_pos F u)
    set α := (pullData F u).1.2.1
    set k := (pullData F u).1.2.2
    have hdom : hopfPi u ∈ F.dom α := pullData_dom F u hu_b
    have hch : hopfChart (F.chartIdx α) (hopfPi u) = gRaw k u.1 := pullData_chart F u hu_b
    obtain ⟨c₁, hc₁⟩ := hφ.2.2.2 α w₀ hw₀ (by rwa [hw_symm])
    rw [hw_symm] at hc₁
    -- Relate `(hopfChart (F.chartIdx α)) ∘ φ.symm` to `gRaw k ∘ χ` near `w₀`
    have hev : ((hopfChart (F.chartIdx α)) ∘ φ.symm) =ᶠ[nhds w₀] (gRaw k ∘ χ) := by
      have htr : ((hopfChart (F.chartIdx α)) ∘ (hopfChart u).symm) =ᶠ[nhds u.1] gRaw k := by
        filter_upwards [ball_mem_nhds u.1 (locRad_pos F u)] with x hx
        have hxb : x ∈ ball u.1 (wRad u) := lt_of_lt_of_le hx (locRad_le F u)
        dsimp only [Function.comp_apply]
        change hopfChart (F.chartIdx α) (hopfChartInv u x) = gRaw k x
        rw [hopfChartInv_eq u hxb]
        exact pullData_chart F u hx
      have h1 := (hχd.continuousAt.tendsto).eventually (hχu ▸ htr)
      filter_upwards [hUχ.mem_nhds hw_in, h1] with w ⟨_, hw2⟩ hgw
      dsimp only [Function.comp_apply, χ] at hgw ⊢
      rwa [(hopfChart u).left_inv hw2] at hgw
    change fderiv ℂ ((hopfChart (F.chartIdx α)) ∘ φ.symm) w₀ (1, 0) = _ at hc₁
    rw [hev.fderiv_eq, fderiv_comp w₀ (differentiable_gRaw k (χ w₀)) hχd,
      ContinuousLinearMap.comp_apply, fderiv_gRaw] at hc₁
    obtain ⟨μ, hμ_ne, hμ_eq⟩ := hprop u u.1 hu_b
    have hvec_eq : gRaw (-k) (F.vec α (hopfChart (F.chartIdx α) (hopfPi u))) =
        μ • modelVec m u.1 := by
      rw [hch]; exact hμ_eq
    have happ := congrArg (gRaw (-k)) hc₁
    have hgsmul : ∀ (a : ℂ) (y : ℂ × ℂ), gRaw (-k) (a • y) = a • gRaw (-k) y := fun a y => by
      ext <;> simp [gRaw, mul_left_comm]
    change gRaw (-k) (gRaw k _) = gRaw (-k) (c₁ • F.vec α (hopfChart (F.chartIdx α) (hopfPi u))) at happ
    rw [← gRaw_add, neg_add_cancel, gRaw_zero, hgsmul, hvec_eq, smul_smul] at happ
    refine ⟨c₁ * μ, fun h0 => ?_, happ⟩
    rw [h0, zero_smul] at happ
    have := hcomp1 (1, 0); rw [happ, map_zero] at this
    exact one_ne_zero (congrArg Prod.fst this).symm
  obtain ⟨lam, hlam_ne, hlam_eq⟩ := htang
  have hψ_mv : fderiv ℂ ψ u.1 (modelVec m u.1) = (lam⁻¹, 0) := by
    have h1 := hcomp1 (1, 0)
    rw [hlam_eq, map_smul] at h1
    have h2 := congrArg (lam⁻¹ • ·) h1
    rw [inv_smul_smul₀ hlam_ne] at h2
    simpa using h2
  have hsnd : fderiv ℂ (fun x : ℂ × ℂ => (φ ((hopfChart u).symm x)).2) u.1 v =
      (fderiv ℂ ψ u.1 v).2 := by
    have hd : HasFDerivAt (Prod.snd ∘ ψ)
        ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (fderiv ℂ ψ u.1)) u.1 :=
      (ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp u.1 hψd.hasFDerivAt
    change fderiv ℂ (Prod.snd ∘ ψ) u.1 v = _
    rw [hd.fderiv]; rfl
  rw [hsnd]
  refine ⟨fun h0 => ⟨(fderiv ℂ ψ u.1 v).1 * lam, ?_⟩, fun ⟨a, ha⟩ => ?_⟩
  · have heq : fderiv ℂ ψ u.1 v =
        fderiv ℂ ψ u.1 (((fderiv ℂ ψ u.1 v).1 * lam) • modelVec m u.1) := by
      rw [map_smul, hψ_mv]
      ext
      · simp [mul_assoc, mul_inv_cancel₀ hlam_ne]
      · simp [h0]
    have := congrArg (fderiv ℂ χ w₀) heq
    rwa [hcomp2, hcomp2] at this
  · rw [ha, map_smul, hψ_mv]; simp

/-- Local injectivity near `0` of a 1D holomorphic map with nonzero derivative at `0`. -/
lemma holomorphic_local_inj {q : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hq : DifferentiableOn ℂ q (ball 0 R)) (hd : deriv q 0 ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ η ≤ R ∧
      ∀ z₁ ∈ ball (0 : ℂ) η, ∀ z₂ ∈ ball (0 : ℂ) η, q z₁ = q z₂ → z₁ = z₂ := by
  have hsd : HasStrictDerivAt q (deriv q 0) 0 :=
    (hq.analyticAt (ball_mem_nhds 0 hR)).hasStrictDerivAt
  have hpos : 0 < ‖deriv q 0‖ / 2 := half_pos (norm_pos_iff.mpr hd)
  have hev := hsd.hasStrictFDerivAt.isLittleO.bound hpos
  obtain ⟨η₀, hη₀, hbd⟩ := Metric.eventually_nhds_iff.mp hev
  let η : ℝ := min R η₀
  refine ⟨η, lt_min hR hη₀, min_le_left _ _, fun z₁ hz₁ z₂ hz₂ heq => ?_⟩
  have hp : dist (z₁, z₂) ((0 : ℂ), (0 : ℂ)) < η₀ := by
    rw [Prod.dist_eq]
    exact max_lt (lt_of_lt_of_le hz₁ (min_le_right _ _)) (lt_of_lt_of_le hz₂ (min_le_right _ _))
  have hb := hbd hp
  have hb' : ‖deriv q 0‖ * ‖z₁ - z₂‖ ≤ ‖deriv q 0‖ / 2 * ‖z₁ - z₂‖ := by
    have h0 : ‖q z₁ - q z₂ - (z₁ - z₂) * deriv q 0‖ ≤ ‖deriv q 0‖ / 2 * ‖z₁ - z₂‖ := hb
    rw [heq, sub_self, zero_sub, norm_neg, norm_mul, mul_comm ‖z₁ - z₂‖] at h0
    exact h0
  by_contra hne
  have hzn : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  nlinarith

/-- For any holomorphic transversal `σ` at `p ∈ φ.source` and foliated chart `φ`, the transverse
coordinate `z ↦ (φ (σ z)).2` is locally injective near `0`. -/
lemma transversal_snd_local_inj {F : SingularHolomorphicFoliation hopfAtlas}
    {m : FoliationModel}
    (hprop : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
      ∃ μ : ℂ, μ ≠ 0 ∧ locVec F z u = μ • modelVec m u)
    {p : HopfM} {σ₀ : ℂ → HopfM} {r : ℝ}
    (hσ : IsHolomorphicTransversal F p σ₀ r)
    {φ : OpenPartialHomeomorph HopfM (ℂ × ℂ)} (hφ : IsFoliatedChart F φ) (hp : p ∈ φ.source) :
    ∃ η : ℝ, 0 < η ∧ η ≤ r ∧
      ∀ z₁ ∈ ball (0 : ℂ) η, ∀ z₂ ∈ ball (0 : ℂ) η,
        (φ (σ₀ z₁)).2 = (φ (σ₀ z₂)).2 → z₁ = z₂ := by
  obtain ⟨u, hpu⟩ := hopfPi_surjective p
  subst hpu
  obtain ⟨hr, hσ0, hσc, _, hσd, hσtr⟩ := hσ
  have hu_src : hopfPi u ∈ (hopfChart u).source := ⟨u, mem_ball_self (wRad_pos u), rfl⟩
  have hpre : ∀ᶠ z in nhds (0 : ℂ), z ∈ ball (0 : ℂ) r ∧
      σ₀ z ∈ (hopfChart u).source ∧ σ₀ z ∈ φ.source := by
    have hc0 : ContinuousAt σ₀ 0 := (hσc 0 (mem_ball_self hr)).continuousAt (ball_mem_nhds 0 hr)
    filter_upwards [ball_mem_nhds (0 : ℂ) hr,
      hc0.eventually (hσ0.symm ▸ (hopfChart u).open_source.mem_nhds hu_src),
      hc0.eventually (hσ0.symm ▸ φ.open_source.mem_nhds hp)] with z h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨R, hR, hRsub⟩ := Metric.eventually_nhds_iff.mp hpre
  let q : ℂ → ℂ := fun z => (φ (σ₀ z)).2
  let g : ℂ × ℂ → ℂ := fun x => (φ ((hopfChart u).symm x)).2
  have hgd_at : ∀ x ∈ (hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ.source,
      DifferentiableAt ℂ g x := fun x hx => by
    have hUo : IsOpen ((hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ.source) :=
      (hopfChart u).continuousOn_invFun.isOpen_inter_preimage (hopfChart u).open_target
        φ.open_source
    exact differentiable_snd.differentiableAt.comp x
      ((hφ.2.1 u x hx).differentiableAt (hUo.mem_nhds hx))
  have hσu_at : ∀ z ∈ ball (0 : ℂ) R, DifferentiableAt ℂ ((hopfChart u) ∘ σ₀) z := fun z hz => by
    have hUo : IsOpen (ball (0 : ℂ) r ∩ σ₀ ⁻¹' (hopfChart u).source) :=
      hσc.isOpen_inter_preimage isOpen_ball (hopfChart u).open_source
    have hm : z ∈ ball (0 : ℂ) r ∩ σ₀ ⁻¹' (hopfChart u).source :=
      ⟨(hRsub hz).1, (hRsub hz).2.1⟩
    exact (hσd u z hm).differentiableAt (hUo.mem_nhds hm)
  have hq_eq : ∀ z ∈ ball (0 : ℂ) R, q z = g (((hopfChart u) ∘ σ₀) z) := fun z hz => by
    dsimp [q, g]; rw [(hopfChart u).left_inv (hRsub hz).2.1]
  have hqd : DifferentiableOn ℂ q (ball 0 R) := fun z hz => by
    obtain ⟨_, h2, h3⟩ := hRsub hz
    have hxin : ((hopfChart u) ∘ σ₀) z ∈ (hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ.source :=
      ⟨(hopfChart u).map_source h2,
       mem_preimage.mpr (by dsimp only [Function.comp_apply]; rwa [(hopfChart u).left_inv h2])⟩
    exact (((hgd_at _ hxin).comp z (hσu_at z hz)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hz) fun ζ hζ => hq_eq ζ hζ))
      |>.differentiableWithinAt
  have hq0_ne : deriv q 0 ≠ 0 := by
    intro h0
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
    have hu0 : ((hopfChart u) ∘ σ₀) 0 = u.1 := by
      dsimp; rw [hσ0]; exact hopfChartFun_apply u (mem_ball_self (wRad_pos u))
    have huin : u.1 ∈ (hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ.source :=
      ⟨mem_ball_self (wRad_pos u),
       mem_preimage.mpr (by change hopfChartInv u u.1 ∈ _; rwa [hopfChartInv_eq u (mem_ball_self (wRad_pos u))])⟩
    have hchain : deriv q 0 = fderiv ℂ g u.1 (deriv ((hopfChart u) ∘ σ₀) 0) := by
      have hev : q =ᶠ[nhds (0 : ℂ)] (g ∘ ((hopfChart u) ∘ σ₀)) :=
        eventually_of_mem (ball_mem_nhds 0 hR) hq_eq
      rw [hev.deriv_eq]
      have hfdg : HasFDerivAt g (fderiv ℂ g u.1) (((hopfChart u) ∘ σ₀) 0) :=
        hu0.symm ▸ (hgd_at u.1 huin).hasFDerivAt
      exact (hfdg.comp_hasDerivAt 0 (hσu_at 0 h0b).hasDerivAt).deriv
    rw [hchain] at h0
    obtain ⟨a, ha⟩ := (foliatedChart_snd_fderiv_iff hprop hφ u hp _).mp h0
    have hub : u.1 ∈ ball u.1 (locRad F u) := mem_ball_self (locRad_pos F u)
    set α := (pullData F u).1.2.1
    set k := (pullData F u).1.2.2
    have hdom : hopfPi u ∈ F.dom α := pullData_dom F u hub
    have hch : hopfChart (F.chartIdx α) (hopfPi u) = gRaw k u.1 := pullData_chart F u hub
    have hevα : ((hopfChart (F.chartIdx α)) ∘ σ₀) =ᶠ[nhds (0 : ℂ)]
        (gRaw k ∘ ((hopfChart u) ∘ σ₀)) := by
      have h1 := ((hσu_at 0 h0b).continuousAt.tendsto).eventually
        (hu0 ▸ ball_mem_nhds u.1 (locRad_pos F u))
      filter_upwards [ball_mem_nhds (0 : ℂ) hR, h1] with z hz hzb
      have hzb' : hopfChart u (σ₀ z) ∈ ball u.1 (locRad F u) := by
        have h0 : dist (hopfChart u (σ₀ z)) (((hopfChart u) ∘ σ₀) 0) < locRad F u := hzb
        rwa [hu0] at h0
      obtain ⟨_, h2, _⟩ := hRsub hz
      have hσ_eq : σ₀ z =
          hopfPi ⟨hopfChart u (σ₀ z), ball_wRad_ne_zero u (lt_of_lt_of_le hzb' (locRad_le F u))⟩ := by
        rw [← hopfChartInv_eq u (lt_of_lt_of_le hzb' (locRad_le F u))]
        exact ((hopfChart u).left_inv h2).symm
      exact (congrArg (hopfChart (F.chartIdx α)) hσ_eq).trans (pullData_chart F u hzb')
    have hdα : deriv ((hopfChart (F.chartIdx α)) ∘ σ₀) 0 =
        gRaw k (deriv ((hopfChart u) ∘ σ₀) 0) := by
      rw [hevα.deriv_eq]
      have hfg : HasFDerivAt (gRaw k) (fderiv ℂ (gRaw k) u.1) (((hopfChart u) ∘ σ₀) 0) :=
        hu0.symm ▸ (differentiable_gRaw k u.1).hasFDerivAt
      have h1 := (hfg.comp_hasDerivAt 0 (hσu_at 0 h0b).hasDerivAt).deriv
      rwa [fderiv_gRaw] at h1
    obtain ⟨c, _, hc⟩ := modelVec_to_foliation_vec hprop u α hdom k hch
    have hgsmul : ∀ (b : ℂ) (y : ℂ × ℂ), gRaw k (b • y) = b • gRaw k y := fun b y => by
      ext <;> simp [gRaw, mul_left_comm]
    rw [ha, hgsmul, hc, smul_smul] at hdα
    exact hσtr α hdom (a * c) hdα
  obtain ⟨η, hη, hηR, hinj⟩ := holomorphic_local_inj hR hqd hq0_ne
  have hRr : R ≤ r := by
    by_contra hgt; push Not at hgt
    have hz : dist ((r : ℝ) : ℂ) 0 < R := by
      rw [dist_zero_right, norm_real, Real.norm_of_nonneg hr.le]; exact hgt
    have hc := mem_ball_zero_iff.mp (hRsub hz).1
    rw [norm_real, Real.norm_of_nonneg hr.le] at hc; linarith
  exact ⟨η, hη, le_trans hηR hRr, hinj⟩

/-- Two foliated charts `φ₁, φ₂` containing `q` have identical local `.2` level sets near `q`. -/
lemma foliatedChart_same_level_near {F : SingularHolomorphicFoliation hopfAtlas}
    {m : FoliationModel}
    (hprop : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
      ∃ μ : ℂ, μ ≠ 0 ∧ locVec F z u = μ • modelVec m u)
    {φ₁ φ₂ : OpenPartialHomeomorph HopfM (ℂ × ℂ)}
    (hφ₁ : IsFoliatedChart F φ₁) (hφ₂ : IsFoliatedChart F φ₂)
    {q : HopfM} (hq₁ : q ∈ φ₁.source) (hq₂ : q ∈ φ₂.source) :
    ∃ U : Set HopfM, IsOpen U ∧ q ∈ U ∧ U ⊆ φ₁.source ∧ U ⊆ φ₂.source ∧
      ∀ p₁ ∈ U, ∀ p₂ ∈ U, (φ₁ p₁).2 = (φ₁ p₂).2 → (φ₂ p₁).2 = (φ₂ p₂).2 := by
  set w₀ : ℂ × ℂ := φ₁ q
  have hopen_tr : IsOpen (φ₁.target ∩ φ₁.symm ⁻¹' φ₂.source) :=
    φ₁.continuousOn_invFun.isOpen_inter_preimage φ₁.open_target φ₂.open_source
  have hw₀_in : w₀ ∈ φ₁.target ∩ φ₁.symm ⁻¹' φ₂.source :=
    ⟨φ₁.map_source hq₁, mem_preimage.mpr (by dsimp only [w₀]; rwa [φ₁.left_inv hq₁])⟩
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp hopen_tr w₀ hw₀_in
  let B : Set (ℂ × ℂ) := ball w₀.1 ε ×ˢ ball w₀.2 ε
  have hBsub : B ⊆ φ₁.target ∩ φ₁.symm ⁻¹' φ₂.source := fun w ⟨h1, h2⟩ =>
    hεsub (by rw [mem_ball, Prod.dist_eq]; exact max_lt h1 h2)
  -- Show `x ↦ (φ₂ (φ₁.symm (x, y))).2` has zero derivative on `ball w₀.1 ε` for every `y ∈ ball w₀.2 ε`
  have hconst_x : ∀ y ∈ ball w₀.2 ε, ∀ x₁ ∈ ball w₀.1 ε, ∀ x₂ ∈ ball w₀.1 ε,
      (φ₂ (φ₁.symm (x₁, y))).2 = (φ₂ (φ₁.symm (x₂, y))).2 := by
    intro y hy
    let f : ℂ → ℂ := fun x => (φ₂ (φ₁.symm (x, y))).2
    have hderiv0 : ∀ x ∈ ball w₀.1 ε, HasDerivAt f 0 x := fun x hx => by
      obtain ⟨h1, h2⟩ := hBsub (a := (x, y)) ⟨hx, hy⟩
      obtain ⟨u, hu_eq⟩ := hopfPi_surjective (φ₁.symm (x, y))
      have hu_src : hopfPi u ∈ (hopfChart u).source := ⟨u, mem_ball_self (wRad_pos u), rfl⟩
      have hu1 : hopfPi u ∈ φ₁.source := hu_eq ▸ φ₁.map_target h1
      have hu2 : hopfPi u ∈ φ₂.source := hu_eq ▸ h2
      have hUχ : IsOpen (φ₁.target ∩ φ₁.symm ⁻¹' (hopfChart u).source) :=
        φ₁.continuousOn_invFun.isOpen_inter_preimage φ₁.open_target (hopfChart u).open_source
      have hUψ : IsOpen ((hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ₂.source) :=
        (hopfChart u).continuousOn_invFun.isOpen_inter_preimage (hopfChart u).open_target
          φ₂.open_source
      have hxy_in : (x, y) ∈ φ₁.target ∩ φ₁.symm ⁻¹' (hopfChart u).source :=
        ⟨h1, mem_preimage.mpr (by rwa [← hu_eq])⟩
      have hu_in : u.1 ∈ (hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ₂.source :=
        ⟨mem_ball_self (wRad_pos u),
         mem_preimage.mpr (by change hopfChartInv u u.1 ∈ _; rwa [hopfChartInv_eq u (mem_ball_self (wRad_pos u))])⟩
      have hχd : DifferentiableAt ℂ ((hopfChart u) ∘ φ₁.symm) (x, y) :=
        (hφ₁.2.2.1 u (x, y) hxy_in).differentiableAt (hUχ.mem_nhds hxy_in)
      have hgd : DifferentiableAt ℂ (fun v => (φ₂ ((hopfChart u).symm v)).2) u.1 :=
        differentiable_snd.differentiableAt.comp u.1
          ((hφ₂.2.1 u u.1 hu_in).differentiableAt (hUψ.mem_nhds hu_in))
      have hχ0 : ((hopfChart u) ∘ φ₁.symm) (x, y) = u.1 := by
        change hopfChart u (φ₁.symm (x, y)) = u.1
        rw [← hu_eq]; exact hopfChartFun_apply u (mem_ball_self (wRad_pos u))
      have hins : HasDerivAt (fun ζ : ℂ => (ζ, y)) (1, 0) x :=
        (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
      have hsub_d : HasDerivAt (fun ζ : ℂ => ((hopfChart u) ∘ φ₁.symm) (ζ, y))
          (fderiv ℂ ((hopfChart u) ∘ φ₁.symm) (x, y) (1, 0)) x :=
        hχd.hasFDerivAt.comp_hasDerivAt x hins
      let g₂ : ℂ × ℂ → ℂ := fun v => (φ₂ ((hopfChart u).symm v)).2
      have hcomp_d : HasDerivAt (fun ζ : ℂ => g₂ (((hopfChart u) ∘ φ₁.symm) (ζ, y)))
          (fderiv ℂ g₂ u.1 (fderiv ℂ ((hopfChart u) ∘ φ₁.symm) (x, y) (1, 0))) x := by
        have h0 : HasFDerivAt g₂ (fderiv ℂ g₂ u.1) (((hopfChart u) ∘ φ₁.symm) (x, y)) := by
          rw [hχ0]; exact hgd.hasFDerivAt
        simpa [Function.comp_def] using h0.comp_hasDerivAt x hsub_d
      -- Show `fderiv ℂ ((hopfChart u) ∘ φ₁.symm) (x, y) (1, 0)` is killed by `fderiv ℂ g u.1`!
      have hv_mv : ∃ a : ℂ,
          fderiv ℂ ((hopfChart u) ∘ φ₁.symm) (x, y) (1, 0) = a • modelVec m u.1 := by
        refine (foliatedChart_snd_fderiv_iff hprop hφ₁ u hu1 _).mp ?_
        have hU₁ : IsOpen ((hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ₁.source) :=
          (hopfChart u).continuousOn_invFun.isOpen_inter_preimage (hopfChart u).open_target
            φ₁.open_source
        have hu1_in : u.1 ∈ (hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ₁.source :=
          ⟨mem_ball_self (wRad_pos u),
           mem_preimage.mpr (by change hopfChartInv u u.1 ∈ _; rwa [hopfChartInv_eq u (mem_ball_self (wRad_pos u))])⟩
        let g₁ : ℂ × ℂ → ℂ := fun v => (φ₁ ((hopfChart u).symm v)).2
        have hψ₁d : DifferentiableAt ℂ g₁ u.1 :=
          differentiable_snd.differentiableAt.comp u.1
            ((hφ₁.2.1 u u.1 hu1_in).differentiableAt (hU₁.mem_nhds hu1_in))
        have hcd : HasDerivAt (fun ζ : ℂ => g₁ (((hopfChart u) ∘ φ₁.symm) (ζ, y)))
            (fderiv ℂ g₁ u.1 (fderiv ℂ ((hopfChart u) ∘ φ₁.symm) (x, y) (1, 0))) x := by
          have h0 : HasFDerivAt g₁ (fderiv ℂ g₁ u.1) (((hopfChart u) ∘ φ₁.symm) (x, y)) := by
            rw [hχ0]; exact hψ₁d.hasFDerivAt
          simpa [Function.comp_def] using h0.comp_hasDerivAt x hsub_d
        have hev1 : (fun ζ : ℂ => (φ₁ ((hopfChart u).symm (hopfChart u (φ₁.symm (ζ, y))))).2)
            =ᶠ[nhds x] fun _ => y := by
          filter_upwards [(hins.continuousAt.tendsto).eventually (hUχ.mem_nhds hxy_in)]
            with ζ ⟨hζ1, hζ2⟩
          rw [(hopfChart u).left_inv hζ2, φ₁.right_inv hζ1]
        exact (hcd.congr_of_eventuallyEq hev1.symm).unique (hasDerivAt_const x y)
      have hzero : fderiv ℂ (fun v => (φ₂ ((hopfChart u).symm v)).2) u.1
          (fderiv ℂ ((hopfChart u) ∘ φ₁.symm) (x, y) (1, 0)) = 0 :=
        (foliatedChart_snd_fderiv_iff hprop hφ₂ u hu2 _).mpr hv_mv
      rw [hzero] at hcomp_d
      refine hcomp_d.congr_of_eventuallyEq ?_
      filter_upwards [(hins.continuousAt.tendsto).eventually (hUχ.mem_nhds hxy_in)]
        with ζ ⟨_, hζ2⟩
      dsimp [f, g₂]; rw [(hopfChart u).left_inv hζ2]
    exact fun x₁ hx₁ x₂ hx₂ =>
      IsOpen.is_const_of_deriv_eq_zero (𝕜 := ℂ) isOpen_ball (convex_ball w₀.1 ε).isPreconnected
        (fun z hz => (hderiv0 z hz).differentiableAt.differentiableWithinAt)
        (fun z hz => (hderiv0 z hz).deriv) hx₁ hx₂
  let U : Set HopfM := φ₁.source ∩ φ₁ ⁻¹' B
  have hUo : IsOpen U := φ₁.continuousOn_toFun.isOpen_inter_preimage φ₁.open_source
    (isOpen_ball.prod isOpen_ball)
  have hU2 : U ⊆ φ₂.source := fun p ⟨hp1, hpB⟩ => by
    have h2 : φ₁.symm (φ₁ p) ∈ φ₂.source := (hBsub hpB).2
    rwa [φ₁.left_inv hp1] at h2
  refine ⟨U, hUo, ⟨hq₁, mem_ball_self hε, mem_ball_self hε⟩, inter_subset_left, hU2,
    fun p₁ ⟨hp1, h1x, h1y⟩ p₂ ⟨hp2, h2x, _⟩ heq => ?_⟩
  have h1 := hconst_x (φ₁ p₁).2 h1y (φ₁ p₁).1 h1x (φ₁ p₂).1 h2x
  have he1 : φ₁.symm ((φ₁ p₁).1, (φ₁ p₁).2) = p₁ := by rw [Prod.mk.eta]; exact φ₁.left_inv hp1
  have he2 : φ₁.symm ((φ₁ p₂).1, (φ₁ p₁).2) = p₂ := by
    rw [heq, Prod.mk.eta]; exact φ₁.left_inv hp2
  rwa [he1, he2] at h1

/-- Global holomorphic flow of `modelVec m` on `ℂ × ℂ`. -/
noncomputable def modelFlow : FoliationModel → ℂ → ℂ × ℂ → ℂ × ℂ
  | .horiz, τ, z => (z.1 + τ, z.2)
  | .vert, τ, z => (z.1, z.2 + τ)
  | .diag c, τ, z => (z.1 * exp (c * τ), z.2 * exp τ)

lemma modelFlow_zero (m : FoliationModel) (z : ℂ × ℂ) : modelFlow m 0 z = z := by
  cases m <;> simp [modelFlow]

lemma modelFlow_add (m : FoliationModel) (τ₁ τ₂ : ℂ) (z : ℂ × ℂ) :
    modelFlow m (τ₁ + τ₂) z = modelFlow m τ₁ (modelFlow m τ₂ z) := by
  cases m with
  | horiz => refine Prod.ext (by simp [modelFlow]; ring) rfl
  | vert => refine Prod.ext rfl (by simp [modelFlow]; ring)
  | diag c =>
    refine Prod.ext (by simp [modelFlow, mul_add, exp_add]; ring)
      (by simp [modelFlow, mul_add, exp_add]; ring)

lemma continuous_modelFlow (m : FoliationModel) :
    Continuous (fun p : ℂ × (ℂ × ℂ) => modelFlow m p.1 p.2) := by
  cases m with
  | horiz =>
    have h1 : Continuous (fun p : ℂ × (ℂ × ℂ) => p.2.1 + p.1) := by fun_prop
    have h2 : Continuous (fun p : ℂ × (ℂ × ℂ) => p.2.2) := by fun_prop
    exact h1.prodMk h2
  | vert =>
    have h1 : Continuous (fun p : ℂ × (ℂ × ℂ) => p.2.1) := by fun_prop
    have h2 : Continuous (fun p : ℂ × (ℂ × ℂ) => p.2.2 + p.1) := by fun_prop
    exact h1.prodMk h2
  | diag c =>
    have h1 : Continuous (fun p : ℂ × (ℂ × ℂ) => p.2.1 * exp (c * p.1)) := by fun_prop
    have h2 : Continuous (fun p : ℂ × (ℂ × ℂ) => p.2.2 * exp p.1) := by fun_prop
    exact h1.prodMk h2

lemma hasDerivAt_modelFlow (m : FoliationModel) (z : ℂ × ℂ) (τ : ℂ) :
    HasDerivAt (fun ξ : ℂ => modelFlow m ξ z) (modelVec m (modelFlow m τ z)) τ := by
  cases m with
  | horiz =>
    exact ((hasDerivAt_id τ).const_add z.1).prodMk (hasDerivAt_const τ z.2)
  | vert =>
    exact (hasDerivAt_const τ z.1).prodMk ((hasDerivAt_id τ).const_add z.2)
  | diag c =>
    have h1 : HasDerivAt (fun ξ : ℂ => z.1 * exp (c * ξ)) (c * (z.1 * exp (c * τ))) τ := by
      have hc := ((Complex.hasDerivAt_exp (c * τ)).comp τ
        ((hasDerivAt_id τ).const_mul c)).const_mul z.1
      exact hc.congr_deriv (by ring)
    have h2 : HasDerivAt (fun ξ : ℂ => z.2 * exp ξ) (z.2 * exp τ) τ :=
      (Complex.hasDerivAt_exp τ).const_mul z.2
    exact h1.prodMk h2

/-- Local invariance of `(φ (hopfPi ⟨modelFlow m ξ z, _⟩)).2` on a complex disc of flow times `ξ`. -/
lemma modelFlow_snd_const_ball {F : SingularHolomorphicFoliation hopfAtlas}
    {m : FoliationModel}
    (hprop : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
      ∃ μ : ℂ, μ ≠ 0 ∧ locVec F z u = μ • modelVec m u)
    {φ : OpenPartialHomeomorph HopfM (ℂ × ℂ)} (hφ : IsFoliatedChart F φ)
    {z : ℂ × ℂ} {τ₀ : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hne : ∀ ξ ∈ ball τ₀ ε, modelFlow m ξ z ≠ 0)
    (hsrc : ∀ (ξ : ℂ) (hξ : ξ ∈ ball τ₀ ε), hopfPi ⟨modelFlow m ξ z, hne ξ hξ⟩ ∈ φ.source) :
    ∀ (ξ : ℂ) (hξ : ξ ∈ ball τ₀ ε),
      (φ (hopfPi ⟨modelFlow m ξ z, hne ξ hξ⟩)).2 =
        (φ (hopfPi ⟨modelFlow m τ₀ z, hne τ₀ (mem_ball_self hε)⟩)).2 := by
  classical
  let f : ℂ → ℂ := fun ξ =>
    if h : ξ ∈ ball τ₀ ε then (φ (hopfPi ⟨modelFlow m ξ z, hne ξ h⟩)).2 else 0
  have hd0 : ∀ ξ ∈ ball τ₀ ε, HasDerivAt f 0 ξ := fun ξ hξ => by
    let u : WType := ⟨modelFlow m ξ z, hne ξ hξ⟩
    have huφ : hopfPi u ∈ φ.source := hsrc ξ hξ
    have hU : IsOpen ((hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ.source) :=
      (hopfChart u).continuousOn_invFun.isOpen_inter_preimage (hopfChart u).open_target
        φ.open_source
    have hu_in : u.1 ∈ (hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ.source :=
      ⟨mem_ball_self (wRad_pos u),
       mem_preimage.mpr (by change hopfChartInv u u.1 ∈ _; rwa [hopfChartInv_eq u (mem_ball_self (wRad_pos u))])⟩
    have hgd : DifferentiableAt ℂ (fun v => (φ ((hopfChart u).symm v)).2) u.1 :=
      differentiable_snd.differentiableAt.comp u.1
        ((hφ.2.1 u u.1 hu_in).differentiableAt (hU.mem_nhds hu_in))
    have hmf : HasDerivAt (fun ζ : ℂ => modelFlow m ζ z) (modelVec m u.1) ξ :=
      hasDerivAt_modelFlow m z ξ
    have hcd := hgd.hasFDerivAt.comp_hasDerivAt ξ hmf
    have hzero : fderiv ℂ (fun v => (φ ((hopfChart u).symm v)).2) u.1 (modelVec m u.1) = 0 :=
      (foliatedChart_snd_fderiv_iff hprop hφ u huφ _).mpr ⟨1, (one_smul _ _).symm⟩
    rw [hzero] at hcd
    refine hcd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hξ,
      (hmf.continuousAt.tendsto).eventually (ball_mem_nhds u.1 (wRad_pos u))] with ζ hζ hζb
    dsimp only [f, Function.comp_apply]
    rw [dif_pos hζ]
    change (φ (hopfPi _)).2 = (φ (hopfChartInv u (modelFlow m ζ z))).2
    rw [hopfChartInv_eq u hζb]
  intro ξ hξ
  have heq := IsOpen.is_const_of_deriv_eq_zero (𝕜 := ℂ) isOpen_ball (convex_ball τ₀ ε).isPreconnected
    (fun ζ hζ => (hd0 ζ hζ).differentiableAt.differentiableWithinAt)
    (fun ζ hζ => (hd0 ζ hζ).deriv) hξ (mem_ball_self hε)
  have h1 : f ξ = (φ (hopfPi ⟨modelFlow m ξ z, hne ξ hξ⟩)).2 := dif_pos hξ
  have h2 : f τ₀ = (φ (hopfPi ⟨modelFlow m τ₀ z, hne τ₀ (mem_ball_self hε)⟩)).2 :=
    dif_pos (mem_ball_self hε)
  rwa [h1, h2] at heq

/-- Invariance of `(φ (hopfPi ⟨modelFlow m (τ s) z, _⟩)).2` along any continuous time path `τ` on
`Icc a b`. -/
lemma modelFlow_snd_const_Icc {F : SingularHolomorphicFoliation hopfAtlas}
    {m : FoliationModel}
    (hprop : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
      ∃ μ : ℂ, μ ≠ 0 ∧ locVec F z u = μ • modelVec m u)
    {φ : OpenPartialHomeomorph HopfM (ℂ × ℂ)} (hφ : IsFoliatedChart F φ)
    {a b : ℝ} (hab : a ≤ b) {τ : ℝ → ℂ} (hτ : ContinuousOn τ (Icc a b)) {z : ℂ × ℂ}
    (hne : ∀ s ∈ Icc a b, modelFlow m (τ s) z ≠ 0)
    (hsrc : ∀ (s : ℝ) (hs : s ∈ Icc a b), hopfPi ⟨modelFlow m (τ s) z, hne s hs⟩ ∈ φ.source) :
    (φ (hopfPi ⟨modelFlow m (τ b) z, hne b (right_mem_Icc.mpr hab)⟩)).2 =
      (φ (hopfPi ⟨modelFlow m (τ a) z, hne a (left_mem_Icc.mpr hab)⟩)).2 := by
  -- Locally constant on connected `Icc a b`!
  have hloc : ∀ (s₀ : ℝ) (hs₀ : s₀ ∈ Icc a b), ∃ δ > (0 : ℝ),
      ∀ (s : ℝ) (hs : s ∈ Icc a b), dist s s₀ < δ →
        (φ (hopfPi ⟨modelFlow m (τ s) z, hne s hs⟩)).2 =
          (φ (hopfPi ⟨modelFlow m (τ s₀) z, hne s₀ hs₀⟩)).2 := by
    intro s₀ hs₀
    let u₀ : WType := ⟨modelFlow m (τ s₀) z, hne s₀ hs₀⟩
    have hpre : IsOpen {v : WType | hopfPi v ∈ φ.source} :=
      φ.open_source.preimage continuous_quot_mk
    have hmfc : Continuous (fun ξ : ℂ => modelFlow m ξ z) :=
      (continuous_modelFlow m).comp (continuous_id.prodMk continuous_const)
    have hev : ∀ᶠ ξ in nhds (τ s₀), ∃ h0 : modelFlow m ξ z ≠ 0,
        hopfPi ⟨modelFlow m ξ z, h0⟩ ∈ φ.source := by
      obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hpre u₀ (hsrc s₀ hs₀)
      filter_upwards [(hmfc.tendsto (τ s₀)).eventually
        (ball_mem_nhds u₀.1 (lt_min hr (wRad_pos u₀)))] with ξ hξ
      have h0 : modelFlow m ξ z ≠ 0 :=
        ball_wRad_ne_zero u₀ (lt_of_lt_of_le hξ (min_le_right _ _))
      exact ⟨h0, hrsub (show dist (⟨modelFlow m ξ z, h0⟩ : WType) u₀ < r from
        lt_of_lt_of_le hξ (min_le_left _ _))⟩
    obtain ⟨ε, hε, hεall⟩ := Metric.eventually_nhds_iff.mp hev
    have hconst := modelFlow_snd_const_ball hprop hφ hε
      (fun ξ hξ => (hεall hξ).1) (fun ξ hξ => (hεall hξ).2)
    obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp (hτ s₀ hs₀) ε hε
    exact ⟨δ, hδ, fun s hs hds => hconst (τ s) (hδc hs hds)⟩
  let val0 : ℂ := (φ (hopfPi ⟨modelFlow m (τ a) z, hne a (left_mem_Icc.mpr hab)⟩)).2
  let S : Set ℝ := {s : ℝ | ∃ hs : s ∈ Icc a b,
    (φ (hopfPi ⟨modelFlow m (τ s) z, hne s hs⟩)).2 = val0}
  have hSo : IsOpen {s : ℝ | s ∈ Icc a b → s ∈ S} := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    by_cases hmem : s ∈ Icc a b
    · obtain ⟨_, hvs⟩ := hs hmem
      obtain ⟨δ, hδ, hδeq⟩ := hloc s hmem
      filter_upwards [ball_mem_nhds s hδ] with t ht htm
        using ⟨htm, (hδeq t htm ht).trans hvs⟩
    · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hmem] with t ht htm
        using False.elim (ht htm)
  have hCo : IsOpen {s : ℝ | s ∈ Icc a b → s ∉ S} := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    by_cases hmem : s ∈ Icc a b
    · obtain ⟨δ, hδ, hδeq⟩ := hloc s hmem
      filter_upwards [ball_mem_nhds s hδ] with t ht htm ⟨_, hvt⟩
        using hs hmem ⟨hmem, (hδeq t htm ht).symm.trans hvt⟩
    · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hmem] with t ht htm
        using False.elim (ht htm)
  by_contra hne_b
  have hbS : b ∉ S := fun ⟨_, h⟩ => hne_b h
  obtain ⟨x, hx, hx1, hx2⟩ := isPreconnected_Icc
    {s | s ∈ Icc a b → s ∈ S} {s | s ∈ Icc a b → s ∉ S} hSo hCo
    (fun t ht => by by_cases h : t ∈ S; exact Or.inl fun _ => h; exact Or.inr fun _ => h)
    ⟨a, left_mem_Icc.mpr hab, fun _ => ⟨left_mem_Icc.mpr hab, rfl⟩⟩
    ⟨b, right_mem_Icc.mpr hab, fun _ => hbS⟩
  exact hx2 hx (hx1 hx)

/-- Continuous path lifting across `hopfPi : WType → HopfM` on `[0, 1]`. -/
lemma lift_path_hopfPi {γ : ℝ → HopfM} (hγ : ContinuousOn γ (Icc 0 1))
    (z₀ : WType) (h0 : hopfPi z₀ = γ 0) :
    ∃ γt : ℝ → WType, ContinuousOn γt (Icc 0 1) ∧ γt 0 = z₀ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, hopfPi (γt s) = γ s := by
  -- Use uniform Lebesgue-step lifting: find `N ≥ 1` so every step of size `1 / N` lies in one `hopfChart`!
  have hstep_ex : ∃ N : ℕ, 1 ≤ N ∧ ∀ k < N, ∃ z : WType,
      ∀ s ∈ Icc ((k : ℝ) / N) (((k : ℝ) + 1) / N), γ s ∈ (hopfChart z).source := by
    have hcov : ∀ s ∈ Icc (0 : ℝ) 1, ∃ δ > (0 : ℝ), ∃ z : WType,
        ∀ t ∈ Icc (0 : ℝ) 1, dist t s < δ → γ t ∈ (hopfChart z).source := by
      intro s hs
      obtain ⟨z, hz⟩ := hopfPi_surjective (γ s)
      have hsrc : γ s ∈ (hopfChart z).source := hz ▸ ⟨z, mem_ball_self (wRad_pos z), rfl⟩
      obtain ⟨δ, hδ, hδc⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hγ s hs).eventually ((hopfChart z).open_source.mem_nhds hsrc))
      exact ⟨δ, hδ, z, fun t ht hd => hδc ⟨hd, ht⟩⟩
    have hcov' : ∀ s : ℝ, ∃ δ > (0 : ℝ), ∃ z : WType,
        s ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc (0 : ℝ) 1, dist t s < δ → γ t ∈ (hopfChart z).source :=
      fun s => by
        by_cases hs : s ∈ Icc (0 : ℝ) 1
        · obtain ⟨d, hd, z, hz⟩ := hcov s hs; exact ⟨d, hd, z, fun _ => hz⟩
        · exact ⟨1, zero_lt_one, z₀, fun h => False.elim (hs h)⟩
    choose δ hδ zch hzch using hcov'
    obtain ⟨Fset, hFsub, hFcov⟩ := isCompact_Icc.elim_nhds_subcover
      (fun s => ball s (δ s / 2)) (fun s _ => ball_mem_nhds s (half_pos (hδ s)))
    have hFne : Fset.Nonempty := by
      obtain ⟨s, hs, _⟩ := mem_iUnion₂.mp (hFcov (left_mem_Icc.mpr zero_le_one))
      exact ⟨s, hs⟩
    obtain ⟨s₀, hs₀, hmin⟩ := Finset.exists_min_image Fset (fun s => δ s / 2) hFne
    have hη : 0 < δ s₀ / 2 := half_pos (hδ s₀)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
    refine ⟨N + 1, Nat.succ_pos N, fun k hk => ?_⟩
    have ha_in : (k : ℝ) / ((N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk.le)⟩
    obtain ⟨sc, hsc, hsc_b⟩ := mem_iUnion₂.mp (hFcov ha_in)
    have hscI : sc ∈ Icc (0 : ℝ) 1 := hFsub sc hsc
    refine ⟨zch sc, fun s hs => hzch sc hscI s ⟨le_trans ha_in.1 hs.1,
      le_trans hs.2 ((div_le_one (by positivity)).mpr (by exact_mod_cast hk))⟩ ?_⟩
    have hlen : dist s ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) < δ s₀ / 2 := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      have h1 : s - (k : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ 1 / ((N + 1 : ℕ) : ℝ) := by
        have := hs.2; field_simp at this ⊢; linarith
      exact lt_of_le_of_lt h1 (by simpa using hN)
    have hle : δ s₀ / 2 ≤ δ sc / 2 := hmin sc hsc
    have hds : dist ((k : ℝ) / ((N + 1 : ℕ) : ℝ)) sc < δ sc / 2 := mem_ball.mp hsc_b
    exact lt_of_le_of_lt (dist_triangle s _ sc) (by linarith)
  obtain ⟨N, hN1, hsteps⟩ := hstep_ex
  have hNp : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN1)
  -- Build lift inductively on `Icc 0 (j / N)` for `j ≤ N`
  have hind : ∀ j : ℕ, j ≤ N → ∃ γt : ℝ → WType,
      ContinuousOn γt (Icc 0 ((j : ℝ) / N)) ∧ γt 0 = z₀ ∧
      ∀ s ∈ Icc (0 : ℝ) ((j : ℝ) / N), hopfPi (γt s) = γ s := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨fun _ => z₀, continuousOn_const, rfl, fun s hs => ?_⟩
      simp only [Nat.cast_zero, zero_div] at hs
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      rwa [hs0]
    | succ k ih =>
      intro hk
      obtain ⟨γ₁, hγ₁c, hγ₁0, hγ₁p⟩ := ih (Nat.le_of_succ_le hk)
      obtain ⟨zc, hzc⟩ := hsteps k hk
      set a : ℝ := (k : ℝ) / N
      set b : ℝ := ((k + 1 : ℕ) : ℝ) / N
      have ha0 : 0 ≤ a := by positivity
      have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hNp.le
      have hb_eq : b = ((k : ℝ) + 1) / N := by dsimp [b]; push_cast; ring
      have hzc' : ∀ s ∈ Icc a b, γ s ∈ (hopfChart zc).source := fun s hs =>
        hzc s (hb_eq ▸ hs)
      -- Match `hopfChart zc (γ a)` with `γ₁ a` via `gAct m`
      have hpa : hopfPi (γ₁ a) = γ a := hγ₁p a ⟨ha0, le_rfl⟩
      have hca_t : hopfChart zc (γ a) ∈ ball zc.1 (wRad zc) :=
        (hopfChart zc).map_source (hzc' a ⟨le_rfl, hab⟩)
      let wa : WType := ⟨hopfChart zc (γ a), ball_wRad_ne_zero zc hca_t⟩
      have hwa : hopfPi wa = hopfPi (γ₁ a) := by
        rw [hpa, ← hopfChartInv_eq zc hca_t]
        exact (hopfChart zc).left_inv (hzc' a ⟨le_rfl, hab⟩)
      obtain ⟨m, hm⟩ := hopfPi_eq_iff.mp hwa
      classical
      let seg : ℝ → WType := fun s =>
        if hs : s ∈ Icc a b then
          gAct m ⟨hopfChart zc (γ s),
            ball_wRad_ne_zero zc ((hopfChart zc).map_source (hzc' s hs))⟩
        else γ₁ a
      have hseg_a : seg a = γ₁ a := by
        have hs0 : seg a = gAct m ⟨hopfChart zc (γ a),
            ball_wRad_ne_zero zc ((hopfChart zc).map_source (hzc' a ⟨le_rfl, hab⟩))⟩ :=
          dif_pos ⟨le_rfl, hab⟩
        rw [hs0]; exact Subtype.ext hm
      have hseg_c : ContinuousOn seg (Icc a b) := by
        have hval : ContinuousOn (fun s => (seg s).1) (Icc a b) := by
          have hc1 : ContinuousOn (gRaw m ∘ (hopfChart zc) ∘ γ) (Icc a b) :=
            (continuous_gRaw m).comp_continuousOn
              ((hopfChart zc).continuousOn_toFun.comp
                (hγ.mono fun s hs => ⟨le_trans ha0 hs.1,
                  le_trans hs.2 ((div_le_one hNp).mpr (by exact_mod_cast hk))⟩) hzc')
          exact hc1.congr fun s hs => by
            have hs0 : seg s = gAct m ⟨hopfChart zc (γ s),
                ball_wRad_ne_zero zc ((hopfChart zc).map_source (hzc' s hs))⟩ := dif_pos hs
            rw [hs0]; rfl
        intro s hs
        refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
        obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp (hval s hs) ε hε
        exact ⟨δ, hδ, fun t ht hd => by simpa [Subtype.dist_eq] using hδc ht hd⟩
      let γ₂ : ℝ → WType := fun s => if s ≤ a then γ₁ s else seg s
      refine ⟨γ₂, ?_, by simp [γ₂, ha0, hγ₁0], fun s hs => ?_⟩
      · intro s hs
        by_cases hlt : s < a
        · have hm : ContinuousWithinAt γ₁ (Icc 0 b) s :=
            (hγ₁c s ⟨hs.1, hlt.le⟩).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
                (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)))
                fun t ⟨ht1, (ht2 : t < a)⟩ => ⟨ht1.1, ht2.le⟩)
          exact hm.congr_of_eventuallyEq
            (eventually_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt))
              fun t (ht : t < a) => if_pos ht.le) (if_pos hlt.le)
        · by_cases hgt : a < s
          · have hm : ContinuousWithinAt seg (Icc 0 b) s :=
              (hseg_c s ⟨hgt.le, hs.2⟩).mono_of_mem_nhdsWithin
                (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
                  (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt)))
                  fun t ⟨ht1, (ht2 : a < t)⟩ => ⟨ht2.le, ht1.2⟩)
            exact hm.congr_of_eventuallyEq
              (eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt))
                fun t (ht : a < t) => if_neg (not_le.mpr ht)) (if_neg (not_le.mpr hgt))
          · have hsa : s = a := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
            rw [hsa]
            refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
            obtain ⟨δ₁, hδ₁, hc₁⟩ := Metric.continuousWithinAt_iff.mp (hγ₁c a ⟨ha0, le_rfl⟩) ε hε
            obtain ⟨δ₂, hδ₂, hc₂⟩ := Metric.continuousWithinAt_iff.mp (hseg_c a ⟨le_rfl, hab⟩) ε hε
            refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht hd => ?_⟩
            have hγa : γ₂ a = γ₁ a := if_pos le_rfl
            rw [hγa]; dsimp only [γ₂]; split_ifs with hta
            · exact hc₁ ⟨ht.1, hta⟩ (lt_of_lt_of_le hd (min_le_left _ _))
            · rw [← hseg_a]
              exact hc₂ ⟨(not_le.mp hta).le, ht.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
      · dsimp only [γ₂]
        split_ifs with hsa
        · exact hγ₁p s ⟨hs.1, hsa⟩
        · have hsab : s ∈ Icc a b := ⟨(not_le.mp hsa).le, hs.2⟩
          have hs0 : seg s = gAct m ⟨hopfChart zc (γ s),
              ball_wRad_ne_zero zc ((hopfChart zc).map_source (hzc' s hsab))⟩ := dif_pos hsab
          rw [hs0, hopfPi_gAct]
          rw [← hopfChartInv_eq zc ((hopfChart zc).map_source (hzc' s hsab))]
          exact (hopfChart zc).left_inv (hzc' s hsab)
  obtain ⟨γt, hc, h0', hp⟩ := hind N le_rfl
  rw [div_self hNp.ne'] at hc hp
  exact ⟨γt, hc, h0', hp⟩

/-- Predicate that a lift `z₀ ∈ C^2 \ {0}` lies off the invariant coordinate axes of `m`. -/
def IsOffAxis : FoliationModel → ℂ × ℂ → Prop
  | .horiz, z => z.2 ≠ 0
  | .vert, z => z.1 ≠ 0
  | .diag _, z => z.1 ≠ 0 ∧ z.2 ≠ 0

lemma isOffAxis_modelFlow {m : FoliationModel} {z : ℂ × ℂ} (hz : IsOffAxis m z) (τ : ℂ) :
    IsOffAxis m (modelFlow m τ z) := by
  cases m with
  | horiz => exact hz
  | vert => exact hz
  | diag c => exact ⟨mul_ne_zero hz.1 (exp_ne_zero _), mul_ne_zero hz.2 (exp_ne_zero _)⟩

/-- Local orbit confinement: if `γt : Icc a b → WType` is continuous, projects into a foliated
chart `φ` with constant `(φ (hopfPi (γt s))).2`, and `IsOffAxis m (γt a).1`, then there is a
continuous `Δτ : ℝ → ℂ` on `Icc a b` with `Δτ a = 0` and `(γt s).1 = modelFlow m (Δτ s) (γt a).1`. -/
lemma offAxis_segment_flow {F : SingularHolomorphicFoliation hopfAtlas}
    {m : FoliationModel} (hmc : ∀ c, m = .diag c → c ≠ 0)
    (hprop : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
      ∃ μ : ℂ, μ ≠ 0 ∧ locVec F z u = μ • modelVec m u)
    {φ : OpenPartialHomeomorph HopfM (ℂ × ℂ)} (hφ : IsFoliatedChart F φ)
    {a b : ℝ} (hab : a ≤ b) {γt : ℝ → WType} (hγt : ContinuousOn γt (Icc a b))
    (hsrc : ∀ s ∈ Icc a b, hopfPi (γt s) ∈ φ.source)
    (hlvl : ∀ s ∈ Icc a b, (φ (hopfPi (γt s))).2 = (φ (hopfPi (γt a))).2)
    (hoff : IsOffAxis m (γt a).1) :
    ∃ Δτ : ℝ → ℂ, ContinuousOn Δτ (Icc a b) ∧ Δτ a = 0 ∧
      ∀ s ∈ Icc a b, (γt s).1 = modelFlow m (Δτ s) (γt a).1 := by
  -- Helper: at any off-axis `u : WType` with `hopfPi u ∈ φ.source`, a small local step stays on the
  -- `modelFlow m` orbit of `u`!
  have hloc_orb : ∀ (s₀ : ℝ) (hs₀ : s₀ ∈ Icc a b), IsOffAxis m (γt s₀).1 →
      ∃ δ > (0 : ℝ), ∀ s ∈ Icc a b, dist s s₀ < δ →
        (match m with
         | .horiz => (γt s).1.2 = (γt s₀).1.2
         | .vert => (γt s).1.1 = (γt s₀).1.1
         | .diag c => ‖(γt s).1.2 / (γt s₀).1.2 - 1‖ < 1 / 2 ∧
             (γt s).1 = modelFlow (.diag c) (log ((γt s).1.2 / (γt s₀).1.2)) (γt s₀).1) := by
    intro s₀ hs₀ hu_off
    let u := γt s₀
    have huφ : hopfPi u ∈ φ.source := hsrc s₀ hs₀
    have hpre : IsOpen {v : ℂ × ℂ | ∃ hv : v ≠ 0, hopfPi ⟨v, hv⟩ ∈ φ.source} := by
      have heq : {v : ℂ × ℂ | ∃ hv : v ≠ 0, hopfPi ⟨v, hv⟩ ∈ φ.source} =
          Subtype.val '' (hopfPi ⁻¹' φ.source) := by
        ext v; exact ⟨fun ⟨hv, h⟩ => ⟨⟨v, hv⟩, h, rfl⟩, fun ⟨⟨_, hv⟩, h, rfl⟩ => ⟨hv, h⟩⟩
      rw [heq]
      exact isOpen_ne.isOpenMap_subtype_val _ (φ.open_source.preimage continuous_quot_mk)
    obtain ⟨R₀, hR₀, hR₀sub⟩ := Metric.isOpen_iff.mp hpre u.1 ⟨u.2, huφ⟩
    let R := min R₀ (wRad u)
    have hR : 0 < R := lt_min hR₀ (wRad_pos u)
    have hRmem : ∀ (v : ℂ × ℂ) (hv : v ∈ ball u.1 R), hopfPi ⟨v, ball_wRad_ne_zero u
        (ball_subset_ball (min_le_right _ _) hv)⟩ ∈ φ.source :=
      fun v hv => (hR₀sub (ball_subset_ball (min_le_left _ _) hv)).2
    -- Auxiliary transverse map `q : ball 0 R → ℂ`
    have hUψ : IsOpen ((hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ.source) :=
      (hopfChart u).continuousOn_invFun.isOpen_inter_preimage (hopfChart u).open_target
        φ.open_source
    have hgd : ∀ v ∈ ball u.1 R,
        DifferentiableAt ℂ (fun x => (φ ((hopfChart u).symm x)).2) v := fun v hv => by
      have hvb : v ∈ ball u.1 (wRad u) := ball_subset_ball (min_le_right _ _) hv
      have hvin : v ∈ (hopfChart u).target ∩ (hopfChart u).symm ⁻¹' φ.source :=
        ⟨hvb, mem_preimage.mpr (by change hopfChartInv u v ∈ _; rw [hopfChartInv_eq u hvb]; exact hRmem v hv)⟩
      exact differentiable_snd.differentiableAt.comp v
        ((hφ.2.1 u v hvin).differentiableAt (hUψ.mem_nhds hvin))
    have hq_inj : ∀ (e : ℂ × ℂ) (he : ‖e‖ = 1), (∀ μ : ℂ, e ≠ μ • modelVec m u.1) →
        ∃ (η : ℝ) (_ : 0 < η) (hηR : η ≤ R), ∀ (ξ : ℂ) (hξ : ξ ∈ ball (0 : ℂ) η),
          (φ (hopfPi ⟨u.1 + ξ • e, ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _)
            (show u.1 + ξ • e ∈ ball u.1 R by
              rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one]
              exact lt_of_lt_of_le (mem_ball_zero_iff.mp hξ) hηR))⟩)).2 =
            (φ (hopfPi u)).2 → ξ = 0 := by
      intro e he hnot
      let g₀ : ℂ × ℂ → ℂ := fun x => (φ ((hopfChart u).symm x)).2
      let q : ℂ → ℂ := fun ξ => g₀ (u.1 + ξ • e)
      have hvb : ∀ ξ ∈ ball (0 : ℂ) R, u.1 + ξ • e ∈ ball u.1 R := fun ξ hξ => by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he, mul_one]
        exact mem_ball_zero_iff.mp hξ
      have hins_at : ∀ ξ : ℂ, HasDerivAt (fun ζ : ℂ => u.1 + ζ • e) e ξ := fun ξ => by
        have h0 : HasDerivAt (fun ζ : ℂ => u.1 + ζ • e) ((1 : ℂ) • e) ξ :=
          ((hasDerivAt_id' ξ).smul_const e).const_add u.1
        rwa [one_smul] at h0
      have hqd : DifferentiableOn ℂ q (ball 0 R) := fun ξ hξ => by
        have h0 : HasFDerivAt g₀ (fderiv ℂ g₀ (u.1 + ξ • e)) ((fun ζ : ℂ => u.1 + ζ • e) ξ) :=
          (hgd _ (hvb ξ hξ)).hasFDerivAt
        exact (h0.comp_hasDerivAt ξ (hins_at ξ)).differentiableAt.differentiableWithinAt
      have hqd0 : deriv q 0 ≠ 0 := by
        intro h0
        have hgd0 : HasFDerivAt g₀ (fderiv ℂ g₀ u.1) ((fun ζ : ℂ => u.1 + ζ • e) 0) := by
          dsimp only; rw [zero_smul, add_zero]; exact (hgd u.1 (mem_ball_self hR)).hasFDerivAt
        have hd : HasDerivAt q (fderiv ℂ g₀ u.1 e) 0 := by
          simpa [q, Function.comp_def] using hgd0.comp_hasDerivAt 0 (hins_at 0)
        rw [hd.deriv] at h0
        obtain ⟨μ, hμ⟩ := (foliatedChart_snd_fderiv_iff hprop hφ u huφ e).mp h0
        exact hnot μ hμ
      obtain ⟨η, hη, hηR, hinj⟩ := holomorphic_local_inj hR hqd hqd0
      refine ⟨η, hη, hηR, fun ξ hξ heq => hinj ξ hξ 0 (mem_ball_self hη) ?_⟩
      have h1 : q ξ = (φ (hopfPi ⟨u.1 + ξ • e,
          ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (hvb ξ (ball_subset_ball hηR hξ)))⟩)).2 := by
        dsimp [q]; change (φ (hopfChartInv u _)).2 = _
        rw [hopfChartInv_eq u (ball_subset_ball (min_le_right _ _) (hvb ξ (ball_subset_ball hηR hξ)))]
      have h2 : q 0 = (φ (hopfPi u)).2 := by
        dsimp [q]; simp only [zero_smul, add_zero]
        change (φ (hopfChartInv u u.1)).2 = _
        rw [hopfChartInv_eq u (mem_ball_self (wRad_pos u))]
      rw [h1, h2]; exact heq
    cases m with
    | horiz =>
      obtain ⟨η, hη, hηR, hinj⟩ := hq_inj (0, 1) (by simp) fun μ h =>
        (one_ne_zero (α := ℂ)) (by simpa [modelVec] using congrArg Prod.snd h)
      obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp (hγt s₀ hs₀) (η / 2) (half_pos hη)
      refine ⟨δ, hδ, fun s hs hds => ?_⟩
      have hdu : dist (γt s).1 u.1 < η / 2 := hδc hs hds
      rw [Prod.dist_eq] at hdu
      have hd1 : ‖(γt s).1.1 - u.1.1‖ < η / 2 := mem_ball_iff_norm.mp (lt_of_le_of_lt (le_max_left _ _) hdu)
      have hd2 : ‖(γt s).1.2 - u.1.2‖ < η / 2 := mem_ball_iff_norm.mp (lt_of_le_of_lt (le_max_right _ _) hdu)
      set ξ : ℂ := (γt s).1.2 - u.1.2
      set τ₁ : ℂ := (γt s).1.1 - u.1.1
      have hseg : ∀ ζ ∈ ball (0 : ℂ) (R / 2), (u.1.1 + ζ, u.1.2 + ξ) ∈ ball u.1 R :=
        fun ζ hζ => by
          rw [mem_ball, Prod.dist_eq]
          simp only [dist_eq_norm, add_sub_cancel_left]
          exact max_lt (lt_trans (mem_ball_zero_iff.mp hζ) (half_lt_self hR))
            (lt_of_lt_of_le (lt_trans hd2 (half_lt_self hη)) hηR)
      have hfl := modelFlow_snd_const_ball (m := .horiz) hprop hφ (half_pos hR)
        (z := (u.1.1, u.1.2 + ξ)) (τ₀ := 0)
        (fun ζ hζ => ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (hseg ζ hζ)))
        (fun ζ hζ => hRmem _ (hseg ζ hζ))
        τ₁ (by rw [mem_ball_zero_iff]; linarith)
      have he1 : modelFlow .horiz τ₁ (u.1.1, u.1.2 + ξ) = (γt s).1 := by
        ext <;> simp [modelFlow, τ₁, ξ]
      have he2 : modelFlow .horiz 0 (u.1.1, u.1.2 + ξ) = u.1 + ξ • ((0 : ℂ), (1 : ℂ)) := by
        ext <;> simp [modelFlow]
      have hxeq : (φ (hopfPi ⟨u.1 + ξ • ((0 : ℂ), (1 : ℂ)),
          ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (show u.1 + ξ • _ ∈ ball u.1 R by rw [← he2]; exact hseg 0 (mem_ball_self (half_pos hR))))⟩)).2 = (φ (hopfPi u)).2 := by
        have hlhs : (φ (hopfPi ⟨modelFlow .horiz τ₁ (u.1.1, u.1.2 + ξ),
            ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (hseg τ₁ (by rw [mem_ball_zero_iff]; linarith)))⟩)).2 = (φ (hopfPi (γt s))).2 := by
          exact congrArg (fun p => (φ (hopfPi p)).2) (Subtype.ext he1)
        have hrhs : (φ (hopfPi ⟨modelFlow .horiz 0 (u.1.1, u.1.2 + ξ),
            ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (hseg 0 (mem_ball_self (half_pos hR))))⟩)).2 =
            (φ (hopfPi ⟨u.1 + ξ • ((0 : ℂ), (1 : ℂ)),
              ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (show u.1 + ξ • _ ∈ ball u.1 R by rw [← he2]; exact hseg 0 (mem_ball_self (half_pos hR))))⟩)).2 := by
          exact congrArg (fun p => (φ (hopfPi p)).2) (Subtype.ext he2)
        rw [← hrhs, ← hfl, hlhs, hlvl s hs, ← hlvl s₀ hs₀]
      exact sub_eq_zero.mp (hinj ξ (by rw [mem_ball_zero_iff]; linarith) hxeq)
    | vert =>
      obtain ⟨η, hη, hηR, hinj⟩ := hq_inj (1, 0) (by simp) fun μ h =>
        (one_ne_zero (α := ℂ)) (by simpa [modelVec] using congrArg Prod.fst h)
      obtain ⟨δ, hδ, hδc⟩ := Metric.continuousWithinAt_iff.mp (hγt s₀ hs₀) (η / 2) (half_pos hη)
      refine ⟨δ, hδ, fun s hs hds => ?_⟩
      have hdu : dist (γt s).1 u.1 < η / 2 := hδc hs hds
      rw [Prod.dist_eq] at hdu
      have hd1 : ‖(γt s).1.1 - u.1.1‖ < η / 2 := mem_ball_iff_norm.mp (lt_of_le_of_lt (le_max_left _ _) hdu)
      have hd2 : ‖(γt s).1.2 - u.1.2‖ < η / 2 := mem_ball_iff_norm.mp (lt_of_le_of_lt (le_max_right _ _) hdu)
      set ξ : ℂ := (γt s).1.1 - u.1.1
      set τ₁ : ℂ := (γt s).1.2 - u.1.2
      have hseg : ∀ ζ ∈ ball (0 : ℂ) (R / 2), (u.1.1 + ξ, u.1.2 + ζ) ∈ ball u.1 R :=
        fun ζ hζ => by
          rw [mem_ball, Prod.dist_eq]
          simp only [dist_eq_norm, add_sub_cancel_left]
          exact max_lt (lt_of_lt_of_le (lt_trans hd1 (half_lt_self hη)) hηR)
            (lt_trans (mem_ball_zero_iff.mp hζ) (half_lt_self hR))
      have hfl := modelFlow_snd_const_ball (m := .vert) hprop hφ (half_pos hR)
        (z := (u.1.1 + ξ, u.1.2)) (τ₀ := 0)
        (fun ζ hζ => ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (hseg ζ hζ)))
        (fun ζ hζ => hRmem _ (hseg ζ hζ))
        τ₁ (by rw [mem_ball_zero_iff]; linarith)
      have he1 : modelFlow .vert τ₁ (u.1.1 + ξ, u.1.2) = (γt s).1 := by
        ext <;> simp [modelFlow, τ₁, ξ]
      have he2 : modelFlow .vert 0 (u.1.1 + ξ, u.1.2) = u.1 + ξ • ((1 : ℂ), (0 : ℂ)) := by
        ext <;> simp [modelFlow]
      have hxeq : (φ (hopfPi ⟨u.1 + ξ • ((1 : ℂ), (0 : ℂ)),
          ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (show u.1 + ξ • _ ∈ ball u.1 R by rw [← he2]; exact hseg 0 (mem_ball_self (half_pos hR))))⟩)).2 = (φ (hopfPi u)).2 := by
        have hlhs : (φ (hopfPi ⟨modelFlow .vert τ₁ (u.1.1 + ξ, u.1.2),
            ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (hseg τ₁ (by rw [mem_ball_zero_iff]; linarith)))⟩)).2 = (φ (hopfPi (γt s))).2 := by
          exact congrArg (fun p => (φ (hopfPi p)).2) (Subtype.ext he1)
        have hrhs : (φ (hopfPi ⟨modelFlow .vert 0 (u.1.1 + ξ, u.1.2),
            ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (hseg 0 (mem_ball_self (half_pos hR))))⟩)).2 =
            (φ (hopfPi ⟨u.1 + ξ • ((1 : ℂ), (0 : ℂ)),
              ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (show u.1 + ξ • _ ∈ ball u.1 R by rw [← he2]; exact hseg 0 (mem_ball_self (half_pos hR))))⟩)).2 := by
          exact congrArg (fun p => (φ (hopfPi p)).2) (Subtype.ext he2)
        rw [← hrhs, ← hfl, hlhs, hlvl s hs, ← hlvl s₀ hs₀]
      exact sub_eq_zero.mp (hinj ξ (by rw [mem_ball_zero_iff]; linarith) hxeq)
    | diag c =>
      have hc : c ≠ 0 := hmc c rfl
      have hu2 : u.1.2 ≠ 0 := hu_off.2
      obtain ⟨η, hη, hηR, hinj⟩ := hq_inj (1, 0) (by simp) fun μ h => by
        have h1 : (1 : ℂ) = μ * (c * u.1.1) := by simpa [modelVec] using congrArg Prod.fst h
        have h2 : (0 : ℂ) = μ * u.1.2 := by simpa [modelVec] using congrArg Prod.snd h
        have hμ0 : μ = 0 := (mul_eq_zero.mp h2.symm).resolve_right hu2
        simp [hμ0] at h1
      -- Pick small `ε_τ > 0` so for `ζ ∈ ball 0 ε_τ` and `ξ ∈ ball 0 η₁`, `modelFlow (.diag c) ζ (u.1.1 + ξ, u.1.2) ∈ ball u.1 R`
      have hmf_cont : ContinuousAt
          (fun p : ℂ × ℂ => modelFlow (.diag c) p.1 (u.1.1 + p.2, u.1.2)) (0, 0) :=
        ((continuous_modelFlow (.diag c)).comp
          (continuous_fst.prodMk ((continuous_snd.const_add u.1.1).prodMk continuous_const)))
          |>.continuousAt
      obtain ⟨ε₀, hε₀, hε₀b⟩ := Metric.continuousAt_iff.mp hmf_cont R hR
      let η₁ := min η ε₀
      have hη₁ : 0 < η₁ := lt_min hη hε₀
      -- Continuous functions of `s` at `s₀`: `τ(s) = log ((γt s).1.2 / u.1.2)` and
      -- `ξ(s) = (γt s).1.1 * exp (-c * τ(s)) - u.1.1`, both `0` at `s₀`!
      have hγ2c : ContinuousWithinAt (fun s => (γt s).1.2 / u.1.2) (Icc a b) s₀ :=
        ((continuous_snd.comp continuous_subtype_val).comp_continuousOn hγt s₀ hs₀).div_const u.1.2
      have hdiv0 : (γt s₀).1.2 / u.1.2 = 1 := div_self hu2
      have hτc : ContinuousWithinAt (fun s => log ((γt s).1.2 / u.1.2)) (Icc a b) s₀ :=
        ContinuousAt.comp_continuousWithinAt (f := fun s => (γt s).1.2 / u.1.2)
          (g := Complex.log)
          (continuousAt_clog_helper (by rw [hdiv0]; exact Complex.one_mem_slitPlane)) hγ2c
      have hξc : ContinuousWithinAt
          (fun s => (γt s).1.1 * exp (-(c * log ((γt s).1.2 / u.1.2))) - u.1.1) (Icc a b) s₀ :=
        (((continuous_fst.comp continuous_subtype_val).comp_continuousOn hγt s₀ hs₀).mul
          (Complex.continuous_exp.continuousAt.comp_continuousWithinAt
            ((hτc.const_mul c).neg))).sub continuousWithinAt_const
      have hev1 := hγ2c.eventually (by
        dsimp only; rw [hdiv0]; exact ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))
      have hev2 := hτc.eventually (by
        dsimp only; rw [hdiv0, Complex.log_one]; exact ball_mem_nhds (0 : ℂ) hε₀)
      have hev3 := hξc.eventually (by
        dsimp only; rw [hdiv0, Complex.log_one, mul_zero, neg_zero, exp_zero, mul_one]
        change ball 0 η₁ ∈ nhds (u.1.1 - u.1.1); rw [sub_self]
        exact ball_mem_nhds (0 : ℂ) hη₁)
      obtain ⟨δ, hδ, hδall⟩ := Metric.mem_nhdsWithin_iff.mp (hev1.and (hev2.and hev3))
      refine ⟨δ, hδ, fun s hs hds => ?_⟩
      obtain ⟨hs1, hs2, hs3⟩ := hδall ⟨hds, hs⟩
      have hs1' : ‖(γt s).1.2 / u.1.2 - 1‖ < 1 / 2 := mem_ball_iff_norm.mp hs1
      have hgs2 : (γt s).1.2 ≠ 0 := by
        intro h0; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hs1'; linarith
      set τ₁ : ℂ := log ((γt s).1.2 / u.1.2)
      set ξ : ℂ := (γt s).1.1 * exp (-(c * τ₁)) - u.1.1
      have hseg : ∀ ζ ∈ ball (0 : ℂ) ε₀,
          modelFlow (.diag c) ζ (u.1.1 + ξ, u.1.2) ∈ ball u.1 R := fun ζ hζ => by
        have hp : dist (ζ, ξ) ((0 : ℂ), (0 : ℂ)) < ε₀ := by
          rw [Prod.dist_eq]
          exact max_lt hζ (lt_of_lt_of_le hs3 (min_le_right _ _))
        simpa [modelFlow] using hε₀b hp
      have hfl := modelFlow_snd_const_ball (m := .diag c) hprop hφ hε₀
        (z := (u.1.1 + ξ, u.1.2)) (τ₀ := 0)
        (fun ζ hζ => ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (hseg ζ hζ)))
        (fun ζ hζ => hRmem _ (hseg ζ hζ)) τ₁ hs2
      have he1 : modelFlow (.diag c) τ₁ (u.1.1 + ξ, u.1.2) = (γt s).1 := by
        ext
        · dsimp [modelFlow, ξ]
          rw [add_sub_cancel, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
        · dsimp [modelFlow, τ₁]
          rw [exp_log (div_ne_zero hgs2 hu2), mul_div_cancel₀ _ hu2]
      have he2 : modelFlow (.diag c) 0 (u.1.1 + ξ, u.1.2) = u.1 + ξ • ((1 : ℂ), (0 : ℂ)) := by
        ext <;> simp [modelFlow]
      have hξ0 : ξ = 0 := hinj ξ (lt_of_lt_of_le hs3 (min_le_left _ _)) <| by
        have hlhs : (φ (hopfPi ⟨modelFlow (.diag c) τ₁ (u.1.1 + ξ, u.1.2),
            ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (hseg τ₁ hs2))⟩)).2 =
            (φ (hopfPi (γt s))).2 := by exact congrArg (fun p => (φ (hopfPi p)).2) (Subtype.ext he1)
        have hrhs : (φ (hopfPi ⟨modelFlow (.diag c) 0 (u.1.1 + ξ, u.1.2),
            ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (hseg 0 (mem_ball_self hε₀)))⟩)).2 =
            (φ (hopfPi ⟨u.1 + ξ • ((1 : ℂ), (0 : ℂ)),
              ball_wRad_ne_zero u (ball_subset_ball (min_le_right _ _) (show u.1 + ξ • _ ∈ ball u.1 R by rw [← he2]; exact hseg 0 (mem_ball_self hε₀)))⟩)).2 := by
          exact congrArg (fun p => (φ (hopfPi p)).2) (Subtype.ext he2)
        rw [← hrhs, ← hfl, hlhs, hlvl s hs, ← hlvl s₀ hs₀]
      refine ⟨hs1', ?_⟩
      rw [← he1, hξ0, add_zero]
  -- Globalize across connected `Icc a b`!
  cases m with
  | horiz =>
    let S : Set ℝ := {s ∈ Icc a b | (γt s).1.2 = (γt a).1.2}
    have h2 : ∀ s ∈ Icc a b, (γt s).1.2 = (γt a).1.2 := by
      intro s hs
      by_contra hne
      let U₁ : Set ℝ := {t | t ∈ Icc a b → (γt t).1.2 = (γt a).1.2}
      let U₂ : Set ℝ := {t | t ∈ Icc a b → (γt t).1.2 ≠ (γt a).1.2}
      have hU₁ : IsOpen U₁ := isOpen_iff_mem_nhds.mpr fun t ht => by
        by_cases hm : t ∈ Icc a b
        · have heq := ht hm
          obtain ⟨δ, hδ, hδe⟩ := hloc_orb t hm (show (γt t).1.2 ≠ 0 by rw [heq]; exact hoff)
          filter_upwards [ball_mem_nhds t hδ] with r hr hrm using (hδe r hrm hr).trans heq
        · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm] with r hr hrm
            using False.elim (hr hrm)
      have hU₂ : IsOpen U₂ := isOpen_iff_mem_nhds.mpr fun t ht => by
        by_cases hm : t ∈ Icc a b
        · have hc : ContinuousWithinAt (fun r => (γt r).1.2) (Icc a b) t :=
            (continuous_snd.comp continuous_subtype_val).comp_continuousOn hγt t hm
          obtain ⟨δ, hδ, hδn⟩ := Metric.mem_nhdsWithin_iff.mp (hc.eventually_ne (ht hm))
          filter_upwards [ball_mem_nhds t hδ] with r hr hrm using hδn ⟨hr, hrm⟩
        · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm] with r hr hrm
            using False.elim (hr hrm)
      obtain ⟨x, hx, hx1, hx2⟩ := isPreconnected_Icc U₁ U₂ hU₁ hU₂
        (fun t _ => by by_cases h : (γt t).1.2 = (γt a).1.2
                       · exact Or.inl fun _ => h
                       · exact Or.inr fun _ => h)
        ⟨a, left_mem_Icc.mpr hab, fun _ => rfl⟩ ⟨s, hs, fun _ => hne⟩
      exact hx2 hx (hx1 hx)
    exact ⟨fun s => (γt s).1.1 - (γt a).1.1,
      ((continuous_fst.comp continuous_subtype_val).comp_continuousOn hγt).sub continuousOn_const,
      sub_self _, fun s hs => Prod.ext (by simp [modelFlow]) (h2 s hs)⟩
  | vert =>
    have h1 : ∀ s ∈ Icc a b, (γt s).1.1 = (γt a).1.1 := by
      intro s hs
      by_contra hne
      let U₁ : Set ℝ := {t | t ∈ Icc a b → (γt t).1.1 = (γt a).1.1}
      let U₂ : Set ℝ := {t | t ∈ Icc a b → (γt t).1.1 ≠ (γt a).1.1}
      have hU₁ : IsOpen U₁ := isOpen_iff_mem_nhds.mpr fun t ht => by
        by_cases hm : t ∈ Icc a b
        · have heq := ht hm
          obtain ⟨δ, hδ, hδe⟩ := hloc_orb t hm (show (γt t).1.1 ≠ 0 by rw [heq]; exact hoff)
          filter_upwards [ball_mem_nhds t hδ] with r hr hrm using (hδe r hrm hr).trans heq
        · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm] with r hr hrm
            using False.elim (hr hrm)
      have hU₂ : IsOpen U₂ := isOpen_iff_mem_nhds.mpr fun t ht => by
        by_cases hm : t ∈ Icc a b
        · have hc : ContinuousWithinAt (fun r => (γt r).1.1) (Icc a b) t :=
            (continuous_fst.comp continuous_subtype_val).comp_continuousOn hγt t hm
          obtain ⟨δ, hδ, hδn⟩ := Metric.mem_nhdsWithin_iff.mp (hc.eventually_ne (ht hm))
          filter_upwards [ball_mem_nhds t hδ] with r hr hrm using hδn ⟨hr, hrm⟩
        · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm] with r hr hrm
            using False.elim (hr hrm)
      obtain ⟨x, hx, hx1, hx2⟩ := isPreconnected_Icc U₁ U₂ hU₁ hU₂
        (fun t _ => by by_cases h : (γt t).1.1 = (γt a).1.1
                       · exact Or.inl fun _ => h
                       · exact Or.inr fun _ => h)
        ⟨a, left_mem_Icc.mpr hab, fun _ => rfl⟩ ⟨s, hs, fun _ => hne⟩
      exact hx2 hx (hx1 hx)
    exact ⟨fun s => (γt s).1.2 - (γt a).1.2,
      ((continuous_snd.comp continuous_subtype_val).comp_continuousOn hγt).sub continuousOn_const,
      sub_self _, fun s hs => Prod.ext (h1 s hs) (by simp [modelFlow])⟩
  | diag c =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact ⟨fun _ => 0, continuousOn_const, rfl, fun s hs => by
        have : s = a := le_antisymm hs.2 hs.1
        subst this; exact (modelFlow_zero _ _).symm⟩
    · -- Let `E = {T ∈ Icc a b | ∃ Δτ : ℝ → ℂ, ContinuousOn Δτ (Icc a T) ∧ Δτ a = 0 ∧
      --   ∀ s ∈ Icc a T, (γt s).1 = modelFlow (.diag c) (Δτ s) (γt a).1}` and take `T* = sSup E`!
      let E : Set ℝ := {T ∈ Icc a b | ∃ Δτ : ℝ → ℂ, ContinuousOn Δτ (Icc a T) ∧ Δτ a = 0 ∧
        ∀ s ∈ Icc a T, (γt s).1 = modelFlow (.diag c) (Δτ s) (γt a).1}
      have haE : a ∈ E := ⟨⟨le_rfl, hab⟩, fun _ => 0, continuousOn_const, rfl, fun s hs => by
        have : s = a := le_antisymm hs.2 hs.1; subst this; exact (modelFlow_zero _ _).symm⟩
      set T : ℝ := sSup E
      have hTbdd : BddAbove E := ⟨b, fun _ hx => hx.1.2⟩
      have hTI : T ∈ Icc a b := ⟨le_csSup hTbdd haE, csSup_le ⟨a, haE⟩ fun _ hx => hx.1.2⟩
      -- Show `(γt T).1.2 ≠ 0` OR `(γt T).1.1 ≠ 0` (since `γt T : WType` has `(γt T).1 ≠ 0`!),
      -- in fact `(γt T).1` IS off-axis: apply a symmetric local step at `T`!
      -- At `T`, `(γt T).1 ≠ 0`: either `(γt T).1.2 ≠ 0` (where `(1, 0)` is transverse) or
      -- `(γt T).1.1 ≠ 0` (where `(0, 1)` is transverse and `τ = c⁻¹ log(u₁ / u₁(T))`)!
      have hTE : T ∈ E := by
        rcases eq_or_lt_of_le hTI.1 with hTa | hTa
        · rwa [← hTa]
        · -- Obtain `s₁ ∈ E` arbitrarily close to `T` with `s₁ ≤ T`
          by_cases hT2 : (γt T).1.2 ≠ 0
          · have hγ2c : ContinuousWithinAt (fun s => (γt s).1.2 / (γt T).1.2) (Icc a b) T :=
              ((continuous_snd.comp continuous_subtype_val).comp_continuousOn hγt T hTI).div_const _
            obtain ⟨δ₀, hδ₀, hδ₀c⟩ := Metric.mem_nhdsWithin_iff.mp
              (hγ2c.eventually (by dsimp only; rw [div_self hT2]
                                   exact ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)))
            obtain ⟨s₁, hs₁E, hs₁gt⟩ := exists_lt_of_lt_csSup ⟨a, haE⟩
              (sub_lt_self T (lt_min (half_pos hδ₀) (sub_pos.mpr hTa)))
            have hs₁le : s₁ ≤ T := le_csSup hTbdd hs₁E
            obtain ⟨τ₁, hτ₁c, hτ₁a, hτ₁eq⟩ := hs₁E.2
            -- Extend `τ₁` from `s₁` to `T` via `τ₂ s = τ₁ s₁ + log((γt s).2 / (γt T).2) - log((γt s₁).2 / (γt T).2)`!
            have hd_in : ∀ s ∈ Icc s₁ T, dist s T < δ₀ := fun s hs => by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
              have h1 := hs.1; have h2 : min (δ₀ / 2) (T - a) ≤ δ₀ / 2 := min_le_left _ _
              linarith
            let τ_ext : ℝ → ℂ := fun s =>
              if s ≤ s₁ then τ₁ s
              else τ₁ s₁ + log ((γt s).1.2 / (γt T).1.2) - log ((γt s₁).1.2 / (γt T).1.2)
            have hτ_lim : ∀ s ∈ Icc s₁ T, s ∈ E →
                (γt s).1 = modelFlow (.diag c) (τ_ext s) (γt a).1 := by
              intro s hs ⟨_, τs, hτsc, hτsa, hτseq⟩
              -- For every `r ∈ Icc s₁ s`, `exp (τs r - τ_ext r) = 1`, hence `τs r - τ_ext r` is locally constant = `0`!
              have hexp1 : ∀ r ∈ Icc s₁ s, exp (τs r) = exp (τ_ext r) := fun r hr => by
                have hrI : r ∈ Icc a b := ⟨le_trans hs₁E.1.1 hr.1, le_trans hr.2 (le_trans hs.2 hTI.2)⟩
                have hr2 : (γt r).1.2 = (γt a).1.2 * exp (τs r) :=
                  congrArg Prod.snd (hτseq r ⟨le_trans hs₁E.1.1 hr.1, hr.2⟩)
                have hs₁2 : (γt s₁).1.2 = (γt a).1.2 * exp (τ₁ s₁) :=
                  congrArg Prod.snd (hτ₁eq s₁ ⟨hs₁E.1.1, le_rfl⟩)
                have hr_ne : (γt r).1.2 ≠ 0 := by
                  intro h0; have := mem_ball_iff_norm.mp (hδ₀c ⟨hd_in r ⟨hr.1, le_trans hr.2 hs.2⟩, hrI⟩)
                  rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this; linarith
                have hs₁_ne : (γt s₁).1.2 ≠ 0 := by
                  intro h0; have := mem_ball_iff_norm.mp (hδ₀c ⟨hd_in s₁ ⟨le_rfl, hs₁le⟩, hs₁E.1⟩)
                  rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this; linarith
                by_cases hle : r ≤ s₁
                · have hre : r = s₁ := le_antisymm hle hr.1
                  subst hre; dsimp only [τ_ext]; rw [if_pos le_rfl]
                  exact mul_left_cancel₀ hoff.2 (hr2.symm.trans hs₁2)
                · dsimp only [τ_ext]; rw [if_neg hle, sub_eq_add_neg, exp_add, exp_add, exp_neg,
                    exp_log (div_ne_zero hr_ne hT2), exp_log (div_ne_zero hs₁_ne hT2)]
                  have he1 : exp (τs r) = (γt r).1.2 / (γt a).1.2 :=
                    ((eq_div_iff hoff.2).mpr (by rw [mul_comm]; exact hr2.symm))
                  have he2 : exp (τ₁ s₁) = (γt s₁).1.2 / (γt a).1.2 :=
                    ((eq_div_iff hoff.2).mpr (by rw [mul_comm]; exact hs₁2.symm))
                  rw [he1, he2]; field_simp [hoff.2, hT2, hs₁_ne]
              -- Also `τs s₁ = τ₁ s₁` by continuity from `a` to `s₁`!
              have hagree : ∀ (p q : ℝ) (f₁ f₂ : ℝ → ℂ), p ≤ q →
                  ContinuousOn f₁ (Icc p q) → ContinuousOn f₂ (Icc p q) →
                  (∀ r ∈ Icc p q, exp (f₁ r) = exp (f₂ r)) → f₁ p = f₂ p → f₁ q = f₂ q := by
                intro p q f₁ f₂ hpq hc1 hc2 hexp hfp
                let d : ℝ → ℂ := fun r => f₁ r - f₂ r
                have hdc : ContinuousOn d (Icc p q) := hc1.sub hc2
                have hd_exp : ∀ r ∈ Icc p q, exp (d r) = 1 := fun r hr => by
                  simp [d, exp_sub, hexp r hr, exp_ne_zero]
                have hd_loc : ∀ r ∈ Icc p q, ∃ η > (0 : ℝ), ∀ t ∈ Icc p q, dist t r < η →
                    d t = d r := fun r hr => by
                  obtain ⟨η, hη, hηc⟩ := Metric.continuousWithinAt_iff.mp (hdc r hr) 1 zero_lt_one
                  refine ⟨η, hη, fun t ht hdt => ?_⟩
                  have h1 : exp (d t - d r) = 1 := by
                    rw [exp_sub, hd_exp t ht, hd_exp r hr, div_one]
                  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
                  have hlt : ‖d t - d r‖ < 1 := mem_ball_iff_norm.mp (hηc ht hdt)
                  rw [hn, norm_mul, norm_intCast, norm_mul, norm_mul, Complex.norm_ofNat,
                    norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one] at hlt
                  have hn0 : n = 0 := by
                    by_contra hnz
                    have h1le : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
                    nlinarith [Real.two_le_pi]
                  exact sub_eq_zero.mp (by simp [hn, hn0])
                by_contra hneq
                have hdp : d p = 0 := sub_eq_zero.mpr hfp
                have hdq : d q ≠ 0 := sub_ne_zero.mpr hneq
                obtain ⟨x, hx, hx1, hx2⟩ := isPreconnected_Icc
                  {t | t ∈ Icc p q → d t = 0} {t | t ∈ Icc p q → d t ≠ 0}
                  (isOpen_iff_mem_nhds.mpr fun t ht => by
                    by_cases hm : t ∈ Icc p q
                    · obtain ⟨η, hη, hηe⟩ := hd_loc t hm
                      filter_upwards [ball_mem_nhds t hη] with u hu hum using (hηe u hum hu).trans (ht hm)
                    · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm] with u hu hum
                        using False.elim (hu hum))
                  (isOpen_iff_mem_nhds.mpr fun t ht => by
                    by_cases hm : t ∈ Icc p q
                    · obtain ⟨η, hη, hηe⟩ := hd_loc t hm
                      filter_upwards [ball_mem_nhds t hη] with u hu hum hu0
                        using ht hm ((hηe u hum hu).symm.trans hu0)
                    · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm] with u hu hum
                        using False.elim (hu hum))
                  (fun t _ => by by_cases h : d t = 0
                                 · exact Or.inl fun _ => h
                                 · exact Or.inr fun _ => h)
                  ⟨p, left_mem_Icc.mpr hpq, fun _ => hdp⟩ ⟨q, right_mem_Icc.mpr hpq, fun _ => hdq⟩
                exact hx2 hx (hx1 hx)
              have hs₁_eq : τs s₁ = τ₁ s₁ := hagree a s₁ τs τ₁ hs₁E.1.1
                (hτsc.mono fun r hr => ⟨hr.1, le_trans hr.2 hs.1⟩) hτ₁c
                (fun r hr => mul_left_cancel₀ hoff.2
                  ((congrArg Prod.snd (hτseq r ⟨hr.1, le_trans hr.2 hs.1⟩)).symm.trans
                    (congrArg Prod.snd (hτ₁eq r hr))))
                (hτsa.trans hτ₁a.symm)
              have hτ_ext_c : ContinuousOn τ_ext (Icc s₁ T) := by
                have hlogc : ContinuousOn (fun r => τ₁ s₁ + log ((γt r).1.2 / (γt T).1.2) -
                    log ((γt s₁).1.2 / (γt T).1.2)) (Icc s₁ T) := fun r hr => by
                  have hrI : r ∈ Icc a b := ⟨le_trans hs₁E.1.1 hr.1, le_trans hr.2 hTI.2⟩
                  have hslit : (γt r).1.2 / (γt T).1.2 ∈ Complex.slitPlane :=
                    mem_slitPlane_of_dist_one (hδ₀c ⟨hd_in r hr, hrI⟩)
                  exact (continuousWithinAt_const.add
                    (ContinuousAt.comp_continuousWithinAt (f := fun x => (γt x).1.2 / (γt T).1.2)
                      (g := Complex.log) (continuousAt_clog_helper hslit)
                      (((((continuous_snd.comp continuous_subtype_val).comp_continuousOn
                        (hγt.mono fun u hu => ⟨le_trans hs₁E.1.1 hu.1, le_trans hu.2 hTI.2⟩)) r hr))
                        |>.div_const (γt T).1.2))).sub continuousWithinAt_const
                exact hlogc.congr fun r hr => by
                  dsimp only [τ_ext]; split_ifs with hle
                  · have : r = s₁ := le_antisymm hle hr.1; subst this; ring
                  · rfl
              have hss_eq : τs s = τ_ext s := hagree s₁ s τs τ_ext hs.1
                (hτsc.mono fun r hr => ⟨le_trans hs₁E.1.1 hr.1, hr.2⟩)
                (hτ_ext_c.mono fun r hr => ⟨hr.1, le_trans hr.2 hs.2⟩)
                hexp1 (by dsimp [τ_ext]; rw [if_pos le_rfl]; exact hs₁_eq)
              rw [← hss_eq]; exact hτseq s ⟨le_trans hs₁E.1.1 hs.1, le_rfl⟩
            have hτ_ext_cont : ContinuousOn τ_ext (Icc a T) := by
              have hlogc : ContinuousOn τ_ext (Icc s₁ T) := by
                have hc0 : ContinuousOn (fun r => τ₁ s₁ + log ((γt r).1.2 / (γt T).1.2) -
                    log ((γt s₁).1.2 / (γt T).1.2)) (Icc s₁ T) := fun r hr => by
                  have hrI : r ∈ Icc a b := ⟨le_trans hs₁E.1.1 hr.1, le_trans hr.2 hTI.2⟩
                  have hslit : (γt r).1.2 / (γt T).1.2 ∈ Complex.slitPlane :=
                    mem_slitPlane_of_dist_one (hδ₀c ⟨hd_in r hr, hrI⟩)
                  exact (continuousWithinAt_const.add
                    (ContinuousAt.comp_continuousWithinAt (f := fun x => (γt x).1.2 / (γt T).1.2)
                      (g := Complex.log) (continuousAt_clog_helper hslit)
                      (((((continuous_snd.comp continuous_subtype_val).comp_continuousOn
                        (hγt.mono fun u hu => ⟨le_trans hs₁E.1.1 hu.1, le_trans hu.2 hTI.2⟩)) r hr))
                        |>.div_const (γt T).1.2))).sub continuousWithinAt_const
                exact hc0.congr fun r hr => by
                  dsimp only [τ_ext]; split_ifs with hle
                  · have : r = s₁ := le_antisymm hle hr.1; subst this; ring
                  · rfl
              intro r hr
              by_cases hlt' : r < s₁
              · have hm : ContinuousWithinAt τ₁ (Icc a T) r :=
                  (hτ₁c r ⟨hr.1, hlt'.le⟩).mono_of_mem_nhdsWithin
                    (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
                      (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt')))
                      fun u ⟨hu1, (hu2 : u < s₁)⟩ => ⟨hu1.1, hu2.le⟩)
                exact hm.congr_of_eventuallyEq
                  (eventually_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt'))
                    fun u (hu : u < s₁) => if_pos hu.le) (if_pos hlt'.le)
              · by_cases hgt' : s₁ < r
                · exact (hlogc r ⟨hgt'.le, hr.2⟩).mono_of_mem_nhdsWithin
                    (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
                      (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hgt')))
                      fun u ⟨hu1, (hu2 : s₁ < u)⟩ => ⟨hu2.le, hu1.2⟩)
                · have hre : r = s₁ := le_antisymm (not_lt.mp hgt') (not_lt.mp hlt')
                  rw [hre]
                  refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
                  obtain ⟨η₁, hη₁, hc1⟩ := Metric.continuousWithinAt_iff.mp
                    (hτ₁c s₁ ⟨hs₁E.1.1, le_rfl⟩) ε hε
                  obtain ⟨η₂, hη₂, hc2⟩ := Metric.continuousWithinAt_iff.mp
                    (hlogc s₁ ⟨le_rfl, hs₁le⟩) ε hε
                  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun u hu hd => ?_⟩
                  by_cases hus : u ≤ s₁
                  · have h1u : τ_ext u = τ₁ u := if_pos hus
                    have h1s : τ_ext s₁ = τ₁ s₁ := if_pos le_rfl
                    rw [h1u, h1s]
                    exact hc1 ⟨hu.1, hus⟩ (lt_of_lt_of_le hd (min_le_left _ _))
                  · exact hc2 ⟨(not_le.mp hus).le, hu.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
            have hT_eq : (γt T).1 = modelFlow (.diag c) (τ_ext T) (γt a).1 := by
              -- Take a sequence `sn ∈ E ∩ Icc s₁ T` with `sn → T` and pass to the limit!
              have hcl : ∀ ε > (0 : ℝ),
                  dist (γt T).1 (modelFlow (.diag c) (τ_ext T) (γt a).1) < ε := by
                intro ε hε
                have hgc : ContinuousWithinAt (fun r => (γt r).1) (Icc a T) T :=
                  continuous_subtype_val.comp_continuousOn
                    (hγt.mono fun u hu => ⟨hu.1, le_trans hu.2 hTI.2⟩) T ⟨hTI.1, le_rfl⟩
                have hmc' : ContinuousWithinAt
                    (fun r => modelFlow (.diag c) (τ_ext r) (γt a).1) (Icc a T) T :=
                  ((continuous_modelFlow (.diag c)).comp
                    (continuous_id.prodMk continuous_const)).continuousAt.comp_continuousWithinAt
                    (hτ_ext_cont T ⟨hTI.1, le_rfl⟩)
                obtain ⟨η₁, hη₁, hc1⟩ := Metric.continuousWithinAt_iff.mp hgc (ε / 2) (half_pos hε)
                obtain ⟨η₂, hη₂, hc2⟩ := Metric.continuousWithinAt_iff.mp hmc' (ε / 2) (half_pos hε)
                rcases eq_or_lt_of_le hs₁le with hTs | hTs
                · rw [← hTs, hτ_lim s₁ ⟨le_rfl, hs₁le⟩ hs₁E, dist_self]; exact hε
                · obtain ⟨sn, hsnE, hsngt⟩ := exists_lt_of_lt_csSup ⟨a, haE⟩
                    (sub_lt_self T (lt_min (sub_pos.mpr hTs) (lt_min hη₁ hη₂)))
                  have hsnT : sn ≤ T := le_csSup hTbdd hsnE
                  have hsnI : sn ∈ Icc s₁ T :=
                    ⟨by linarith [min_le_left (T - s₁) (min η₁ η₂)], hsnT⟩
                  have hsnA : sn ∈ Icc a T := ⟨le_trans hs₁E.1.1 hsnI.1, hsnT⟩
                  have hdsn : dist sn T < min η₁ η₂ := by
                    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsnT)]
                    linarith [min_le_right (T - s₁) (min η₁ η₂)]
                  have h1 := hc1 hsnA (lt_of_lt_of_le hdsn (min_le_left _ _))
                  have h2 := hc2 hsnA (lt_of_lt_of_le hdsn (min_le_right _ _))
                  rw [hτ_lim sn hsnI hsnE] at h1
                  rw [dist_comm] at h1
                  exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)
              exact dist_le_zero.mp (le_of_forall_pos_lt_add fun ε hε => by
                simpa using hcl ε hε)
            refine ⟨hTI, τ_ext, hτ_ext_cont, by simp [τ_ext, hs₁E.1.1, hτ₁a], fun r hr => ?_⟩
            by_cases hrs : r ≤ s₁
            · dsimp only [τ_ext]; rw [if_pos hrs]; exact hτ₁eq r ⟨hr.1, hrs⟩
            · -- Since `r < T` (or `r = T`), pick `sn ∈ E` with `r ≤ sn ≤ T`, then `r ∈ E`!
              rcases eq_or_lt_of_le hr.2 with rfl | hrT
              · exact hT_eq
              · obtain ⟨sn, hsnE, hsngt⟩ := exists_lt_of_lt_csSup ⟨a, haE⟩ hrT
                obtain ⟨τn, hτnc, hτna, hτneq⟩ := hsnE.2
                have hrE : r ∈ E := ⟨⟨hr.1, le_trans hr.2 hTI.2⟩, τn,
                  hτnc.mono fun u hu => ⟨hu.1, le_trans hu.2 hsngt.le⟩, hτna,
                  fun u hu => hτneq u ⟨hu.1, le_trans hu.2 hsngt.le⟩⟩
                exact hτ_lim r ⟨(not_le.mp hrs).le, hr.2⟩ hrE
          · -- Symmetric case `(γt T).1.2 = 0`, so `(γt T).1.1 ≠ 0`: IMPOSSIBLE! Because taking
            -- `sn ∈ E` with `sn → T` gives `c⁻¹ * log((γt sn).1 / (γt T).1)` bounded, so
            -- `exp (τ sn)` cannot tend to `0`!!
            push Not at hT2
            exfalso
            have hc : c ≠ 0 := hmc c rfl
            have hT1 : (γt T).1.1 ≠ 0 := fun h1 => (γt T).2 (Prod.ext h1 hT2)
            have hγ1c : ContinuousWithinAt (fun s => (γt s).1.1 / (γt T).1.1) (Icc a b) T :=
              ((continuous_fst.comp continuous_subtype_val).comp_continuousOn hγt T hTI).div_const _
            obtain ⟨δ₀, hδ₀, hδ₀c⟩ := Metric.mem_nhdsWithin_iff.mp
              (hγ1c.eventually (by dsimp only; rw [div_self hT1]
                                   exact ball_mem_nhds (1 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)))
            -- On `Icc s₁ T`, `‖(γt s).1.1‖ ≥ ‖(γt T).1.1‖ / 2`, so `Re(c * τ s)` is bounded below,
            -- in fact `c * τ s - c * τ s₁` stays bounded (via continuous log of `(γt s).1 / (γt T).1`),
            -- hence `‖τ s‖ ≤ B`, hence `‖(γt s).1.2‖ = ‖(γt a).1.2‖ * exp(Re(τ s)) ≥ ‖(γt a).1.2‖ * exp(-B) > 0`,
            -- contradicting `(γt s).1.2 → (γt T).1.2 = 0`!
            obtain ⟨s₁, hs₁E, hs₁gt⟩ := exists_lt_of_lt_csSup ⟨a, haE⟩
              (sub_lt_self T (lt_min (half_pos hδ₀) (sub_pos.mpr hTa)))
            have hs₁le : s₁ ≤ T := le_csSup hTbdd hs₁E
            have hs₁lt : s₁ < T := by
              by_contra he; push Not at he
              have he' : s₁ = T := le_antisymm hs₁le he
              obtain ⟨τ₁, hτ₁c, hτ₁a, hτ₁eq⟩ := hs₁E.2
              have := congrArg Prod.snd (hτ₁eq s₁ ⟨hs₁E.1.1, le_rfl⟩)
              rw [he', hT2] at this
              exact mul_ne_zero hoff.2 (exp_ne_zero _) this.symm
            obtain ⟨τ₁, hτ₁c, hτ₁a, hτ₁eq⟩ := hs₁E.2
            have hd_in : ∀ s ∈ Icc s₁ T, dist s T < δ₀ := fun s hs => by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
              linarith [hs.1, min_le_left (δ₀ / 2) (T - a)]
            let glog : ℝ → ℂ := fun s => c * τ₁ s₁ + log ((γt s).1.1 / (γt T).1.1) -
              log ((γt s₁).1.1 / (γt T).1.1)
            have hglog_c : ContinuousOn glog (Icc s₁ T) := fun r hr => by
              have hrI : r ∈ Icc a b := ⟨le_trans hs₁E.1.1 hr.1, le_trans hr.2 hTI.2⟩
              have hslit : (γt r).1.1 / (γt T).1.1 ∈ Complex.slitPlane :=
                mem_slitPlane_of_dist_one (hδ₀c ⟨hd_in r hr, hrI⟩)
              exact (continuousWithinAt_const.add
                (ContinuousAt.comp_continuousWithinAt (f := fun x => (γt x).1.1 / (γt T).1.1)
                  (g := Complex.log) (continuousAt_clog_helper hslit)
                  (((((continuous_fst.comp continuous_subtype_val).comp_continuousOn
                    (hγt.mono fun u hu => ⟨le_trans hs₁E.1.1 hu.1, le_trans hu.2 hTI.2⟩)) r hr))
                    |>.div_const (γt T).1.1))).sub continuousWithinAt_const
            obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
              (hglog_c.const_mul c⁻¹)
            have hBpos : (0 : ℝ) < ‖(γt a).1.2‖ * Real.exp (-|B|) :=
              mul_pos (norm_pos_iff.mpr hoff.2) (Real.exp_pos _)
            have h2c : ContinuousWithinAt (fun r => (γt r).1.2) (Icc a b) T :=
              (continuous_snd.comp continuous_subtype_val).comp_continuousOn hγt T hTI
            obtain ⟨η, hη, hη2⟩ := Metric.continuousWithinAt_iff.mp h2c
              (‖(γt a).1.2‖ * Real.exp (-|B|)) hBpos
            obtain ⟨sn, hsnE, hsngt⟩ := exists_lt_of_lt_csSup ⟨a, haE⟩
              (sub_lt_self T (lt_min (sub_pos.mpr hs₁lt) hη))
            have hsnT : sn ≤ T := le_csSup hTbdd hsnE
            have hsnI : sn ∈ Icc s₁ T :=
              ⟨by linarith [min_le_left (T - s₁) η], hsnT⟩
            obtain ⟨τn, hτnc, hτna, hτneq⟩ := hsnE.2
            -- `c * τn sn = glog sn` since both continuous on `[s₁, sn]`, same `exp`, agree at `s₁`!
            have hagree1 : ∀ (p q : ℝ) (f₁ f₂ : ℝ → ℂ), p ≤ q →
                ContinuousOn f₁ (Icc p q) → ContinuousOn f₂ (Icc p q) →
                (∀ r ∈ Icc p q, exp (f₁ r) = exp (f₂ r)) → f₁ p = f₂ p → f₁ q = f₂ q := by
              intro p q f₁ f₂ hpq hc1 hc2 hexp hfp
              let d : ℝ → ℂ := fun r => f₁ r - f₂ r
              have hdc : ContinuousOn d (Icc p q) := hc1.sub hc2
              have hd_loc : ∀ r ∈ Icc p q, ∃ ρ > (0 : ℝ), ∀ t ∈ Icc p q, dist t r < ρ →
                  d t = d r := fun r hr => by
                obtain ⟨ρ, hρ, hρc⟩ := Metric.continuousWithinAt_iff.mp (hdc r hr) 1 zero_lt_one
                refine ⟨ρ, hρ, fun t ht hdt => ?_⟩
                have h1 : exp (d t - d r) = 1 := by
                  simp [d, exp_sub, hexp t ht, hexp r hr, exp_ne_zero]
                obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
                have hlt' : ‖d t - d r‖ < 1 := mem_ball_iff_norm.mp (hρc ht hdt)
                rw [hn, norm_mul, norm_intCast, norm_mul, norm_mul, Complex.norm_ofNat,
                  norm_real, Real.norm_of_nonneg Real.pi_pos.le, norm_I, mul_one] at hlt'
                have hn0 : n = 0 := by
                  by_contra hnz
                  have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hnz
                  nlinarith [Real.two_le_pi]
                exact sub_eq_zero.mp (by simp [hn, hn0])
              by_contra hneq
              obtain ⟨x, hx, hx1, hx2⟩ := isPreconnected_Icc
                {t | t ∈ Icc p q → d t = 0} {t | t ∈ Icc p q → d t ≠ 0}
                (isOpen_iff_mem_nhds.mpr fun t ht => by
                  by_cases hm : t ∈ Icc p q
                  · obtain ⟨ρ, hρ, hρe⟩ := hd_loc t hm
                    filter_upwards [ball_mem_nhds t hρ] with u hu hum using (hρe u hum hu).trans (ht hm)
                  · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm] with u hu hum
                      using False.elim (hu hum))
                (isOpen_iff_mem_nhds.mpr fun t ht => by
                  by_cases hm : t ∈ Icc p q
                  · obtain ⟨ρ, hρ, hρe⟩ := hd_loc t hm
                    filter_upwards [ball_mem_nhds t hρ] with u hu hum hu0
                      using ht hm ((hρe u hum hu).symm.trans hu0)
                  · filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hm] with u hu hum
                      using False.elim (hu hum))
                (fun t _ => by by_cases h : d t = 0
                               · exact Or.inl fun _ => h
                               · exact Or.inr fun _ => h)
                ⟨p, left_mem_Icc.mpr hpq, fun _ => sub_eq_zero.mpr hfp⟩
                ⟨q, right_mem_Icc.mpr hpq, fun _ => sub_ne_zero.mpr hneq⟩
              exact hx2 hx (hx1 hx)
            have hs₁_eq : τn s₁ = τ₁ s₁ := hagree1 a s₁ τn τ₁ hs₁E.1.1
              (hτnc.mono fun r hr => ⟨hr.1, le_trans hr.2 hsnI.1⟩) hτ₁c
              (fun r hr => mul_left_cancel₀ hoff.2
                ((congrArg Prod.snd (hτneq r ⟨hr.1, le_trans hr.2 hsnI.1⟩)).symm.trans
                  (congrArg Prod.snd (hτ₁eq r hr))))
              (hτna.trans hτ₁a.symm)
            have hct_eq : c * τn sn = glog sn := hagree1 s₁ sn (fun r => c * τn r) glog hsnI.1
              ((hτnc.mono fun r hr => ⟨le_trans hs₁E.1.1 hr.1, hr.2⟩).const_mul c)
              (hglog_c.mono fun r hr => ⟨hr.1, le_trans hr.2 hsnT⟩)
              (fun r hr => by
                have hrI : r ∈ Icc a b := ⟨le_trans hs₁E.1.1 hr.1, le_trans hr.2 (le_trans hsnT hTI.2)⟩
                have hr1 : (γt r).1.1 = (γt a).1.1 * exp (c * τn r) :=
                  congrArg Prod.fst (hτneq r ⟨le_trans hs₁E.1.1 hr.1, hr.2⟩)
                have hs₁1 : (γt s₁).1.1 = (γt a).1.1 * exp (c * τ₁ s₁) :=
                  congrArg Prod.fst (hτ₁eq s₁ ⟨hs₁E.1.1, le_rfl⟩)
                have hr_ne : (γt r).1.1 ≠ 0 := by
                  intro h0; have := mem_ball_iff_norm.mp (hδ₀c ⟨hd_in r ⟨hr.1, le_trans hr.2 hsnT⟩, hrI⟩)
                  rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this; linarith
                have hs₁_ne : (γt s₁).1.1 ≠ 0 := by
                  intro h0; have := mem_ball_iff_norm.mp (hδ₀c ⟨hd_in s₁ ⟨le_rfl, hs₁le⟩, hs₁E.1⟩)
                  rw [h0, zero_div, zero_sub, norm_neg, norm_one] at this; linarith
                dsimp only [glog]
                rw [sub_eq_add_neg, exp_add, exp_add, exp_neg,
                  exp_log (div_ne_zero hr_ne hT1), exp_log (div_ne_zero hs₁_ne hT1),
                  show exp (c * τn r) = (γt r).1.1 / (γt a).1.1 from
                    (eq_div_iff hoff.1).mpr (by rw [mul_comm]; exact hr1.symm),
                  show exp (c * τ₁ s₁) = (γt s₁).1.1 / (γt a).1.1 from
                    (eq_div_iff hoff.1).mpr (by rw [mul_comm]; exact hs₁1.symm)]
                field_simp [hoff.1, hT1, hs₁_ne])
              (by dsimp only [glog]; rw [hs₁_eq]; ring)
            have hτn_le : ‖τn sn‖ ≤ |B| := by
              have hte : τn sn = c⁻¹ * glog sn := by rw [← hct_eq, inv_mul_cancel_left₀ hc]
              rw [hte]; exact le_trans (hB sn hsnI) (le_abs_self B)
            have hre_ge : -|B| ≤ (τn sn).re := by
              have := Complex.abs_re_le_norm (τn sn)
              rw [abs_le] at this; linarith
            have h2_ge : ‖(γt a).1.2‖ * Real.exp (-|B|) ≤ ‖(γt sn).1.2‖ := by
              rw [congrArg Prod.snd (hτneq sn ⟨hsnE.1.1, le_rfl⟩)]
              dsimp only [modelFlow]; rw [norm_mul, Complex.norm_exp]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hre_ge) (norm_nonneg _)
            have h2_lt : ‖(γt sn).1.2‖ < ‖(γt a).1.2‖ * Real.exp (-|B|) := by
              have hd : dist sn T < η := by
                rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsnT)]
                linarith [min_le_right (T - s₁) η]
              have h2d := hη2 hsnE.1 hd
              rwa [dist_eq_norm, hT2, sub_zero] at h2d
            linarith
      -- Finally show `T = b`: if `T < b`, `hloc_orb T` extends `T` strictly past `T`, contradiction!
      obtain ⟨τT, hτTc, hτTa, hτTeq⟩ := hTE.2
      have hTb : T = b := by
        by_contra hne_Tb
        have hTlt : T < b := lt_of_le_of_ne hTI.2 hne_Tb
        have hToff : IsOffAxis (.diag c) (γt T).1 := hτTeq T ⟨hTI.1, le_rfl⟩ ▸
          isOffAxis_modelFlow hoff (τT T)
        obtain ⟨δ, hδ, hδe⟩ := hloc_orb T hTI hToff
        let T' : ℝ := min b (T + δ / 2)
        have hTT' : T < T' := lt_min hTlt (by linarith)
        have hT'b : T' ≤ b := min_le_left _ _
        let τ' : ℝ → ℂ := fun s =>
          if s ≤ T then τT s else log ((γt s).1.2 / (γt T).1.2) + τT T
        have hT'E : T' ∈ E := by
          refine ⟨⟨le_trans hTI.1 hTT'.le, hT'b⟩, τ', ?_, by simp [τ', hTI.1, hτTa], fun s hs => ?_⟩
          · have hrc : ContinuousOn τ' (Icc T T') := by
              have hc0 : ContinuousOn
                  (fun s => log ((γt s).1.2 / (γt T).1.2) + τT T) (Icc T T') := fun s hs => by
                have hsI : s ∈ Icc a b := ⟨le_trans hTI.1 hs.1, le_trans hs.2 hT'b⟩
                have hds : dist s T < δ := by
                  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
                  linarith [hs.2, min_le_right b (T + δ / 2)]
                have hslit : (γt s).1.2 / (γt T).1.2 ∈ Complex.slitPlane :=
                  mem_slitPlane_of_dist_one (by rw [dist_eq_norm]; exact (hδe s hsI hds).1)
                exact (ContinuousAt.comp_continuousWithinAt (f := fun x => (γt x).1.2 / (γt T).1.2)
                  (g := Complex.log) (continuousAt_clog_helper hslit)
                  (((((continuous_snd.comp continuous_subtype_val).comp_continuousOn
                    (hγt.mono fun u hu => ⟨le_trans hTI.1 hu.1, le_trans hu.2 hT'b⟩)) s hs))
                    |>.div_const (γt T).1.2)).add continuousWithinAt_const
              exact hc0.congr fun s hs => by
                dsimp only [τ']; split_ifs with hle
                · have : s = T := le_antisymm hle hs.1; subst this
                  simp [div_self hToff.2]
                · rfl
            intro s hs
            by_cases h1 : s < T
            · have hm : ContinuousWithinAt τT (Icc a T') s :=
                (hτTc s ⟨hs.1, h1.le⟩).mono_of_mem_nhdsWithin
                  (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
                    (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h1)))
                    fun u ⟨hu1, (hu2 : u < T)⟩ => ⟨hu1.1, hu2.le⟩)
              exact hm.congr_of_eventuallyEq
                (eventually_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h1))
                  fun u (hu : u < T) => if_pos hu.le) (if_pos h1.le)
            · by_cases h2 : T < s
              · exact (hrc s ⟨h2.le, hs.2⟩).mono_of_mem_nhdsWithin
                  (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
                    (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h2)))
                    fun u ⟨hu1, (hu2 : T < u)⟩ => ⟨hu2.le, hu1.2⟩)
              · have hse : s = T := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
                rw [hse]
                refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
                obtain ⟨η₁, hη₁, hc1⟩ := Metric.continuousWithinAt_iff.mp
                  (hτTc T ⟨hTI.1, le_rfl⟩) ε hε
                obtain ⟨η₂, hη₂, hc2⟩ := Metric.continuousWithinAt_iff.mp
                  (hrc T ⟨le_rfl, hTT'.le⟩) ε hε
                refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun u hu hd => ?_⟩
                by_cases huT : u ≤ T
                · have h1u : τ' u = τT u := if_pos huT
                  have h1T : τ' T = τT T := if_pos le_rfl
                  rw [h1u, h1T]
                  exact hc1 ⟨hu.1, huT⟩ (lt_of_lt_of_le hd (min_le_left _ _))
                · exact hc2 ⟨(not_le.mp huT).le, hu.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
          · dsimp only [τ']; split_ifs with hsT
            · exact hτTeq s ⟨hs.1, hsT⟩
            · have hsI : s ∈ Icc a b := ⟨hs.1, le_trans hs.2 hT'b⟩
              have hds : dist s T < δ := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (not_le.mp hsT).le)]
                linarith [hs.2, min_le_right b (T + δ / 2)]
              rw [modelFlow_add, ← hτTeq T ⟨hTI.1, le_rfl⟩]
              exact (hδe s hsI hds).2
        linarith [le_csSup hTbdd hT'E]
      rw [hTb] at hτTc hτTeq
      exact ⟨τT, hτTc, hτTa, hτTeq⟩

/-- Every off-axis leaf of `F` on `HopfM` has identically trivial holonomy (`h =ᶠ[nhds 0] id`). -/
theorem offAxis_holonomy_trivial {F : SingularHolomorphicFoliation hopfAtlas}
    {m : FoliationModel} (hmc : ∀ c, m = .diag c → c ≠ 0)
    (hprop : ∀ (z : WType), ∀ u ∈ ball z.1 (locRad F z),
      ∃ μ : ℂ, μ ≠ 0 ∧ locVec F z u = μ • modelVec m u)
    (z₀ : WType) (hoff : IsOffAxis m z₀.1)
    {L : Set HopfM} {γ : ℝ → HopfM} {σ : ℂ → HopfM} {r : ℝ} {h : ℂ → ℂ}
    (hloop : IsLeafLoop F L (hopfPi z₀) γ)
    (htrans : IsHolomorphicTransversal F (hopfPi z₀) σ r)
    (hhol : IsHolonomyMap F γ σ r h) :
    h =ᶠ[nhds (0 : ℂ)] id := by
  obtain ⟨δ, k, t, φ, u, hδ, hδr, ht0, htl, htmono, hhd, hh0, _, hφ, hγsrc, hγlvl,
    huc, hu0, hu_init, hu_end, huchain⟩ := hhol
  -- Note `k ≥ 1` since `t 0 = 0 < 1 = t (Fin.last k)`
  have hk_pos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    subst this
    have : (0 : Fin 1) = Fin.last 0 := rfl
    have h01 : (0 : ℝ) = 1 := ht0.symm.trans (this ▸ htl)
    exact zero_ne_one h01
  have ht_in : ∀ i : Fin (k + 1), t i ∈ Icc (0 : ℝ) 1 := fun i =>
    ⟨ht0 ▸ htmono.monotone (Fin.zero_le i), htl ▸ htmono.monotone (Fin.le_last i)⟩
  -- Step 1: Lift `γ` continuously to `γt : Icc 0 1 → WType` with `γt 0 = z₀`
  obtain ⟨γt, hγtc, hγt0, hγtp⟩ := lift_path_hopfPi hloop.1 z₀ hloop.2.1.symm
  -- Step 2: Chain `offAxis_segment_flow` across `j : Fin k` to get continuous `τ : Icc 0 1 → ℂ`
  -- with `τ 0 = 0` and `(γt s).1 = modelFlow m (τ s) z₀.1` for all `s ∈ Icc 0 1`!
  have hchain_τ : ∀ (n : ℕ) (hn : n ≤ k), ∃ τ : ℝ → ℂ,
      ContinuousOn τ (Icc 0 (t ⟨n, Nat.lt_succ_of_le hn⟩)) ∧ τ 0 = 0 ∧
      ∀ s ∈ Icc (0 : ℝ) (t ⟨n, Nat.lt_succ_of_le hn⟩), (γt s).1 = modelFlow m (τ s) z₀.1 := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => 0, continuousOn_const, rfl, fun s hs => ?_⟩
      have h0eq : t ⟨0, Nat.zero_lt_succ k⟩ = 0 := ht0
      rw [h0eq] at hs
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      rw [hs0, hγt0, modelFlow_zero]
    | succ l ih =>
      intro hl
      have hlk : l < k := hl
      obtain ⟨τ₁, hτ₁c, hτ₁0, hτ₁eq⟩ := ih hlk.le
      let j : Fin k := ⟨l, hlk⟩
      set a := t j.castSucc
      set b := t j.succ
      have ha0 : 0 ≤ a := (ht_in j.castSucc).1
      have hab : a ≤ b := (htmono j.castSucc_lt_succ).le
      have hb1 : b ≤ 1 := (ht_in j.succ).2
      have ha_off : IsOffAxis m (γt a).1 :=
        hτ₁eq a ⟨ha0, le_rfl⟩ ▸ isOffAxis_modelFlow hoff (τ₁ a)
      obtain ⟨Δτ, hΔc, hΔ0, hΔeq⟩ := offAxis_segment_flow hmc hprop (hφ j) hab
        (hγtc.mono fun s hs => ⟨le_trans ha0 hs.1, le_trans hs.2 hb1⟩)
        (fun s hs => by rw [hγtp s ⟨le_trans ha0 hs.1, le_trans hs.2 hb1⟩]; exact hγsrc j s hs)
        (fun s hs => by
          rw [hγtp s ⟨le_trans ha0 hs.1, le_trans hs.2 hb1⟩,
            hγtp a ⟨ha0, le_trans hab hb1⟩]
          exact hγlvl j s hs)
        ha_off
      let τ₂ : ℝ → ℂ := fun s => if s ≤ a then τ₁ s else Δτ s + τ₁ a
      refine ⟨τ₂, ?_, by simp [τ₂, ha0, hτ₁0], fun s hs => ?_⟩
      · intro s hs
        by_cases h1 : s < a
        · have hm : ContinuousWithinAt τ₁ (Icc 0 b) s :=
            (hτ₁c s ⟨hs.1, h1.le⟩).mono_of_mem_nhdsWithin
              (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
                (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h1)))
                fun x ⟨hx1, (hx2 : x < a)⟩ => ⟨hx1.1, hx2.le⟩)
          exact hm.congr_of_eventuallyEq
            (eventually_of_mem (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds h1))
              fun x (hx : x < a) => if_pos hx.le) (if_pos h1.le)
        · by_cases h2 : a < s
          · have hm : ContinuousWithinAt (fun x => Δτ x + τ₁ a) (Icc 0 b) s :=
              ((hΔc.add (continuousOn_const (c := τ₁ a))) s ⟨h2.le, hs.2⟩).mono_of_mem_nhdsWithin
                (Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin
                  (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h2)))
                  fun x ⟨hx1, (hx2 : a < x)⟩ => ⟨hx2.le, hx1.2⟩)
            exact hm.congr_of_eventuallyEq
              (eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds h2))
                fun x (hx : a < x) => if_neg (not_le.mpr hx)) (if_neg (not_le.mpr h2))
          · have hse : s = a := le_antisymm (not_lt.mp h2) (not_lt.mp h1)
            rw [hse]
            refine Metric.continuousWithinAt_iff.mpr fun ε hε => ?_
            obtain ⟨η₁, hη₁, hc1⟩ := Metric.continuousWithinAt_iff.mp (hτ₁c a ⟨ha0, le_rfl⟩) ε hε
            obtain ⟨η₂, hη₂, hc2⟩ := Metric.continuousWithinAt_iff.mp
              ((hΔc.add (continuousOn_const (c := τ₁ a))) a ⟨le_rfl, hab⟩) ε hε
            refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun x hx hd => ?_⟩
            have h2a : τ₂ a = τ₁ a := if_pos le_rfl
            rw [h2a]; dsimp only [τ₂]; split_ifs with hxa
            · exact hc1 ⟨hx.1, hxa⟩ (lt_of_lt_of_le hd (min_le_left _ _))
            · have h2c := hc2 ⟨(not_le.mp hxa).le, hx.2⟩ (lt_of_lt_of_le hd (min_le_right _ _))
              change dist (Δτ x + τ₁ a) (Δτ a + τ₁ a) < ε at h2c
              rwa [hΔ0, zero_add] at h2c
      · dsimp only [τ₂]; split_ifs with hsa
        · exact hτ₁eq s ⟨hs.1, hsa⟩
        · rw [modelFlow_add, ← hτ₁eq a ⟨ha0, le_rfl⟩]; exact hΔeq s ⟨(not_le.mp hsa).le, hs.2⟩
  obtain ⟨τ, hτc, hτ0, hτeq⟩ := hchain_τ k le_rfl
  have htl' : t ⟨k, Nat.lt_succ_self k⟩ = 1 := htl
  rw [htl'] at hτc hτeq
  -- Step 3: Period identity `∃ n : ℤ, ∀ v, modelFlow m (τ 1) v = gRaw n v`!
  have hperiod : ∃ n : ℤ, ∀ v : ℂ × ℂ, modelFlow m (τ 1) v = gRaw n v := by
    have h1p : hopfPi (γt 1) = hopfPi z₀ :=
      (hγtp 1 (right_mem_Icc.mpr zero_le_one)).trans hloop.2.2.1
    obtain ⟨n, hn⟩ := hopfPi_eq_iff.mp h1p.symm
    have h1eq : modelFlow m (τ 1) z₀.1 = gRaw n z₀.1 :=
      (hτeq 1 (right_mem_Icc.mpr zero_le_one)).symm.trans hn.symm
    refine ⟨n, fun v => ?_⟩
    cases m with
    | horiz =>
      have h2 : z₀.1.2 = (3 : ℂ) ^ n * z₀.1.2 := congrArg Prod.snd h1eq
      have h3n : (3 : ℂ) ^ n = 1 := mul_left_cancel₀ hoff (by rw [mul_comm, ← h2, mul_one])
      have h3r : (3 : ℝ) ^ n = 1 := by
        have h3c : (((3 : ℝ) ^ n : ℝ) : ℂ) = 1 := by simpa using h3n
        exact_mod_cast h3c
      have hn0 : n = 0 := by
        by_contra hnz
        rcases lt_or_gt_of_ne hnz with hlt | hgt
        · have := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 3) hlt
          rw [h3r, zpow_zero] at this; linarith
        · have := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 3) hgt
          rw [h3r, zpow_zero] at this; linarith
      subst hn0
      have hτ1 : τ 1 = 0 := by
        have h1 : z₀.1.1 + τ 1 = z₀.1.1 := by simpa [modelFlow, gRaw] using congrArg Prod.fst h1eq
        exact add_left_cancel (a := z₀.1.1) (h1.trans (add_zero _).symm)
      simp [modelFlow, gRaw, hτ1]
    | vert =>
      have h1 : z₀.1.1 = (2 : ℂ) ^ n * z₀.1.1 := congrArg Prod.fst h1eq
      have h2n : (2 : ℂ) ^ n = 1 := mul_left_cancel₀ hoff (by rw [mul_comm, ← h1, mul_one])
      have h2r : (2 : ℝ) ^ n = 1 := by
        have h2c : (((2 : ℝ) ^ n : ℝ) : ℂ) = 1 := by simpa using h2n
        exact_mod_cast h2c
      have hn0 : n = 0 := by
        by_contra hnz
        rcases lt_or_gt_of_ne hnz with hlt | hgt
        · have := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hlt
          rw [h2r, zpow_zero] at this; linarith
        · have := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hgt
          rw [h2r, zpow_zero] at this; linarith
      subst hn0
      have hτ1 : τ 1 = 0 := by
        have h2 : z₀.1.2 + τ 1 = z₀.1.2 := by simpa [modelFlow, gRaw] using congrArg Prod.snd h1eq
        exact add_left_cancel (a := z₀.1.2) (h2.trans (add_zero _).symm)
      simp [modelFlow, gRaw, hτ1]
    | diag c =>
      have he1 : exp (c * τ 1) = (2 : ℂ) ^ n :=
        mul_left_cancel₀ hoff.1 (by simpa [modelFlow, gRaw, mul_comm] using congrArg Prod.fst h1eq)
      have he2 : exp (τ 1) = (3 : ℂ) ^ n :=
        mul_left_cancel₀ hoff.2 (by simpa [modelFlow, gRaw, mul_comm] using congrArg Prod.snd h1eq)
      ext <;> simp [modelFlow, gRaw, he1, he2, mul_comm]
  obtain ⟨n_per, hn_per⟩ := hperiod
  -- Step 4: Lift `σ` near `0` via `σt z = hopfChart z₀ (σ z)` and slide along `modelFlow m (τ s)`!
  let σt : ℂ → ℂ × ℂ := fun z => hopfChart z₀ (σ z)
  have hσc0 : ContinuousAt σ 0 :=
    (htrans.2.2.1 0 (mem_ball_self htrans.1)).continuousAt (ball_mem_nhds 0 htrans.1)
  have hz0_src : hopfPi z₀ ∈ (hopfChart z₀).source := ⟨z₀, mem_ball_self (wRad_pos z₀), rfl⟩
  have hσt_c0 : ContinuousAt σt 0 :=
    ((hopfChart z₀).continuousOn_toFun _ (htrans.2.1.symm ▸ hz0_src)).continuousAt
      ((hopfChart z₀).open_source.mem_nhds (htrans.2.1.symm ▸ hz0_src)) |>.comp hσc0
  have hσt0 : σt 0 = z₀.1 := by
    dsimp [σt]; rw [htrans.2.1]; exact hopfChartFun_apply z₀ (mem_ball_self (wRad_pos z₀))
  have hσ_lift : ∀ᶠ z in nhds (0 : ℂ), ∃ hz : σt z ≠ 0, hopfPi ⟨σt z, hz⟩ = σ z := by
    filter_upwards [hσc0.eventually (htrans.2.1.symm ▸ (hopfChart z₀).open_source.mem_nhds hz0_src)]
      with z hz
    have htb : σt z ∈ ball z₀.1 (wRad z₀) := (hopfChart z₀).map_source hz
    refine ⟨ball_wRad_ne_zero z₀ htb, ?_⟩
    rw [← hopfChartInv_eq z₀ htb]; exact (hopfChart z₀).left_inv hz
  -- For each `j : Fin k`, by compactness of `Icc (t j.castSucc) (t j.succ)`, for all `z` near `0`
  -- the slid path `s ↦ modelFlow m (τ s) (σt z)` is nonzero and lands in `(φ j).source`!
  have hslide_j : ∀ j : Fin k, ∀ᶠ z in nhds (0 : ℂ),
      ∀ s ∈ Icc (t j.castSucc) (t j.succ),
        ∃ h0 : modelFlow m (τ s) (σt z) ≠ 0,
          hopfPi ⟨modelFlow m (τ s) (σt z), h0⟩ ∈ (φ j).source := by
    intro j
    by_contra hno
    have hseq : ∀ N : ℕ, ∃ z ∈ ball (0 : ℂ) (1 / ((N : ℝ) + 1)),
        ∃ s ∈ Icc (t j.castSucc) (t j.succ),
          ¬ (∃ h0 : modelFlow m (τ s) (σt z) ≠ 0,
              hopfPi ⟨modelFlow m (τ s) (σt z), h0⟩ ∈ (φ j).source) := by
      intro N
      by_contra hall; push Not at hall
      exact hno (eventually_of_mem (ball_mem_nhds 0 (by positivity)) hall)
    choose zn hzn sn hsn hbad using hseq
    obtain ⟨s_lim, hs_lim, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.isSeqCompact hsn
    have hz_lim : Tendsto (zn ∘ ψ) atTop (nhds 0) := Metric.tendsto_atTop.mpr fun η hη => by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hη
      exact ⟨N, fun i hi => lt_trans (hzn (ψ i)) (lt_of_le_of_lt
        (one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_trans hi (hψ_mono.id_le i)) 1)) hN)⟩
    have hs_I : s_lim ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (ht_in j.castSucc).1 hs_lim.1, le_trans hs_lim.2 (ht_in j.succ).2⟩
    have hτ_lim : Tendsto (fun i => τ (sn (ψ i))) atTop (nhds (τ s_lim)) :=
      (hτc s_lim hs_I).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        hψ_lim (Eventually.of_forall fun i =>
          ⟨le_trans (ht_in j.castSucc).1 (hsn (ψ i)).1, le_trans (hsn (ψ i)).2 (ht_in j.succ).2⟩))
    have hmf_lim : Tendsto (fun i => modelFlow m (τ (sn (ψ i))) (σt (zn (ψ i)))) atTop
        (nhds (modelFlow m (τ s_lim) z₀.1)) :=
      (hσt0 ▸ ((continuous_modelFlow m).tendsto (τ s_lim, σt 0)).comp
        (hτ_lim.prodMk_nhds (hσt_c0.tendsto.comp hz_lim)))
    have h0_lim : modelFlow m (τ s_lim) z₀.1 = (γt s_lim).1 := (hτeq s_lim hs_I).symm
    have hsrc_lim : hopfPi (γt s_lim) ∈ (φ j).source := by
      rw [hγtp s_lim hs_I]; exact hγsrc j s_lim hs_lim
    have hopen : IsOpen {v : ℂ × ℂ | ∃ hv : v ≠ 0, hopfPi ⟨v, hv⟩ ∈ (φ j).source} := by
      have heq : {v : ℂ × ℂ | ∃ hv : v ≠ 0, hopfPi ⟨v, hv⟩ ∈ (φ j).source} =
          Subtype.val '' (hopfPi ⁻¹' (φ j).source) := by
        ext v; exact ⟨fun ⟨hv, h⟩ => ⟨⟨v, hv⟩, h, rfl⟩, fun ⟨⟨_, hv⟩, h, rfl⟩ => ⟨hv, h⟩⟩
      rw [heq]
      exact isOpen_ne.isOpenMap_subtype_val _ ((φ j).open_source.preimage continuous_quot_mk)
    obtain ⟨i, hi⟩ := (hmf_lim.eventually
      (hopen.mem_nhds (h0_lim.symm ▸ ⟨(γt s_lim).2, hsrc_lim⟩))).exists
    exact hbad (ψ i) hi
  -- Step 5: Induct on `j : Fin k` to get `∀ᶠ z in nhds 0, (φ j (u j.succ z)).2 = (φ j (w (t j.succ) z)).2`!
  classical
  let wPt : ℝ → ℂ → HopfM := fun s z =>
    if h0 : modelFlow m (τ s) (σt z) ≠ 0 then hopfPi ⟨modelFlow m (τ s) (σt z), h0⟩ else hopfPi z₀
  have hwPt_c0 : ∀ j : Fin k, ∀ s ∈ Icc (t j.castSucc) (t j.succ),
      ContinuousAt (wPt s) 0 ∧ wPt s 0 = γ s := by
    intro j s hs
    have hsI : s ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans (ht_in j.castSucc).1 hs.1, le_trans hs.2 (ht_in j.succ).2⟩
    have hm0 : modelFlow m (τ s) (σt 0) = (γt s).1 := by rw [hσt0, hτeq s hsI]
    have h0ne : modelFlow m (τ s) (σt 0) ≠ 0 := hm0 ▸ (γt s).2
    have hw0 : wPt s 0 = γ s := by
      dsimp only [wPt]; rw [dif_pos h0ne]
      have : (⟨modelFlow m (τ s) (σt 0), h0ne⟩ : WType) = γt s := Subtype.ext hm0
      rw [this]; exact hγtp s hsI
    have hmfc : ContinuousAt (fun z => modelFlow m (τ s) (σt z)) 0 :=
      ((continuous_modelFlow m).comp (continuous_const.prodMk continuous_id)).continuousAt.comp
        hσt_c0
    classical
    let lf : ℂ → WType := fun z =>
      if h0 : modelFlow m (τ s) (σt z) ≠ 0 then ⟨modelFlow m (τ s) (σt z), h0⟩ else z₀
    have hlfc : ContinuousAt lf 0 := Metric.continuousAt_iff.mpr fun ε hε => by
      obtain ⟨η₁, hη₁, hc1⟩ := Metric.eventually_nhds_iff.mp (hmfc.eventually_ne h0ne)
      obtain ⟨η₂, hη₂, hc2⟩ := Metric.continuousAt_iff.mp hmfc ε hε
      refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun {z} hz => ?_⟩
      have hzne : modelFlow m (τ s) (σt z) ≠ 0 := hc1 (lt_of_lt_of_le hz (min_le_left _ _))
      have h1 : lf z = ⟨modelFlow m (τ s) (σt z), hzne⟩ := dif_pos hzne
      have h2 : lf 0 = ⟨modelFlow m (τ s) (σt 0), h0ne⟩ := dif_pos h0ne
      rw [h1, h2]; exact hc2 (lt_of_lt_of_le hz (min_le_right _ _))
    have hwc : ContinuousAt (wPt s) 0 :=
      (ContinuousAt.comp (g := hopfPi) continuous_quot_mk.continuousAt hlfc).congr
        (eventually_of_mem (hmfc.eventually_ne h0ne) fun z hz => by
          have h1 : lf z = ⟨modelFlow m (τ s) (σt z), hz⟩ := dif_pos hz
          have h2 : wPt s z = hopfPi ⟨modelFlow m (τ s) (σt z), hz⟩ := dif_pos hz
          dsimp only [Function.comp_apply]; rw [h1, h2])
    exact ⟨hwc, hw0⟩
  have hind_lvl : ∀ (l : ℕ) (hl : l < k), ∀ᶠ z in nhds (0 : ℂ),
      (φ ⟨l, hl⟩ (u (⟨l, hl⟩ : Fin k).succ z)).2 =
        (φ ⟨l, hl⟩ (wPt (t (⟨l, hl⟩ : Fin k).succ) z)).2 := by
    intro l
    induction l with
    | zero =>
      intro hl
      let j0 : Fin k := ⟨0, hl⟩
      filter_upwards [ball_mem_nhds (0 : ℂ) hδ, hσ_lift, hslide_j j0] with z hz ⟨hσ0ne, hσeq⟩ hsl
      have hab : t j0.castSucc ≤ t j0.succ := (htmono j0.castSucc_lt_succ).le
      have hfl := modelFlow_snd_const_Icc hprop (hφ j0) hab
        (hτc.mono fun s hs => ⟨le_trans (ht_in j0.castSucc).1 hs.1, le_trans hs.2 (ht_in j0.succ).2⟩)
        (fun s hs => (hsl s hs).1) (fun s hs => (hsl s hs).2)
      have hw_start : wPt (t j0.castSucc) z = σ z := by
        have ht0' : t j0.castSucc = 0 := ht0
        have h0' : modelFlow m (τ (t j0.castSucc)) (σt z) = σt z := by
          rw [ht0', hτ0, modelFlow_zero]
        have h0ne' : modelFlow m (τ (t j0.castSucc)) (σt z) ≠ 0 := by rwa [h0']
        dsimp only [wPt]; rw [dif_pos h0ne']
        have : (⟨modelFlow m (τ (t j0.castSucc)) (σt z), h0ne'⟩ : WType) = ⟨σt z, hσ0ne⟩ :=
          Subtype.ext h0'
        rw [this]; exact hσeq
      have hw_end : wPt (t j0.succ) z =
          hopfPi ⟨modelFlow m (τ (t j0.succ)) (σt z), (hsl _ (right_mem_Icc.mpr hab)).1⟩ := by
        dsimp only [wPt]; rw [dif_pos (hsl _ (right_mem_Icc.mpr hab)).1]
      have hw_beg : wPt (t j0.castSucc) z =
          hopfPi ⟨modelFlow m (τ (t j0.castSucc)) (σt z), (hsl _ (left_mem_Icc.mpr hab)).1⟩ := by
        dsimp only [wPt]; rw [dif_pos (hsl _ (left_mem_Icc.mpr hab)).1]
      rw [← (huchain j0 z hz).2.2, show u j0.castSucc z = u 0 z from rfl, hu_init z hz,
        ← hw_start, hw_beg, hw_end, hfl]
    | succ i ih =>
      intro hl
      have hi : i < k := Nat.lt_of_succ_lt hl
      let j₁ : Fin k := ⟨i, hi⟩
      let j₂ : Fin k := ⟨i + 1, hl⟩
      have hidx : j₁.succ = j₂.castSucc := rfl
      set q := γ (t j₂.castSucc)
      have hq₁ : q ∈ (φ j₁).source := by
        dsimp only [q]; rw [← hidx]
        exact hγsrc j₁ (t j₁.succ) (right_mem_Icc.mpr (htmono j₁.castSucc_lt_succ).le)
      have hq₂ : q ∈ (φ j₂).source :=
        hγsrc j₂ (t j₂.castSucc) (left_mem_Icc.mpr (htmono j₂.castSucc_lt_succ).le)
      obtain ⟨U, hUo, hqU, _, _, hUsame⟩ :=
        foliatedChart_same_level_near hprop (hφ j₁) (hφ j₂) hq₁ hq₂
      have huc_q : ContinuousAt (u j₂.castSucc) 0 :=
        (huc j₂.castSucc 0 (mem_ball_self hδ)).continuousAt (ball_mem_nhds 0 hδ)
      have ⟨hwc_q, hw0_q⟩ :=
        hwPt_c0 j₂ (t j₂.castSucc) (left_mem_Icc.mpr (htmono j₂.castSucc_lt_succ).le)
      filter_upwards [ball_mem_nhds (0 : ℂ) hδ, ih hi, hslide_j j₂,
        huc_q.eventually (by rw [hu0 j₂.castSucc]; exact hUo.mem_nhds hqU),
        hwc_q.eventually (by rw [hw0_q]; exact hUo.mem_nhds hqU)] with z hz hprev hsl huU hwU
      have htr : (φ j₂ (u j₂.castSucc z)).2 = (φ j₂ (wPt (t j₂.castSucc) z)).2 :=
        hUsame _ huU _ hwU (hidx ▸ hprev)
      have hab : t j₂.castSucc ≤ t j₂.succ := (htmono j₂.castSucc_lt_succ).le
      have hfl := modelFlow_snd_const_Icc hprop (hφ j₂) hab
        (hτc.mono fun s hs => ⟨le_trans (ht_in j₂.castSucc).1 hs.1, le_trans hs.2 (ht_in j₂.succ).2⟩)
        (fun s hs => (hsl s hs).1) (fun s hs => (hsl s hs).2)
      have hw_beg : wPt (t j₂.castSucc) z =
          hopfPi ⟨modelFlow m (τ (t j₂.castSucc)) (σt z), (hsl _ (left_mem_Icc.mpr hab)).1⟩ := by
        dsimp only [wPt]; rw [dif_pos (hsl _ (left_mem_Icc.mpr hab)).1]
      have hw_end : wPt (t j₂.succ) z =
          hopfPi ⟨modelFlow m (τ (t j₂.succ)) (σt z), (hsl _ (right_mem_Icc.mpr hab)).1⟩ := by
        dsimp only [wPt]; rw [dif_pos (hsl _ (right_mem_Icc.mpr hab)).1]
      rw [← (huchain j₂ z hz).2.2, htr, hw_beg, hw_end, hfl]
  -- Step 6: Evaluate at `j_last = ⟨k - 1, _⟩`: `wPt 1 z = σ z` and `u (Fin.last k) z = σ (h z)`!
  let jl : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩
  have hjl_succ : jl.succ = Fin.last k := by ext; dsimp [jl]; omega
  have hp_jl : hopfPi z₀ ∈ (φ jl).source := by
    rw [← hloop.2.2.1, ← htl, ← hjl_succ]
    exact hγsrc jl (t jl.succ) (right_mem_Icc.mpr (htmono jl.castSucc_lt_succ).le)
  obtain ⟨η, hη, _, hinj⟩ :=
    transversal_snd_local_inj hprop htrans (hφ jl) hp_jl
  have hhc0 : ContinuousAt h 0 :=
    ((hhd 0 (mem_ball_self hδ)).differentiableAt (ball_mem_nhds 0 hδ)).continuousAt
  filter_upwards [ball_mem_nhds (0 : ℂ) (lt_min hδ hη),
    hhc0.eventually (hh0.symm ▸ ball_mem_nhds (0 : ℂ) hη),
    hσ_lift, hind_lvl (k - 1) (Nat.sub_lt hk_pos Nat.zero_lt_one)]
    with z hz hhz ⟨hσne, hσeq⟩ hlvl_end
  have hzδ : z ∈ ball (0 : ℂ) δ := ball_subset_ball (min_le_left _ _) hz
  have hzη : z ∈ ball (0 : ℂ) η := ball_subset_ball (min_le_right _ _) hz
  have hw1 : wPt (t jl.succ) z = σ z := by
    rw [hjl_succ, htl]
    have hgn : modelFlow m (τ 1) (σt z) = gRaw n_per (σt z) := hn_per (σt z)
    have hne1 : modelFlow m (τ 1) (σt z) ≠ 0 := hgn ▸ gRaw_ne_zero n_per hσne
    dsimp only [wPt]; rw [dif_pos hne1]
    have hact : (⟨modelFlow m (τ 1) (σt z), hne1⟩ : WType) = gAct n_per ⟨σt z, hσne⟩ :=
      Subtype.ext hgn
    rw [hact, hopfPi_gAct, hσeq]
  have hu_last : u jl.succ z = σ (h z) := by rw [hjl_succ]; exact hu_end z hzδ
  rw [hu_last, hw1] at hlvl_end
  have hhz' : h z ∈ ball (0 : ℂ) η := by simpa only [mem_ball, hh0] using hhz
  exact hinj (h z) hhz' z hzη hlvl_end

/-- Main theorem resolving MathOverflow 377535 affirmatively: on the primary non-resonant Hopf
surface `HopfM = (C^2 \ {0}) / <(2, 3)>` with its closed embedded real `2`-torus
`hopfA = (R^2 \ {0}) / <(2, 3)>`, for every singular holomorphic foliation `F` of `HopfM`, every
leaf `L` of `F` with non-trivial holonomy intersects `hopfA`. -/
theorem solution_main :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ConnectedSpace M) (atlas : ComplexSurfaceAtlas M) (A : Set M),
      IsClosedReal2Submanifold atlas A ∧
      ∀ (F : SingularHolomorphicFoliation atlas) (L : Set M),
        IsLeaf F L → HasNontrivialHolonomy F L → (L ∩ A).Nonempty := by
  refine ⟨HopfM, inferInstance, inferInstance, inferInstance, inferInstance,
    hopfAtlas, hopfA, isClosedReal2Submanifold_hopfA, fun F L hL hHol => ?_⟩
  obtain ⟨hsing, m, hmc, hprop⟩ := classify_foliation F
  obtain ⟨q₀, _, rfl⟩ := hL
  obtain ⟨p, γ, σ, r, h, hpL, hloop, htrans, hhol, hnot_id⟩ := hHol
  obtain ⟨z₀, rfl⟩ := hopfPi_surjective p
  cases m with
  | horiz =>
    by_cases hz2 : z₀.1.2 = 0
    · have hz1 : z₀.1.1 ≠ 0 := fun h1 => z₀.2 (Prod.ext h1 hz2)
      have hzeq : z₀ = ⟨(z₀.1.1, 0), by simp [hz1]⟩ := Subtype.ext (Prod.ext rfl hz2)
      have hpc := axis1_plaqueConnected_pt10 hsing (Or.inl rfl) hprop z₀.1.1 hz1
      rw [← hzeq] at hpc
      exact ⟨hopfPi pt10, plaqueConnected_trans hpL (plaqueConnected_symm hpc), pt10_mem_hopfA⟩
    · exact False.elim (hnot_id (offAxis_holonomy_trivial hmc hprop z₀ hz2 hloop htrans hhol))
  | vert =>
    by_cases hz1 : z₀.1.1 = 0
    · have hz2 : z₀.1.2 ≠ 0 := fun h2 => z₀.2 (Prod.ext hz1 h2)
      have hzeq : z₀ = ⟨(0, z₀.1.2), by simp [hz2]⟩ := Subtype.ext (Prod.ext hz1 rfl)
      have hpc := axis2_plaqueConnected_pt01 hsing (Or.inl rfl) hprop z₀.1.2 hz2
      rw [← hzeq] at hpc
      exact ⟨hopfPi pt01, plaqueConnected_trans hpL (plaqueConnected_symm hpc), pt01_mem_hopfA⟩
    · exact False.elim (hnot_id (offAxis_holonomy_trivial hmc hprop z₀ hz1 hloop htrans hhol))
  | diag c =>
    have hc : c ≠ 0 := hmc c rfl
    by_cases hz2 : z₀.1.2 = 0
    · have hz1 : z₀.1.1 ≠ 0 := fun h1 => z₀.2 (Prod.ext h1 hz2)
      have hzeq : z₀ = ⟨(z₀.1.1, 0), by simp [hz1]⟩ := Subtype.ext (Prod.ext rfl hz2)
      have hpc := axis1_plaqueConnected_pt10 hsing (Or.inr ⟨c, hc, rfl⟩) hprop z₀.1.1 hz1
      rw [← hzeq] at hpc
      exact ⟨hopfPi pt10, plaqueConnected_trans hpL (plaqueConnected_symm hpc), pt10_mem_hopfA⟩
    · by_cases hz1 : z₀.1.1 = 0
      · have hzeq : z₀ = ⟨(0, z₀.1.2), by simp [hz2]⟩ := Subtype.ext (Prod.ext hz1 rfl)
        have hpc := axis2_plaqueConnected_pt01 hsing (Or.inr ⟨c, hc, rfl⟩) hprop z₀.1.2 hz2
        rw [← hzeq] at hpc
        exact ⟨hopfPi pt01, plaqueConnected_trans hpL (plaqueConnected_symm hpc), pt01_mem_hopfA⟩
      · exact False.elim (hnot_id
          (offAxis_holonomy_trivial hmc hprop z₀ ⟨hz1, hz2⟩ hloop htrans hhol))

end MO377535

theorem OMA.solution : type_of% @OMA.S_mo_377535.main :=
  MO377535.solution_main
