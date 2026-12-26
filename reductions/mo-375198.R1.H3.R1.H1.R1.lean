import OMAReductions.R_mo_375198_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of mo-375198.R1.H3.R1.H1: surface topology on closed connected orientable
smooth surfaces not diffeomorphic to S^2.

We reduce OMA.R_mo_375198_R1_H3_R1.H1 to three geometric hypotheses:
1. H1 (Non-separating simple closed curve): every closed connected orientable smooth surface
   not diffeomorphic to S^2 contains a smooth embedded circle whose complement is connected.
2. H2 (Dual transverse curve): every non-separating smooth embedded circle on a closed
   connected orientable smooth surface admits a dual smooth embedded circle intersecting it
   transversely at a single point.
3. H3 (Plumbing of a dual pair): every pair of transversely single-intersecting smooth
   embedded circles on a closed connected orientable smooth surface has an open neighborhood
   diffeomorphic to the open punctured torus cross torusCross in Circle x Circle.

The main theorem constructs smooth maps p, q : S -> Circle and smooth embedded closed curves
c_n : Circle -> S with analytic winding integrals 2*pi*n and 2*pi directly from an open
diffeomorphism torusCross -> V subset S.
-/

namespace OMA.R_mo_375198_R1_H3_R1_H1_R1

open OMA.S_mo_375198 OMA.R_mo_375198_R1 OMA.R_mo_375198_R1_H3_R1
open Bundle Manifold MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold Classical Topology

noncomputable section

/-- Non-separating circle hypothesis: every closed connected orientable smooth surface not
diffeomorphic to the 2-sphere contains a smooth embedded circle with connected complement. -/
def H1 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S],
    IsOrientableSurface (S := S) →
    ¬ Nonempty (Diffeomorph (𝓡 2) (𝓡 2) S (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞) →
    ∃ α : Circle → S,
      IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α ∧
      IsConnected (Set.range α)ᶜ

/-- Dual curve hypothesis: every non-separating smooth embedded circle on a closed connected
orientable smooth surface admits a smooth embedded circle intersecting it transversely at a
single point. -/
def H2 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S],
    IsOrientableSurface (S := S) →
    ∀ α : Circle → S,
      IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α →
      IsConnected (Set.range α)ᶜ →
      ∃ β : Circle → S,
        IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ β ∧
        α 1 = β 1 ∧
        (∀ u v : Circle, α u = β v → u = 1 ∧ v = 1) ∧
        LinearIndependent ℝ
          ![deriv (extChartAt (𝓡 2) (α 1) ∘ α ∘ Circle.exp) 0,
            deriv (extChartAt (𝓡 2) (α 1) ∘ β ∘ Circle.exp) 0]

/-- Plumbing hypothesis: any two smooth embedded circles intersecting transversely at a single
point on a closed connected orientable smooth surface admit an open neighborhood diffeomorphic
to the open punctured-torus cross in `Circle × Circle`. -/
def H3 : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
    [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S],
    IsOrientableSurface (S := S) →
    ∀ α β : Circle → S,
      IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ α →
      IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ β →
      α 1 = β 1 →
      (∀ u v : Circle, α u = β v → u = 1 ∧ v = 1) →
      LinearIndependent ℝ
        ![deriv (extChartAt (𝓡 2) (α 1) ∘ α ∘ Circle.exp) 0,
          deriv (extChartAt (𝓡 2) (α 1) ∘ β ∘ Circle.exp) 0] →
      ∃ V : Opens S,
        Nonempty (Diffeomorph TorusModel (𝓡 2)
          (⟨{z : Circle × Circle | (0 : ℝ) < (z.1 : ℂ).re ∨ (0 : ℝ) < (z.2 : ℂ).re},
            (isOpen_lt continuous_const
              (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst))).union
            (isOpen_lt continuous_const
              (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)))⟩ :
            Opens (Circle × Circle)) V ∞)

/-! ### Helper definitions and lemmas -/

section Helpers

private def torusCross : Opens (Circle × Circle) :=
  ⟨{z : Circle × Circle | (0 : ℝ) < (z.1 : ℂ).re ∨ (0 : ℝ) < (z.2 : ℂ).re},
    (isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst))).union
    (isOpen_lt continuous_const
      (Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)))⟩

private abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- Smooth degree-1 self-map of `Circle` supported inside the arc `Re(z) ≥ 1/2`. -/
private def psiCircle (z : Circle) : Circle :=
  if (0 : ℝ) < (z : ℂ).re then
    Circle.exp (2 * Real.pi * Real.smoothTransition (4 * (z : ℂ).im - 1))
  else 1

private lemma circle_re_sq_add_im_sq (z : Circle) :
    (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have hnorm : ‖(z : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp z.2
  have hns : Complex.normSq (z : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  simpa [Complex.normSq_apply, sq] using hns

private lemma psiCircle_eq_one_of_re_lt_half {z : Circle} (hz : (z : ℂ).re < 1 / 2) :
    psiCircle z = 1 := by
  unfold psiCircle
  split_ifs with hpos
  · have hsq := circle_re_sq_add_im_sq z
    have hre_sq : (z : ℂ).re ^ 2 < 1 / 4 := by nlinarith
    have him_sq : 3 / 4 < (z : ℂ).im ^ 2 := by linarith
    rcases le_or_gt (z : ℂ).im 0 with hle | hgt
    · have him : (z : ℂ).im ≤ 1 / 4 := by linarith
      have htr : Real.smoothTransition (4 * (z : ℂ).im - 1) = 0 :=
        Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [htr, mul_zero, Circle.exp_zero]
    · have him : 1 / 2 ≤ (z : ℂ).im := by nlinarith
      have htr : Real.smoothTransition (4 * (z : ℂ).im - 1) = 1 :=
        Real.smoothTransition.one_of_one_le (by linarith)
      rw [htr, mul_one, Circle.exp_two_pi]
  · rfl

private lemma contMDiff_coe_circle_local :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  exact contMDiff_coe_sphere

private lemma contMDiff_psiCircle : ContMDiff (𝓡 1) (𝓡 1) ∞ psiCircle := by
  intro z
  by_cases hpos : (0 : ℝ) < (z : ℂ).re
  · let g : Circle → Circle := fun w =>
      Circle.exp (2 * Real.pi * Real.smoothTransition (4 * (w : ℂ).im - 1))
    have hg : ContMDiff (𝓡 1) (𝓡 1) ∞ g := by
      have him : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun w : Circle => (w : ℂ).im) :=
        Complex.imCLM.contDiff.contMDiff.comp contMDiff_coe_circle_local
      have hlin : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun w : Circle => 4 * (w : ℂ).im - 1) :=
        (contMDiff_const.mul him).sub contMDiff_const
      have htr : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
          (fun w : Circle => Real.smoothTransition (4 * (w : ℂ).im - 1)) :=
        (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contMDiff.comp hlin
      have hmul : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞
          (fun w : Circle => 2 * Real.pi * Real.smoothTransition (4 * (w : ℂ).im - 1)) :=
        contMDiff_const.mul htr
      exact contMDiff_circleExp.comp hmul
    have hopen : IsOpen {w : Circle | (0 : ℝ) < (w : ℂ).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
    refine (hg z).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hpos] with w hw
    simp [psiCircle, g, hw]
  · have hlt : (z : ℂ).re < 1 / 2 := by linarith
    have hopen : IsOpen {w : Circle | (w : ℂ).re < 1 / 2} :=
      isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
    refine (contMDiffAt_const (c := (1 : Circle))).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hlt] with w hw
    exact psiCircle_eq_one_of_re_lt_half hw

/-- Smooth lift of `psiCircle ∘ Circle.exp` on `[0, 2π]`. -/
private def phiAux (θ : ℝ) : ℝ :=
  if θ < Real.pi / 2 then
    2 * Real.pi * Real.smoothTransition (4 * Real.sin θ - 1)
  else 2 * Real.pi

private lemma phiAux_eq_two_pi_of_pi_div_four_lt {θ : ℝ} (hθ : Real.pi / 4 < θ) :
    phiAux θ = 2 * Real.pi := by
  unfold phiAux
  split_ifs with hlt
  · have hsin_gt : Real.sin (Real.pi / 6) < Real.sin θ :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) (le_of_lt hlt)
        (by linarith [Real.pi_pos])
    rw [Real.sin_pi_div_six] at hsin_gt
    have htr : Real.smoothTransition (4 * Real.sin θ - 1) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    rw [htr, mul_one]
  · rfl

private lemma contDiff_phiAux : ContDiff ℝ ∞ phiAux := by
  rw [contDiff_iff_contDiffAt]
  intro θ
  by_cases hlt : θ < Real.pi / 2
  · have hbase : ContDiff ℝ ∞
        (fun t : ℝ => 2 * Real.pi * Real.smoothTransition (4 * Real.sin t - 1)) :=
      contDiff_const.mul
        ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
          ((contDiff_const.mul Real.contDiff_sin).sub contDiff_const))
    refine (hbase.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hlt] with t ht
    simp [phiAux, Set.mem_Iio.mp ht]
  · have hgt : Real.pi / 4 < θ := by linarith [Real.pi_pos]
    refine (contDiffAt_const (c := 2 * Real.pi)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hgt] with t ht
    exact phiAux_eq_two_pi_of_pi_div_four_lt ht

private lemma phiAux_zero : phiAux 0 = 0 := by
  have hpos : (0 : ℝ) < Real.pi / 2 := by positivity
  simp [phiAux, hpos, Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]

private lemma phiAux_two_pi : phiAux (2 * Real.pi) = 2 * Real.pi := by
  have hnot : ¬ (2 * Real.pi < Real.pi / 2) := by linarith [Real.pi_pos]
  simp [phiAux, hnot]

private lemma psiCircle_exp_eq_of_mem_Icc {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) :
    psiCircle (Circle.exp θ) = Circle.exp (phiAux θ) := by
  rcases hθ with ⟨h0, h2pi⟩
  have hre : ((Circle.exp θ : Circle) : ℂ).re = Real.cos θ := by
    simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have him : ((Circle.exp θ : Circle) : ℂ).im = Real.sin θ := by
    simp [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold psiCircle phiAux
  rw [hre, him]
  by_cases h1 : θ < Real.pi / 2
  · have hcos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
    simp [h1, hcos]
  · simp only [h1, ite_false, Circle.exp_two_pi]
    split_ifs with hcos
    · by_cases h2 : θ ≤ 3 * Real.pi / 2
      · have hcos_le : Real.cos θ ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.mp h1) (by linarith)
        linarith
      · have hsin_le : Real.sin θ ≤ 0 := by
          have hsin_eq : Real.sin θ = -Real.sin (θ - Real.pi) := by
            rw [Real.sin_sub_pi, neg_neg]
          rw [hsin_eq]
          have hpos_sin : 0 ≤ Real.sin (θ - Real.pi) :=
            Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) (by linarith)
          linarith
        have htr : Real.smoothTransition (4 * Real.sin θ - 1) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [htr, mul_zero, Circle.exp_zero]
    · rfl

/-- Complex-valued path `t ↦ (psiCircle (Circle.exp t) : ℂ)`. -/
private def psiExpC (t : ℝ) : ℂ := (psiCircle (Circle.exp t) : ℂ)

private lemma contDiff_psiExpC : ContDiff ℝ ∞ psiExpC := by
  rw [← contMDiff_iff_contDiff]
  exact (contMDiff_coe_circle_local.comp contMDiff_psiCircle).comp contMDiff_circleExp

private lemma psiExpC_periodic : Function.Periodic psiExpC (2 * Real.pi) := by
  intro t
  simp [psiExpC, Circle.exp_add, Circle.exp_two_pi]

/-- Winding density of `psiCircle ∘ Circle.exp`. -/
private def windingDensity (t : ℝ) : ℝ :=
  @inner ℝ ℂ _ (Complex.I * psiExpC t) (deriv psiExpC t)

private lemma continuous_windingDensity : Continuous windingDensity := by
  have hdz_eq : deriv psiExpC = fun t => fderiv ℝ psiExpC t 1 := by
    ext t
    exact ((contDiff_psiExpC.differentiable (by simp) t).hasFDerivAt).hasDerivAt.deriv
  have hdz : Continuous (deriv psiExpC) := by
    rw [hdz_eq]
    exact (contDiff_psiExpC.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  exact (continuous_const.mul contDiff_psiExpC.continuous).inner hdz

private lemma periodic_windingDensity : Function.Periodic windingDensity (2 * Real.pi) := by
  intro t
  unfold windingDensity
  rw [psiExpC_periodic t]
  have hshift : (psiExpC ∘ fun s => s + 2 * Real.pi) = psiExpC := funext psiExpC_periodic
  have hder : deriv psiExpC (t + 2 * Real.pi) = deriv psiExpC t := by
    have h1 := ((contDiff_psiExpC.differentiable (by simp) (t + 2 * Real.pi)).hasDerivAt).scomp t
      ((hasDerivAt_id t).add_const (2 * Real.pi))
    rw [one_smul] at h1
    change HasDerivAt (psiExpC ∘ fun s => s + 2 * Real.pi) (deriv psiExpC (t + 2 * Real.pi)) t at h1
    rw [hshift] at h1
    exact h1.deriv.symm
  rw [hder]

private lemma inner_I_mul_exp_deriv {α : ℝ → ℝ} {t : ℝ} (hα : DifferentiableAt ℝ α t) :
    @inner ℝ ℂ _ (Complex.I * (Circle.exp (α t) : ℂ))
      (deriv (fun s => (Circle.exp (α s) : ℂ)) t) = deriv α t := by
  have hexp : HasDerivAt (fun s => (Circle.exp (α s) : ℂ))
      (((deriv α t : ℝ) : ℂ) * Complex.I * (Circle.exp (α t) : ℂ)) t := by
    have h1 : HasDerivAt (fun s => (α s : ℂ) * Complex.I)
        (((deriv α t : ℝ) : ℂ) * Complex.I) t :=
      (hα.hasDerivAt.ofReal_comp).mul_const Complex.I
    have h2 := h1.cexp
    have hfun : (fun s => Complex.exp ((α s : ℂ) * Complex.I)) =
        (fun s => (Circle.exp (α s) : ℂ)) := by
      ext s; simp [Circle.coe_exp]
    rw [hfun] at h2
    simpa [Circle.coe_exp, mul_comm, mul_left_comm, mul_assoc] using h2
  rw [hexp.deriv]
  have hmul : ((deriv α t : ℝ) : ℂ) * Complex.I * (Circle.exp (α t) : ℂ) =
      (deriv α t) • (Complex.I * (Circle.exp (α t) : ℂ)) := by
    rw [Complex.real_smul, mul_assoc]
  rw [hmul, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖Complex.I * (Circle.exp (α t) : ℂ)‖ = 1 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact mem_sphere_zero_iff_norm.mp (Circle.exp (α t)).2
  rw [hnorm, one_pow, mul_one]

private lemma windingDensity_eq_deriv_phiAux_on_Ioo {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) :
    windingDensity t = deriv phiAux t := by
  have heq : psiExpC =ᶠ[𝓝 t] fun s => (Circle.exp (phiAux s) : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact congrArg Subtype.val (psiCircle_exp_eq_of_mem_Icc (Ioo_subset_Icc_self hs))
  unfold windingDensity
  rw [heq.eq_of_nhds, heq.deriv_eq]
  exact inner_I_mul_exp_deriv (contDiff_phiAux.differentiable (by simp) t)

private lemma intervalIntegral_windingDensity :
    ∫ t in (0 : ℝ)..(2 * Real.pi), windingDensity t = 2 * Real.pi := by
  have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi), windingDensity t =
      ∫ t in (0 : ℝ)..(2 * Real.pi), deriv phiAux t := by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [intervalIntegral.integral_of_le h2pi, intervalIntegral.integral_of_le h2pi]
    rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    exact windingDensity_eq_deriv_phiAux_on_Ioo ht
  rw [hcongr]
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt phiAux (deriv phiAux x) x :=
    fun x _ => (contDiff_phiAux.differentiable (by simp) x).hasDerivAt
  have hcont : Continuous (deriv phiAux) := by
    have hdeq : deriv phiAux = fun t => fderiv ℝ phiAux t 1 := by
      ext t; exact ((contDiff_phiAux.differentiable (by simp) t).hasFDerivAt).hasDerivAt.deriv
    rw [hdeq]
    exact (contDiff_phiAux.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  rw [phiAux_two_pi, phiAux_zero, sub_zero]

private lemma setIntegral_winding_q :
    (∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      let z : ℝ → ℂ := fun t => (psiCircle (Circle.exp t) : ℂ)
      @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) = 2 * Real.pi := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  change ∫ θ in Icc (0 : ℝ) (2 * Real.pi), windingDensity θ = 2 * Real.pi
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h2pi]
  exact intervalIntegral_windingDensity

private lemma circle_exp_nsmul (n : ℕ) (x : ℝ) :
    (Circle.exp x) ^ n = Circle.exp ((n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← Circle.exp_add]
    congr 1
    push_cast
    ring

private lemma setIntegral_winding_p (n : ℕ) :
    (∫ θ in Icc (0 : ℝ) (2 * Real.pi),
      let z : ℝ → ℂ := fun t => (psiCircle ((psiCircle (Circle.exp t)) ^ n) : ℂ)
      @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) = 2 * Real.pi * (n : ℝ) := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let f : ℝ → ℝ := fun t => (n : ℝ) * phiAux t
  let f' : ℝ → ℝ := fun t => (n : ℝ) * deriv phiAux t
  have hf_diff : ∀ t, HasDerivAt f (f' t) t := fun t =>
    ((contDiff_phiAux.differentiable (by simp) t).hasDerivAt).const_mul (n : ℝ)
  have hf'_cont : Continuous f' := by
    have hdeq : deriv phiAux = fun t => fderiv ℝ phiAux t 1 := by
      ext t; exact ((contDiff_phiAux.differentiable (by simp) t).hasFDerivAt).hasDerivAt.deriv
    have hcont : Continuous (deriv phiAux) := by
      rw [hdeq]
      exact (contDiff_phiAux.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
    exact continuous_const.mul hcont
  let zn : ℝ → ℂ := fun t => (psiCircle ((psiCircle (Circle.exp t)) ^ n) : ℂ)
  have hcongr_Ioo : ∀ θ ∈ Ioo (0 : ℝ) (2 * Real.pi),
      @inner ℝ ℂ _ (Complex.I * zn θ) (deriv zn θ) = windingDensity (f θ) * f' θ := by
    intro θ hθ
    have heq : zn =ᶠ[𝓝 θ] fun s => psiExpC (f s) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with s hs
      have h1 := psiCircle_exp_eq_of_mem_Icc (Ioo_subset_Icc_self hs)
      simp only [zn, psiExpC, f, h1, circle_exp_nsmul]
    rw [heq.eq_of_nhds, heq.deriv_eq]
    have hcomp : HasDerivAt (psiExpC ∘ f)
        (f' θ • deriv psiExpC (f θ)) θ :=
      ((contDiff_psiExpC.differentiable (by simp) (f θ)).hasDerivAt).scomp θ (hf_diff θ)
    have hderiv_eq : deriv (fun s => psiExpC (f s)) θ = f' θ • deriv psiExpC (f θ) := hcomp.deriv
    rw [hderiv_eq, real_inner_smul_right, mul_comm]
    rfl
  rw [← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Icc]
  have h1 : (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), @inner ℝ ℂ _ (Complex.I * zn θ) (deriv zn θ)) =
      ∫ θ in Ioo (0 : ℝ) (2 * Real.pi), windingDensity (f θ) * f' θ :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr_Ioo
  change (∫ θ in Ioo (0 : ℝ) (2 * Real.pi), @inner ℝ ℂ _ (Complex.I * zn θ) (deriv zn θ)) =
    2 * Real.pi * (n : ℝ)
  rw [h1, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le h2pi]
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (0 : ℝ)) (b := 2 * Real.pi) (f := f) (f' := f') (g := windingDensity)
    (fun x _ => hf_diff x) hf'_cont.continuousOn continuous_windingDensity
  change (∫ x in (0 : ℝ)..(2 * Real.pi), (windingDensity ∘ f) x * f' x) = 2 * Real.pi * (n : ℝ)
  rw [hsub]
  have hf0 : f 0 = 0 := by simp [f, phiAux_zero]
  have hf2pi : f (2 * Real.pi) = 0 + (n : ℤ) • (2 * Real.pi) := by
    simp [f, phiAux_two_pi, zsmul_eq_mul]
  rw [hf0, hf2pi]
  rw [periodic_windingDensity.intervalIntegral_add_zsmul_eq (n : ℤ) 0
    (fun a b => continuous_windingDensity.intervalIntegrable a b)]
  rw [zero_add, intervalIntegral_windingDensity, zsmul_eq_mul]
  push_cast
  ring

/-- Canonical linear equivalence `(E1 × E1) ≃L[ℝ] Coordinates`. -/
private def e1ProdToCoords : (E1 × E1) ≃L[ℝ] Coordinates :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin])

private def e1ProdToCoordsFun : ModelProd E1 E1 → Coordinates :=
  fun p => e1ProdToCoords p

private def e1ProdToCoordsSymmFun : Coordinates → ModelProd E1 E1 :=
  fun v => e1ProdToCoords.symm v

private lemma contMDiff_e1ProdToCoords :
    ContMDiff TorusModel (𝓡 2) ∞ e1ProdToCoordsFun := by
  rw [contMDiff_iff]
  refine ⟨e1ProdToCoords.continuous, fun _ _ => ?_⟩
  exact e1ProdToCoords.contDiff.contDiffOn

private lemma contMDiff_e1ProdToCoords_symm :
    ContMDiff (𝓡 2) TorusModel ∞ e1ProdToCoordsSymmFun := by
  rw [contMDiff_iff]
  refine ⟨e1ProdToCoords.symm.continuous, fun _ _ => ?_⟩
  exact e1ProdToCoords.symm.contDiff.contDiffOn

private lemma isSmoothEmbedding_mk_one :
    IsSmoothEmbedding (𝓡 1) TorusModel ∞ (fun u : Circle => ((1 : Circle), u)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨E1, inferInstance, inferInstance, fun u => ?_⟩
    let c1 : OpenPartialHomeomorph Circle E1 := chartAt E1 (1 : Circle)
    let shift : Homeomorph E1 E1 := Homeomorph.addRight (-c1 1)
    let c1' : OpenPartialHomeomorph Circle E1 := c1.trans shift.toOpenPartialHomeomorph
    have hc1'_mem : c1' ∈ IsManifold.maximalAtlas (𝓡 1) ∞ Circle := by
      refine c1'.mem_maximalAtlas_of_contMDiffOn ?_ ?_
      · intro x hx
        have hx' : x ∈ c1.source := by simpa [c1'] using hx
        have hsub : c1'.source ⊆ c1.source := fun z hz => by simpa [c1'] using hz
        have hshift : ContMDiff (𝓡 1) (𝓡 1) ∞ shift :=
          (contDiff_id.add contDiff_const).contMDiff
        have hcomp : ContMDiffWithinAt (𝓡 1) (𝓡 1) ∞ (shift ∘ c1) c1'.source x :=
          (hshift (c1 x)).comp_contMDiffWithinAt x
            ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 1)
              (IsManifold.chart_mem_maximalAtlas (1 : Circle)) x hx').mono hsub)
        exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) rfl
      · intro y hy
        have hy' : shift.symm y ∈ c1.target := by simpa [c1'] using hy
        have hshift_symm : ContMDiff (𝓡 1) (𝓡 1) ∞ shift.symm :=
          (contDiff_id.sub contDiff_const).contMDiff
        have h1 := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 1) (n := ∞)
          (IsManifold.chart_mem_maximalAtlas (1 : Circle)) (shift.symm y) hy'
        have hcomp : ContMDiffWithinAt (𝓡 1) (𝓡 1) ∞ (c1.symm ∘ shift.symm) c1'.target y :=
          h1.comp y (hshift_symm y).contMDiffWithinAt (fun z hz => by simpa [c1'] using hz)
        exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) rfl
    have hc1'_one : c1' 1 = 0 := by
      change c1 1 + (-c1 1) = 0
      simp
    have h1_mem : (1 : Circle) ∈ c1'.source := by
      simp [c1', c1, mem_chart_source]
    let dom : OpenPartialHomeomorph Circle E1 := chartAt E1 u
    let cod : OpenPartialHomeomorph (Circle × Circle) (ModelProd E1 E1) := c1'.prod dom
    have hcod_mem : cod ∈ IsManifold.maximalAtlas TorusModel ∞ (Circle × Circle) :=
      IsManifold.mem_maximalAtlas_prod hc1'_mem (IsManifold.chart_mem_maximalAtlas u)
    let eqv : (E1 × E1) ≃L[ℝ] (E1 × E1) := ContinuousLinearEquiv.prodComm ℝ E1 E1
    refine IsImmersionAtOfComplement.mk_of_charts eqv dom cod
      (mem_chart_source E1 u) ⟨h1_mem, mem_chart_source E1 u⟩
      (IsManifold.chart_mem_maximalAtlas u) hcod_mem
      (fun y hy => ⟨h1_mem, hy⟩) ?_
    intro x hx
    have hx' : x ∈ dom.target := by simpa [OpenPartialHomeomorph.extend] using hx
    change (c1' 1, dom (dom.symm x)) = (0, x)
    rw [hc1'_one, dom.right_inv hx']
  · have hcont : Continuous (fun u : Circle => ((1 : Circle), u)) :=
      continuous_const.prodMk continuous_id
    have hinj : Function.Injective (fun u : Circle => ((1 : Circle), u)) := fun _ _ h =>
      congrArg Prod.snd h
    exact (hcont.isClosedEmbedding hinj).isEmbedding

private def shearDiffeo (n : ℕ) :
    Diffeomorph TorusModel TorusModel (Circle × Circle) (Circle × Circle) ∞ where
  toFun p := (p.1 * (psiCircle p.2) ^ n, p.2)
  invFun p := (p.1 * ((psiCircle p.2) ^ n)⁻¹, p.2)
  left_inv p := by simp [mul_assoc]
  right_inv p := by simp [mul_assoc]
  contMDiff_toFun := by
    have hpow : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun u : Circle => (psiCircle u) ^ n) := by
      induction n with
      | zero => simpa using contMDiff_const (c := (1 : Circle))
      | succ k ih =>
        intro u
        refine ((ih u).mul (contMDiff_psiCircle u)).congr_of_eventuallyEq ?_
        exact Filter.Eventually.of_forall fun v => by simp [pow_succ]
    exact (contMDiff_fst.mul (hpow.comp contMDiff_snd)).prodMk contMDiff_snd
  contMDiff_invFun := by
    have hpow : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun u : Circle => ((psiCircle u) ^ n)⁻¹) := by
      have hp : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun u : Circle => (psiCircle u) ^ n) := by
        induction n with
        | zero => simpa using contMDiff_const (c := (1 : Circle))
        | succ k ih =>
          intro u
          refine ((ih u).mul (contMDiff_psiCircle u)).congr_of_eventuallyEq ?_
          exact Filter.Eventually.of_forall fun v => by simp [pow_succ]
      exact hp.inv
    exact (contMDiff_fst.mul (hpow.comp contMDiff_snd)).prodMk contMDiff_snd

private lemma isSmoothEmbedding_diffeo_comp_torus
    (Ψ : Diffeomorph TorusModel TorusModel (Circle × Circle) (Circle × Circle) ∞)
    {f : Circle → Circle × Circle} (hf : IsSmoothEmbedding (𝓡 1) TorusModel ∞ f) :
    IsSmoothEmbedding (𝓡 1) TorusModel ∞ (Ψ ∘ f) := by
  refine ⟨?_, Ψ.toHomeomorph.isEmbedding.comp hf.isEmbedding⟩
  rcases hf.isImmersion with ⟨F, hF1, hF2, hF⟩
  refine ⟨F, hF1, hF2, fun x => ?_⟩
  have hx := hF x
  let cod' := Ψ.symm.toHomeomorph.toOpenPartialHomeomorph.trans hx.codChart
  have hcod'_mem : cod' ∈ IsManifold.maximalAtlas TorusModel ∞ (Circle × Circle) := by
    refine cod'.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · intro y hy
      have hy' : Ψ.symm y ∈ hx.codChart.source := by simpa [cod'] using hy
      exact (contMDiffOn_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas (Ψ.symm y) hy').comp y
        (Ψ.symm.contMDiff y).contMDiffWithinAt (fun z hz => by simpa [cod'] using hz)
    · intro z hz
      have htarget : cod'.target = hx.codChart.target := by simp [cod']
      rw [htarget] at hz ⊢
      have hcomp := (Ψ.contMDiff (hx.codChart.symm z)).comp_contMDiffWithinAt z
        (contMDiffOn_symm_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas z hz)
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl)) rfl
  refine IsImmersionAtOfComplement.mk_of_charts hx.equiv hx.domChart cod'
    hx.mem_domChart_source (by simpa [cod'] using hx.mem_codChart_source)
    hx.domChart_mem_maximalAtlas hcod'_mem
    (fun y hy => by simpa [cod'] using hx.source_subset_preimage_source hy) ?_
  intro u hu
  have hwritten := hx.writtenInCharts hu
  simpa [cod', OpenPartialHomeomorph.extend] using hwritten

private lemma curve_mem_torusCross (n : ℕ) (u : Circle) :
    ((psiCircle u) ^ n, u) ∈ torusCross := by
  by_cases hre : (0 : ℝ) < (u : ℂ).re
  · exact Or.inr hre
  · have hlt : (u : ℂ).re < 1 / 2 := by linarith
    have hpsi : psiCircle u = 1 := psiCircle_eq_one_of_re_lt_half hlt
    left
    rw [hpsi, one_pow]
    simp

private lemma isSmoothEmbedding_through_torusCross
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    {V : Opens S} (Φ : Diffeomorph TorusModel (𝓡 2) torusCross V ∞)
    {f : Circle → Circle × Circle} (hf : IsSmoothEmbedding (𝓡 1) TorusModel ∞ f)
    (hfU : ∀ u, f u ∈ torusCross) :
    IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ (fun u : Circle => (Φ ⟨f u, hfU u⟩).1) := by
  let g : Circle → S := fun u => (Φ ⟨f u, hfU u⟩).1
  have hEmb : Topology.IsEmbedding g := by
    have h1 : Topology.IsEmbedding (fun u : Circle => (⟨f u, hfU u⟩ : torusCross)) :=
      Topology.IsEmbedding.codRestrict hf.isEmbedding torusCross hfU
    exact (V.isOpenEmbedding'.isEmbedding.comp Φ.toHomeomorph.isEmbedding).comp h1
  refine ⟨?_, hEmb⟩
  rcases hf.isImmersion with ⟨F, hF1, hF2, hF⟩
  refine ⟨F, hF1, hF2, fun x => ?_⟩
  have hx := hF x
  have hneU : Nonempty torusCross := ⟨⟨f x, hfU x⟩⟩
  let hHomeo : Homeomorph (ModelProd E1 E1) Coordinates := e1ProdToCoords.toHomeomorph
  let cod1 : OpenPartialHomeomorph torusCross (ModelProd E1 E1) := hx.codChart.subtypeRestr hneU
  let cod2 : OpenPartialHomeomorph V Coordinates :=
    (Φ.symm.toHomeomorph.toOpenPartialHomeomorph.trans cod1).trans hHomeo.toOpenPartialHomeomorph
  let cod3 : OpenPartialHomeomorph S Coordinates :=
    cod2.lift_openEmbedding V.isOpenEmbedding'
  have hcod1_mem : cod1 ∈ IsManifold.maximalAtlas TorusModel ∞ torusCross := by
    refine cod1.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · intro z hz
      have hz' : z.1 ∈ hx.codChart.source := hz.2
      have hsub : ContMDiff TorusModel TorusModel ∞ (Subtype.val : torusCross → Circle × Circle) :=
        contMDiff_subtype_val
      exact (contMDiffOn_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas z.1 hz').comp z
        (hsub z).contMDiffWithinAt (fun w hw => hw.2)
    · intro y hy
      have hy' : y ∈ hx.codChart.target := hy.1
      have hval : ContMDiffWithinAt TorusModel TorusModel ∞
          (Subtype.val ∘ cod1.symm) cod1.target y := by
        have h1 := contMDiffOn_symm_of_mem_maximalAtlas hx.codChart_mem_maximalAtlas y hy'
        refine (h1.mono (fun w hw => hw.1)).congr_of_eventuallyEq ?_ ?_
        · filter_upwards [nhdsWithin_le_nhds (cod1.open_target.mem_nhds hy)] with w hw
          exact (hx.codChart.subtypeRestr_symm_eqOn hneU hw).symm
        · exact (hx.codChart.subtypeRestr_symm_eqOn hneU hy).symm
      exact (ContMDiffWithinAt.subtypeVal_comp_iff torusCross cod1.symm cod1.target y).mp hval
  have hcod2_mem : cod2 ∈ IsManifold.maximalAtlas (𝓡 2) ∞ V := by
    refine cod2.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · intro v hv
      have hv' : Φ.symm v ∈ cod1.source := by simpa [cod2] using hv
      have hc1 : ContMDiffWithinAt (𝓡 2) TorusModel ∞ (cod1 ∘ Φ.symm) cod2.source v :=
        (contMDiffOn_of_mem_maximalAtlas hcod1_mem (Φ.symm v) hv').comp v
          (Φ.symm.contMDiff v).contMDiffWithinAt (fun w hw => by simpa [cod2] using hw)
      have hcomp : ContMDiffWithinAt (𝓡 2) (𝓡 2) ∞
          (e1ProdToCoordsFun ∘ (cod1 ∘ Φ.symm)) cod2.source v :=
        (contMDiff_e1ProdToCoords (cod1 (Φ.symm v))).comp_contMDiffWithinAt v hc1
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) rfl
    · intro y hy
      have hy' : e1ProdToCoordsSymmFun y ∈ cod1.target := by simpa [cod2, hHomeo, e1ProdToCoordsSymmFun] using hy
      have hc1s : ContMDiffWithinAt (𝓡 2) TorusModel ∞
          (cod1.symm ∘ e1ProdToCoordsSymmFun) cod2.target y :=
        (contMDiffOn_symm_of_mem_maximalAtlas hcod1_mem (e1ProdToCoordsSymmFun y) hy').comp y
          (contMDiff_e1ProdToCoords_symm y).contMDiffWithinAt
          (fun z hz => by simpa [cod2, hHomeo, e1ProdToCoordsSymmFun] using hz)
      have hcomp : ContMDiffWithinAt (𝓡 2) (𝓡 2) ∞
          (Φ ∘ (cod1.symm ∘ e1ProdToCoordsSymmFun)) cod2.target y :=
        (Φ.contMDiff (cod1.symm (e1ProdToCoordsSymmFun y))).comp_contMDiffWithinAt y hc1s
      exact hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl) rfl
  have hcod3_mem : cod3 ∈ IsManifold.maximalAtlas (𝓡 2) ∞ S := by
    refine cod3.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · intro s hs
      have hs' : s ∈ Subtype.val '' cod2.source := by
        simpa [cod3, OpenPartialHomeomorph.lift_openEmbedding_source] using hs
      rcases hs' with ⟨v, hv, rfl⟩
      have hcont : ContMDiffAt (𝓡 2) (𝓡 2) ∞ cod3 v.1 := by
        have hc2 : ContMDiffAt (𝓡 2) (𝓡 2) ∞ cod2 v :=
          (contMDiffOn_of_mem_maximalAtlas hcod2_mem v hv).contMDiffAt
            (cod2.open_source.mem_nhds hv)
        have hcomp : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (fun w : V => cod3 w.1) v := by
          refine hc2.congr_of_eventuallyEq ?_
          filter_upwards [cod2.open_source.mem_nhds hv] with w _
          simp [cod3, OpenPartialHomeomorph.lift_openEmbedding_apply]
        exact (contMDiffAt_subtype_iff (U := V) (f := cod3) (x := v)).mp hcomp
      exact hcont.contMDiffWithinAt
    · intro y hy
      have hy' : y ∈ cod2.target := by
        simpa [cod3, OpenPartialHomeomorph.lift_openEmbedding_target] using hy
      have h1 : ContMDiffWithinAt (𝓡 2) (𝓡 2) ∞ (Subtype.val ∘ cod2.symm) cod2.target y :=
        (contMDiff_subtype_val (cod2.symm y)).comp_contMDiffWithinAt y
          (contMDiffOn_symm_of_mem_maximalAtlas hcod2_mem y hy')
      have htarget : cod3.target = cod2.target :=
        OpenPartialHomeomorph.lift_openEmbedding_target cod2 V.isOpenEmbedding'
      rw [htarget]
      refine h1.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (cod2.open_target.mem_nhds hy')] with z _
        simp [cod3, OpenPartialHomeomorph.lift_openEmbedding_symm]
      · simp [cod3, OpenPartialHomeomorph.lift_openEmbedding_symm]
  have hmaps : ∀ y ∈ hx.domChart.source, g y ∈ cod3.source := by
    intro y hy
    have hfy : f y ∈ hx.codChart.source := hx.source_subset_preimage_source hy
    have hmem2 : Φ ⟨f y, hfU y⟩ ∈ cod2.source := by
      simp only [cod2, OpenPartialHomeomorph.trans_source,
        Homeomorph.toOpenPartialHomeomorph_source, Homeomorph.toOpenPartialHomeomorph_apply,
        Set.mem_inter_iff, Set.mem_univ, Set.mem_preimage, true_and, and_true]
      change Φ.symm (Φ ⟨f y, hfU y⟩) ∈ cod1.source
      rw [Φ.symm_apply_apply]
      exact ⟨trivial, hfy⟩
    rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact ⟨Φ ⟨f y, hfU y⟩, hmem2, rfl⟩
  refine IsImmersionAtOfComplement.mk_of_charts (hx.equiv.trans e1ProdToCoords)
    hx.domChart cod3 hx.mem_domChart_source (hmaps x hx.mem_domChart_source)
    hx.domChart_mem_maximalAtlas hcod3_mem hmaps ?_
  intro u hu
  have hwritten := hx.writtenInCharts hu
  have happly : cod3 (g (hx.domChart.symm u)) =
      e1ProdToCoords (hx.codChart (f (hx.domChart.symm u))) := by
    simp only [g, cod3, OpenPartialHomeomorph.lift_openEmbedding_apply]
    change e1ProdToCoords
      (hx.codChart (Φ.symm (Φ ⟨f (hx.domChart.symm u), hfU (hx.domChart.symm u)⟩)).1) =
      e1ProdToCoords (hx.codChart (f (hx.domChart.symm u)))
    rw [Φ.symm_apply_apply]
  change cod3 (g (hx.domChart.symm u)) = e1ProdToCoords (hx.equiv (u, 0))
  rw [happly]
  exact congrArg e1ProdToCoords hwritten

private lemma exists_winding_of_torusCross_diffeo
    {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace Coordinates S] [IsManifold (𝓡 2) ∞ S]
    (V : Opens S) (Φ : Diffeomorph TorusModel (𝓡 2) torusCross V ∞) :
    ∃ p q : S → Circle,
      ContMDiff (𝓡 2) (𝓡 1) ∞ p ∧
      ContMDiff (𝓡 2) (𝓡 1) ∞ q ∧
      ∀ n : ℕ, ∃ c : Circle → S,
        IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ c ∧
        (∫ θ in Icc 0 (2 * Real.pi),
          let z : ℝ → ℂ := fun t => (p (c (Circle.exp t)) : ℂ)
          @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) = 2 * Real.pi * (n : ℝ) ∧
        (∫ θ in Icc 0 (2 * Real.pi),
          let z : ℝ → ℂ := fun t => (q (c (Circle.exp t)) : ℂ)
          @inner ℝ ℂ _ (Complex.I * z θ) (deriv z θ)) = 2 * Real.pi := by
  let p : S → Circle := fun s =>
    if hs : s ∈ V then psiCircle (Φ.symm ⟨s, hs⟩).1.1 else 1
  let q : S → Circle := fun s =>
    if hs : s ∈ V then psiCircle (Φ.symm ⟨s, hs⟩).1.2 else 1
  have hp : ContMDiff (𝓡 2) (𝓡 1) ∞ p := by
    let K1 : Set (Circle × Circle) := {z | (1 / 2 : ℝ) ≤ (z.1 : ℂ).re}
    have hK1_closed : IsClosed K1 :=
      isClosed_le continuous_const
        (Complex.continuous_re.comp
          ((continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).comp continuous_fst))
    have hK1_compact : IsCompact K1 := hK1_closed.isCompact
    have hK1_sub : K1 ⊆ torusCross := fun z (hz : (1 / 2 : ℝ) ≤ (z.1 : ℂ).re) =>
      Or.inl (by linarith)
    let K1U : Set torusCross := Subtype.val ⁻¹' K1
    have hK1U_compact : IsCompact K1U := by
      have h1 : IsCompact ((Subtype.val : torusCross → Circle × Circle) '' K1U) := by
        have heq : (Subtype.val : torusCross → Circle × Circle) '' K1U = K1 := by
          ext z; simp [K1U]; intro hz; exact hK1_sub hz
        rwa [heq]
      exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr h1
    let K1S : Set S := (fun z : torusCross => (Φ z).1) '' K1U
    have hK1S_closed : IsClosed K1S :=
      (hK1U_compact.image (continuous_subtype_val.comp Φ.continuous)).isClosed
    intro s
    by_cases hs : s ∈ V
    · have hp_on_V : ContMDiffAt (𝓡 2) (𝓡 1) ∞ (fun v : V => p v.1) ⟨s, hs⟩ := by
        have hfun : (fun v : V => p v.1) = fun v : V => psiCircle (Φ.symm v).1.1 := by
          ext v; simp [p, v.2]
        rw [hfun]
        have h1 : ContMDiff (𝓡 2) TorusModel ∞ (fun v : V => (Φ.symm v).1) :=
          contMDiff_subtype_val.comp Φ.symm.contMDiff
        exact ((contMDiff_psiCircle.comp contMDiff_fst).comp h1) ⟨s, hs⟩
      exact (contMDiffAt_subtype_iff (U := V) (f := p) (x := ⟨s, hs⟩)).mp hp_on_V
    · have hsK : s ∈ K1Sᶜ := by
        intro hmem
        rcases hmem with ⟨z, _, rfl⟩
        exact hs (Φ z).2
      refine (contMDiffAt_const (c := (1 : Circle))).congr_of_eventuallyEq ?_
      filter_upwards [hK1S_closed.isOpen_compl.mem_nhds hsK] with y hy
      by_cases hyV : y ∈ V
      · simp only [p, hyV, dite_true]
        have hnotK : Φ.symm ⟨y, hyV⟩ ∉ K1U := by
          intro hmem
          apply hy
          refine ⟨Φ.symm ⟨y, hyV⟩, hmem, ?_⟩
          simp
        have hlt : ((Φ.symm ⟨y, hyV⟩).1.1 : ℂ).re < 1 / 2 := not_le.mp hnotK
        exact psiCircle_eq_one_of_re_lt_half hlt
      · simp [p, hyV]
  have hq : ContMDiff (𝓡 2) (𝓡 1) ∞ q := by
    let K2 : Set (Circle × Circle) := {z | (1 / 2 : ℝ) ≤ (z.2 : ℂ).re}
    have hK2_closed : IsClosed K2 :=
      isClosed_le continuous_const
        (Complex.continuous_re.comp
          ((continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).comp continuous_snd))
    have hK2_compact : IsCompact K2 := hK2_closed.isCompact
    have hK2_sub : K2 ⊆ torusCross := fun z (hz : (1 / 2 : ℝ) ≤ (z.2 : ℂ).re) =>
      Or.inr (by linarith)
    let K2U : Set torusCross := Subtype.val ⁻¹' K2
    have hK2U_compact : IsCompact K2U := by
      have h1 : IsCompact ((Subtype.val : torusCross → Circle × Circle) '' K2U) := by
        have heq : (Subtype.val : torusCross → Circle × Circle) '' K2U = K2 := by
          ext z; simp [K2U]; intro hz; exact hK2_sub hz
        rwa [heq]
      exact (Topology.IsEmbedding.subtypeVal.isCompact_iff).mpr h1
    let K2S : Set S := (fun z : torusCross => (Φ z).1) '' K2U
    have hK2S_closed : IsClosed K2S :=
      (hK2U_compact.image (continuous_subtype_val.comp Φ.continuous)).isClosed
    intro s
    by_cases hs : s ∈ V
    · have hq_on_V : ContMDiffAt (𝓡 2) (𝓡 1) ∞ (fun v : V => q v.1) ⟨s, hs⟩ := by
        have hfun : (fun v : V => q v.1) = fun v : V => psiCircle (Φ.symm v).1.2 := by
          ext v; simp [q, v.2]
        rw [hfun]
        have h1 : ContMDiff (𝓡 2) TorusModel ∞ (fun v : V => (Φ.symm v).1) :=
          contMDiff_subtype_val.comp Φ.symm.contMDiff
        exact ((contMDiff_psiCircle.comp contMDiff_snd).comp h1) ⟨s, hs⟩
      exact (contMDiffAt_subtype_iff (U := V) (f := q) (x := ⟨s, hs⟩)).mp hq_on_V
    · have hsK : s ∈ K2Sᶜ := by
        intro hmem
        rcases hmem with ⟨z, _, rfl⟩
        exact hs (Φ z).2
      refine (contMDiffAt_const (c := (1 : Circle))).congr_of_eventuallyEq ?_
      filter_upwards [hK2S_closed.isOpen_compl.mem_nhds hsK] with y hy
      by_cases hyV : y ∈ V
      · simp only [q, hyV, dite_true]
        have hnotK : Φ.symm ⟨y, hyV⟩ ∉ K2U := by
          intro hmem
          apply hy
          refine ⟨Φ.symm ⟨y, hyV⟩, hmem, ?_⟩
          simp
        have hlt : ((Φ.symm ⟨y, hyV⟩).1.2 : ℂ).re < 1 / 2 := not_le.mp hnotK
        exact psiCircle_eq_one_of_re_lt_half hlt
      · simp [q, hyV]
  refine ⟨p, q, hp, hq, fun n => ?_⟩
  let fn : Circle → Circle × Circle := fun u => ((psiCircle u) ^ n, u)
  have hfn_eq : fn = (shearDiffeo n) ∘ (fun u : Circle => ((1 : Circle), u)) := by
    funext u
    exact Prod.ext (one_mul _).symm rfl
  have hfn_emb : IsSmoothEmbedding (𝓡 1) TorusModel ∞ fn := by
    rw [hfn_eq]
    exact isSmoothEmbedding_diffeo_comp_torus (shearDiffeo n) isSmoothEmbedding_mk_one
  let cn : Circle → S := fun u => (Φ ⟨fn u, curve_mem_torusCross n u⟩).1
  have hcn_emb : IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ cn :=
    isSmoothEmbedding_through_torusCross Φ hfn_emb (curve_mem_torusCross n)
  have hpcn : ∀ u : Circle, p (cn u) = psiCircle ((psiCircle u) ^ n) := by
    intro u
    have hmem : cn u ∈ V := (Φ ⟨fn u, curve_mem_torusCross n u⟩).2
    simp only [p, cn, hmem, dite_true, Subtype.coe_eta]
    rw [Φ.symm_apply_apply]
  have hqcn : ∀ u : Circle, q (cn u) = psiCircle u := by
    intro u
    have hmem : cn u ∈ V := (Φ ⟨fn u, curve_mem_torusCross n u⟩).2
    simp only [q, cn, hmem, dite_true, Subtype.coe_eta]
    rw [Φ.symm_apply_apply]
  refine ⟨cn, hcn_emb, ?_, ?_⟩
  · simp only [hpcn]
    exact setIntegral_winding_p n
  · simp only [hqcn]
    exact setIntegral_winding_q

end Helpers

theorem main : H1 → H2 → H3 → OMA.R_mo_375198_R1_H3_R1.H1 := by
  intro h1 h2 h3 S _ _ _ _ _ _ hOrient hNotSph
  obtain ⟨α, hαEmb, hαConn⟩ := h1 S hOrient hNotSph
  obtain ⟨β, hβEmb, h1eq, huniq, htrans⟩ := h2 S hOrient α hαEmb hαConn
  obtain ⟨V, ⟨Φ⟩⟩ := h3 S hOrient α β hαEmb hβEmb h1eq huniq htrans
  exact exists_winding_of_torusCross_diffeo V Φ

end

end OMA.R_mo_375198_R1_H3_R1_H1_R1
