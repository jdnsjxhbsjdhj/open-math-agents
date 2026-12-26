import OMAStatements.S_mo_154766
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.LinearAlgebra.Matrix.Trace

-- Problem: Rigidity vs Super-rigidity of representations (of Kähler/surface groups)
-- Upstream: formal-conjectures statements/mo-154766.lean:0 (declaration OMA.S_mo_154766.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/154766 (Marco Spinaci)
-- Counterexample to (3) implying (1), with a nontrivial elliptic action.

open scoped MatrixGroups UpperHalfPlane Topology
open OMA.S_mo_154766 MeasureTheory Filter
namespace OMA.P_mo_154766

private noncomputable def turn (t : ℝ) : SL(2, ℝ) :=
  ⟨!![t, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

private theorem varying : ¬Rigid (turn 0, 1) := by
  intro h
  have hc : Continuous turn := by
    refine Continuous.subtype_mk ?_ _
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  have ht : Tendsto (fun t => (turn t, (1 : SL(2, ℝ)))) (𝓝[>] (0:ℝ)) (𝓝 (turn 0, 1)) :=
    (hc.prodMk continuous_const).continuousWithinAt
  obtain ⟨t, hpos, ht'⟩ := (eventually_mem_nhdsWithin.and (ht.eventually h)).exists
  obtain ⟨g, hg, _⟩ := ht' (Commute.one_right _)
  have he : Matrix.trace (turn t).val = Matrix.trace (turn 0).val := by
    change turn t = g * turn 0 * g⁻¹ at hg
    rw [hg]
    change Matrix.trace ((g * turn 0).val * (g⁻¹).val) = _
    rw [Matrix.trace_mul_comm]
    change Matrix.trace (g⁻¹ * (g * turn 0)).val = _
    rw [inv_mul_cancel_left]
  have hz : t = 0 := by simpa [turn, Matrix.trace_fin_two] using he
  exact (ne_of_gt (show 0 < t from hpos)) hz

private theorem mob (z : ℍ) : ((turn 0 • z : ℍ) : ℂ) = -1 / (z : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [turn]

private theorem fixes (z : ℍ) : turn 0 • z = z ↔ z = UpperHalfPlane.I := by
  rw [UpperHalfPlane.ext_iff, mob, div_eq_iff z.ne_zero, ← pow_two, ← Complex.I_sq,
      sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · rintro (h|h)
    · exact UpperHalfPlane.ext h.symm
    · have hp : 0 < (z : ℂ).im := z.im_pos
      have hh := congrArg Complex.im h
      simp only [Complex.I_im, Complex.neg_im] at hh
      linarith
  · rintro rfl
    exact .inl rfl

private theorem per (f : ℂ → ℍ) (h : Equivariant (turn 0, 1) f) : Periods f := by
  intro z
  constructor
  · rw [show z+2 = z+1+1 by ring, (h _).1, (h z).1]
    apply UpperHalfPlane.ext
    change ((turn 0 • turn 0 • f z : ℍ) : ℂ) = _
    rw [mob, mob]
    field_simp [(f z).ne_zero]
  · rw [show z+2*Complex.I = z+Complex.I+Complex.I by ring, (h _).2, (h z).2]
    simp

private theorem pair_cont {u : ℂ → ℝ} (h : ContDiff ℝ 1 u) :
    Continuous (gradPair u u) := by
  have h' := h.continuous_fderiv (by simp)
  have h1 := h'.clm_apply (continuous_const (y := (1:ℂ)))
  have hi := h'.clm_apply (continuous_const (y := Complex.I))
  exact (h1.mul h1).add (hi.mul hi)

private theorem pair_zero {u : ℂ → ℝ} {z : ℂ} (h : gradPair u u z = 0) :
    fderiv ℝ u z = 0 := by
  unfold gradPair at h
  have hr : fderiv ℝ u z 1 = 0 := by nlinarith [sq_nonneg (fderiv ℝ u z Complex.I)]
  have hi : fderiv ℝ u z Complex.I = 0 := by nlinarith [sq_nonneg (fderiv ℝ u z 1)]
  ext w
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    simpa [Complex.real_smul] using (Complex.re_add_im w).symm
  rw [hw, map_add, map_smul, map_smul, hr, hi]
  simp

-- Crux: vary only the height, by a constant. On the compact cover this
-- is a legitimate test. It gives the integral of a nonnegative function.
private theorem flat (f : ℂ → ℍ) (h : Harmonic f) : ∀ z, f z = f 0 := by
  let u := fun z => (f z).re
  let v := fun z => (f z).im
  let e := fun w => (gradPair u u w + gradPair v v w) / (v w)^3
  obtain ⟨hu, hv, he⟩ := h
  have hp (w : ℂ) : 0 < v w := (f w).im_pos
  have hc : Continuous e :=
    ((pair_cont hu).add (pair_cont hv)).div (hv.continuous.pow 3)
      (fun z => pow_ne_zero _ (hp z).ne')
  have hn (w : ℂ) : 0 ≤ e w := by
    unfold e gradPair
    apply div_nonneg _ (pow_nonneg (hp w).le _)
    simp only [← sq]
    positivity
  have hz (z : ℂ) : e z = 0 := by
    have H := he (fun _ => 0) (fun _ => 1) contDiff_const contDiff_const
      (fun _ => ⟨rfl,rfl⟩) (fun _ => ⟨rfl,rfl⟩) z
    have hi : ∫ w in square z, e w = 0 := by
      simpa [e, u, v, gradPair, integral_neg] using H
    have ho : IsOpen (square z) :=
      (isOpen_lt (by fun_prop : Continuous fun w => |(w-z).re|) continuous_const).inter
        (isOpen_lt (by fun_prop : Continuous fun w => |(w-z).im|) continuous_const)
    have hsub : square z ⊆ Metric.closedBall z 2 := by
      intro w hw
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith [hw.1,hw.2])
    have Hint : IntegrableOn e (square z) :=
      (hc.continuousOn.integrableOn_compact (isCompact_closedBall z 2)).mono_set hsub
    have hae := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hn) Hint).mp hi
    exact Measure.eqOn_open_of_ae_eq hae ho hc.continuousOn continuous_const.continuousOn
      (show z ∈ square z by simp [square])
  have hd (z : ℂ) : fderiv ℝ u z = 0 ∧ fderiv ℝ v z = 0 := by
    have ht : gradPair u u z + gradPair v v z = 0 :=
      (div_eq_zero_iff.mp (hz z)).resolve_right (pow_ne_zero _ (hp z).ne')
    have pos (g : ℂ → ℝ) : 0 ≤ gradPair g g z := by
      unfold gradPair
      simp only [← sq]
      positivity
    exact ⟨pair_zero (by linarith [pos u,pos v]), pair_zero (by linarith [pos u,pos v])⟩
  intro z
  exact UpperHalfPlane.ext_re_im
    (is_const_of_fderiv_eq_zero hu.differentiable_one (fun w => (hd w).1) z 0)
    (is_const_of_fderiv_eq_zero hv.differentiable_one (fun w => (hd w).2) z 0)

end OMA.P_mo_154766

open OMA.P_mo_154766 in
theorem OMA.solution : type_of% @OMA.S_mo_154766.main := by
  refine ⟨(turn 0,1), Commute.one_right _, ?_, varying, per, (fun _ => UpperHalfPlane.I),
    ?_, ?_, differentiable_const _, ?_⟩
  · let w : ℍ := ⟨1 + Complex.I, by simp⟩
    refine ⟨w, fun hw => ?_⟩
    have h := congrArg UpperHalfPlane.re ((fixes w).mp hw)
    norm_num [w,UpperHalfPlane.re] at h
  · intro z
    exact ⟨((fixes _).mpr rfl).symm, (one_smul _ _).symm⟩
  · refine ⟨contDiff_const, contDiff_const, ?_⟩
    intro a b _ _ _ _ z
    simp [gradPair]
  · intro g hg hg'
    have h : turn 0 • g 0 = g 0 := ((hg 0).1).symm.trans (flat _ hg' _)
    exact funext fun z => (flat _ hg' z).trans ((fixes _).mp h)
