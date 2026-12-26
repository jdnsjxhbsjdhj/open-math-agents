import OMAStatements.S_mo_297180
import Mathlib

open OMA.S_mo_297180 Complex Topology InnerProductSpace ComplexConjugate

namespace OMA_Helpers

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma conf {f : ℂ → E} {z : ℂ} (h : DifferentiableAt ℂ f z) : IsConformalAt f z := by
  have hc : IsComplexPoint f z := (differentiableAt_complex_iff_differentiableAt_real.mp h).2
  unfold IsComplexPoint at hc
  simp [IsConformalAt, hc, norm_smul, metric, inner_self_eq_norm_sq_to_K,
    pow_two]

lemma bounds (x y : E) :
    kahlerForm x y ≤ (‖x‖^2 + ‖y‖^2)/2 ∧
    (kahlerForm x y = (‖x‖^2 + ‖y‖^2)/2 ↔ y = I • x) ∧
    -((‖x‖^2 + ‖y‖^2)/2) ≤ kahlerForm x y ∧
    (kahlerForm x y = -((‖x‖^2 + ‖y‖^2)/2) ↔ y = -(I • x)) := by
  have h := norm_sub_sq (𝕜 := ℂ) (I • x) y
  have k := norm_add_sq (𝕜 := ℂ) (I • x) y
  rw [norm_smul, norm_I, one_mul] at h k
  unfold kahlerForm metric
  simp only [RCLike.re_to_complex] at h k
  refine ⟨by linarith [sq_nonneg ‖I • x - y‖], ?_, by linarith [sq_nonneg ‖I • x + y‖], ?_⟩
  · rw [eq_comm (a := y), ← sub_eq_zero (b := y), ← norm_eq_zero, ← sq_eq_zero_iff]
    constructor <;> intro <;> linarith
  · rw [← add_eq_zero_iff_eq_neg (a := y), add_comm y, ← norm_eq_zero, ← sq_eq_zero_iff]
    constructor <;> intro <;> linarith

lemma propagate {f : ℂ → E} {U : Set ℂ} (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : HarmonicOnNhd f U) {p : ℂ} (hp : p ∈ U)
    (ha : ∃ᶠ z in 𝓝[≠] p, IsComplexPoint f z) : DifferentiableOn ℂ f U := by
  have hd := fun z hz => (hf z hz).1.differentiableAt two_ne_zero
  intro z hz
  refine (differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hd z hz, ?_⟩).differentiableWithinAt
  change dY f z = I • dX f z
  suffices hh : ∀ L : E →L[ℂ] ℂ, L (dY f z) = L (I • dX f z) by
    let v := dY f z - I • dX f z
    have hv : inner ℂ v v = 0 := by
      change innerSL ℂ v (dY f z - I • dX f z) = 0
      rw [map_sub, hh, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hv)
  intro L
  let D := fun (l : E →L[ℝ] ℝ) (w : ℂ) => (l (dX f w) : ℂ) - I * l (dY f w)
  have an (l : E →L[ℝ] ℝ) : AnalyticOnNhd ℂ (D l) U := by
    intro w hw
    apply (_root_.HarmonicAt.analyticAt_complex_partial ((hf w hw).comp_CLM l)).congr
    filter_upwards [ho.mem_nhds hw] with t ht
    simp [D, dX, dY, fderiv_comp t l.differentiableAt (hd t ht)]
  let A := reCLM.comp (L.restrictScalars ℝ)
  let B := imCLM.comp (L.restrictScalars ℝ)
  have he (w : ℂ) : D A w = I * D B w ↔ L (dY f w) = L (I • dX f w) := by
    simp [D, A, B, Complex.ext_iff]
    constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  apply (he z).mp
  apply (an A).eqOn_of_preconnected_of_frequently_eq
    (g := fun w => I * D B w) (fun w hw => analyticAt_const.mul (an B w hw)) hc hp _ hz
  exact ha.mono fun w hw => (he w).mpr (congrArg L hw)

lemma dichotomy (f : ℂ → ℂ) (U : Set ℂ) (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : ContDiffOn ℝ 1 f U) (hi : ∀ z ∈ U, IsConformalAt f z ∧ dX f z ≠ 0) :
    DifferentiableOn ℂ f U ∨ DifferentiableOn ℂ (fun z => conj (f z)) U := by
  let r := fun z => dY f z / dX f z
  have hd := fun z hz => hf.contDiffAt (ho.mem_nhds (x := z) hz)
  have hr : ContinuousOn r U := by
    intro z hz
    have h := (hd z hz).continuousAt_fderiv one_ne_zero
    exact ((h.clm_apply continuousAt_const).div (h.clm_apply continuousAt_const)
      (hi z hz).2).continuousWithinAt
  have vals (z) (hz : z ∈ U) : r z = I ∨ r z = -I := by
    obtain ⟨⟨hn, he⟩, hx⟩ := hi z hz
    have h0 : (r z).re = 0 := by
      simp [metric, RCLike.inner_apply] at he
      simp only [r, div_re, ← add_div, he, zero_div]
    have h1 : ‖r z‖ = 1 := by unfold r; rw [norm_div, ← hn, div_self (norm_ne_zero_iff.mpr hx)]
    have h2 := Complex.sq_norm (r z)
    rw [h1, normSq_apply, h0] at h2
    have h3 : ((r z).im - 1) * ((r z).im + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h3 with h|h
    · left
      exact Complex.ext (by simpa using h0) (by simp; linarith)
    · right
      exact Complex.ext (by simpa using h0) (by simp; linarith)
  by_cases h : ∀ z ∈ U, r z = I
  · left
    intro z hz
    exact (differentiableAt_complex_iff_differentiableAt_real.mpr
      ⟨(hd z hz).differentiableAt one_ne_zero, (div_eq_iff (hi z hz).2).mp (h z hz)⟩).differentiableWithinAt
  right
  push Not at h
  obtain ⟨a, ha, hn⟩ := h
  intro z hz
  have hm : r z = -I := by
    refine (vals z hz).resolve_left fun he => ?_
    obtain ⟨w, hw, hw'⟩ := hc.intermediate_value ha hz (f := fun t => (r t).im)
      (continuous_im.comp_continuousOn hr) (show (0 : ℝ) ∈ Set.Icc (r a).im (r z).im by
        simp [(vals a ha).resolve_left hn, he])
    rcases vals w hw with hw|hw <;> simp [hw] at hw'
  have hy : dY f z = -I * dX f z := (div_eq_iff (hi z hz).2).mp hm
  have df := (hd z hz).differentiableAt one_ne_zero
  change DifferentiableWithinAt ℂ (conjCLE ∘ f) U z
  refine (differentiableAt_complex_iff_differentiableAt_real.mpr
    ⟨conjCLE.differentiableAt.comp z df, ?_⟩).differentiableWithinAt
  unfold dY dX at hy
  rw [fderiv_comp z conjCLE.differentiableAt df, conjCLE.fderiv]
  simp [hy]

lemma exampleMap : HarmonicOnNhd zzbar Set.univ ∧
    ∀ z : ℂ, IsConformalAt zzbar z ∧ dX zzbar z ≠ 0 ∧
      ¬ IsComplexPoint zzbar z ∧ ¬ IsAntiComplexPoint zzbar z := by
  let L : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℂ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![ContinuousLinearMap.id ℝ ℂ, conjCLE.toContinuousLinearMap])
  have he : zzbar = ⇑L := by
    funext z
    ext i
    fin_cases i <;> rfl
  constructor
  · rw [he]
    exact fun z _ => (analyticAt_id.harmonicAt.comp_CLM L)
  intro z
  have hd : fderiv ℝ zzbar z = L := by rw [he, L.fderiv]
  have hx : dX zzbar z = zzbar 1 := by rw [dX, hd, he]
  have hy : dY zzbar z = zzbar I := by rw [dY, hd, he]
  unfold IsConformalAt IsComplexPoint IsAntiComplexPoint
  rw [hx, hy]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, zzbar]
  · simp [metric, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, zzbar]
  · intro h
    simpa [zzbar] using congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h
  · intro h
    have hh := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => (v 1).im) h
    norm_num [zzbar] at hh
  · intro h
    have hh := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => (v 0).im) h
    norm_num [zzbar] at hh

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_297180.main := by
  refine ⟨?_, ?_, ?_, dichotomy, exampleMap⟩
  · intro E _ _ _ f U ho hf
    exact ⟨fun z hz => (hf.analyticOnNhd ho z hz).harmonicAt,
      fun z hz => conf (hf.differentiableAt (ho.mem_nhds hz))⟩
  · intro E _ _ f z
    exact bounds (dX f z) (dY f z)
  · intro E _ _ f U ho hc hf
    constructor
    · rintro ⟨p, hp, ha⟩
      exact propagate ho hc hf hp ha
    · rintro ⟨V, hv, ⟨p, hp⟩, hs, hd⟩
      apply propagate ho hc hf (hs hp)
      apply Filter.Eventually.frequently
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hv.mem_nhds hp)] with z hz
      exact (differentiableAt_complex_iff_differentiableAt_real.mp
        (hd.differentiableAt (hv.mem_nhds hz))).2
