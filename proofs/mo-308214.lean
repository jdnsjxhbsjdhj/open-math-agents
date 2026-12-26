import OMAStatements.S_mo_308214
import Mathlib

namespace OMA_Helpers
open scoped Manifold ContDiff Topology
open OMA.S_mo_308214

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

noncomputable def ev (y : M) : Fn I M →ₐ[ℝ] ℝ where
  toFun f := f y
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem exists_point [CompactSpace M] (φ : Fn I M →ₐ[ℝ] ℝ) : ∃ x : M, ∀ f, φ f = f x := by
  by_contra hcon
  push Not at hcon
  choose f hf using hcon
  let g : M → Fn I M := fun x => (f x - algebraMap ℝ (Fn I M) (φ (f x))) ^ 2
  have hg : ∀ x y, ev y (g x) = ((f x) y - φ (f x)) ^ 2 := by
    intro x y
    simp only [g, map_pow, map_sub, AlgHom.commutes]
    rfl
  have hφ : ∀ x, φ (g x) = 0 := by
    intro x
    simp [g, map_pow, map_sub, AlgHom.commutes]
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y : M | (f x) y ≠ φ (f x)})
    (fun x _ => (isOpen_ne_fun (f x).contMDiff.continuous continuous_const).mem_nhds (hf x).symm)
  have hpos : ∀ y, (∑ x ∈ t, g x : Fn I M) y ≠ 0 := by
    intro y
    have h1 : (∑ x ∈ t, g x : Fn I M) y = ∑ x ∈ t, ((f x) y - φ (f x)) ^ 2 := by
      change ev y _ = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun x _ => hg x y
    rw [h1]
    have hy := ht (Set.mem_univ y)
    simp only [Set.mem_iUnion] at hy
    obtain ⟨x, hx, hxy⟩ := hy
    apply ne_of_gt
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨x, hx, by
      have := sub_ne_zero.2 hxy
      positivity⟩
  let G : Fn I M := ⟨fun y => ((∑ x ∈ t, g x : Fn I M) y)⁻¹,
    (∑ x ∈ t, g x : Fn I M).contMDiff.inv₀ hpos⟩
  have hG : (∑ x ∈ t, g x : Fn I M) * G = 1 := by
    apply ContMDiffMap.ext
    intro y
    exact mul_inv_cancel₀ (hpos y)
  have h2 := congrArg φ hG
  rw [map_mul, map_sum, Finset.sum_eq_zero (fun x _ => hφ x), zero_mul, map_one] at h2
  exact zero_ne_one h2

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

theorem sep {x y : M} (h : ∀ f : Fn I M, f x = f y) : x = y := by
  by_contra hne
  obtain ⟨f, hf, -⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) (c := x)
    Filter.univ_mem).mem_iff.1 (isOpen_ne.mem_nhds hne : {z | z ≠ y} ∈ 𝓝 x) |>.imp
      fun f hf => And.intro hf.2 trivial
  have h1 : f x = f y := h ⟨f, f.contMDiff⟩
  rw [f.eq_one] at h1
  exact hf (show f y ≠ 0 by rw [← h1]; exact one_ne_zero) rfl

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} {N : Type} [TopologicalSpace N] [ChartedSpace H' N]

theorem smooth_of (F : N → M) (h : ∀ f : Fn I M, ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun n => f (F n))) :
    ContMDiff J I ∞ F := by
  intro n
  have hc : ContinuousAt F n := by
    intro U hU
    obtain ⟨f, -, hf⟩ := (SmoothBumpFunction.nhds_basis_support (I := I) (c := F n)
      Filter.univ_mem).mem_iff.1 hU
    have h1 : ContinuousAt (fun z => f (F z)) n :=
      (h ⟨f, f.contMDiff⟩).continuous.continuousAt
    have h0 : f (F n) ≠ 0 := by
      rw [f.eq_one]; exact one_ne_zero
    have h2 : ∀ᶠ z in 𝓝 n, f (F z) ≠ 0 := h1.eventually_ne h0
    exact h2.mono fun z hz => hf hz
  rw [contMDiffAt_iff_target]
  refine ⟨hc, ?_⟩
  obtain ⟨f⟩ : Nonempty (SmoothBumpFunction I (F n)) := inferInstance
  have hs : ContMDiff I 𝓘(ℝ, E) ∞ (fun x => f x • extChartAt I (F n) x) :=
    f.contMDiff_smul contMDiffOn_extChartAt
  let e : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have h3 : ContMDiff J 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ) ∞
      (fun m => e (f (F m) • extChartAt I (F n) (F m))) := by
    rw [contMDiff_pi_space]
    intro i
    have h4 : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => e (f x • extChartAt I (F n) x) i) :=
      (contMDiff_pi_space.1 (e.contDiff.contMDiff.comp hs)) i
    exact h ⟨_, h4⟩
  have h5 : ContMDiff J 𝓘(ℝ, E) ∞ (fun m => f (F m) • extChartAt I (F n) (F m)) := by
    have := (e.symm.contDiff (n := ∞)).contMDiff.comp h3
    simpa [Function.comp_def] using this
  refine (h5 n).congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually f.eventuallyEq_one] with m hm
  simp only [Function.comp_apply]
  rw [hm]
  simp

theorem bij [CompactSpace M] :
    Function.Bijective (pullback : ContMDiffMap J I N M ∞ → (Fn I M →ₐ[ℝ] Fn J N)) := by
  constructor
  · intro F G hFG
    apply ContMDiffMap.ext
    intro n
    apply sep (I := I)
    intro f
    exact congrArg (fun k : Fn J N => k n) (DFunLike.congr_fun hFG f)
  · intro ψ
    choose F hF using fun n : N => exists_point ((ev n).comp ψ)
    have hF' : ∀ n (f : Fn I M), (ψ f) n = f (F n) := hF
    refine ⟨⟨F, smooth_of F fun f => ?_⟩, ?_⟩
    · have := (ψ f).contMDiff
      exact this.congr fun n => (hF' n f).symm
    · apply AlgHom.ext
      intro f
      apply ContMDiffMap.ext
      intro n
      exact (hF' n f).symm
end
end OMA_Helpers

open scoped Manifold ContDiff in
open OMA.S_mo_308214 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_308214.main := by
  intro E _ _ _ H _ I M _ _ _ _ _
  refine ⟨fun φ => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := exists_point φ
    exact ⟨x, hx, fun y hy => sep (I := I) fun f => (hy f).symm.trans (hx f)⟩
  intro E' _ _ H' _ J N _ _
  refine ⟨bij, ?_⟩
  intro _ _ _ _
  constructor
  · rintro ⟨D⟩
    let F : ContMDiffMap J I N M ∞ := ⟨D.symm, D.symm.contMDiff⟩
    let G : ContMDiffMap I J M N ∞ := ⟨D, D.contMDiff⟩
    refine ⟨AlgEquiv.ofAlgHom (pullback F) (pullback G) ?_ ?_⟩
    · apply AlgHom.ext
      intro f
      apply ContMDiffMap.ext
      intro n
      exact congrArg f (D.apply_symm_apply n)
    · apply AlgHom.ext
      intro f
      apply ContMDiffMap.ext
      intro n
      exact congrArg f (D.symm_apply_apply n)
  · rintro ⟨ψ⟩
    obtain ⟨F, hF⟩ := (bij (I := I) (J := J) (M := M) (N := N)).2 ψ.toAlgHom
    obtain ⟨G, hG⟩ := (bij (I := J) (J := I) (M := N) (N := M)).2 ψ.symm.toAlgHom
    have hF' : ∀ f n, f (F n) = (ψ f) n := fun f n =>
      congrArg (fun k : Fn J N => k n) (DFunLike.congr_fun hF f)
    have hG' : ∀ f m, f (G m) = (ψ.symm f) m := fun f m =>
      congrArg (fun k : Fn I M => k m) (DFunLike.congr_fun hG f)
    refine ⟨⟨⟨G, F, fun m => ?_, fun n => ?_⟩, G.contMDiff, F.contMDiff⟩⟩
    · apply sep (I := I)
      intro f
      rw [hF', hG', ψ.symm_apply_apply]
    · apply sep (I := J)
      intro f
      rw [hG', hF', ψ.apply_symm_apply]
