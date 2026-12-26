import OMAStatements.S_mo_500979
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal

namespace OMA.R_mo_500979_R1

open OMA.S_mo_500979

def H1 : Prop :=
  ∀ ν : Measure (NNReal → ℝ),
    IsProjectiveLimit ν ProbabilityTheory.BrownianReal.projectiveFamily →
    let μ : Measure (Fin 3 → NNReal → ℝ) := Measure.pi (fun _ : Fin 3 ↦ ν)
    MeasurePreserving (fun f i t ↦ 2 * f i (t / 4)) μ μ

def H2 : Prop :=
  ∀ ν : Measure (NNReal → ℝ),
    IsProjectiveLimit ν ProbabilityTheory.BrownianReal.projectiveFamily →
    let μ : Measure (Fin 3 → NNReal → ℝ) := Measure.pi (fun _ : Fin 3 ↦ ν)
    ∀ᵐ f ∂μ, ∀ r : ℕ, ∀ᶠ n : ℕ in atTop, ∀ q : ℚ,
      ¬ ∀ i : Fin 3, |f i ((n : NNReal) + min (Real.toNNReal (q : ℝ)) 1)| ≤ (r : ℝ)

def H3 : Prop :=
  ∀ ν : Measure (NNReal → ℝ),
    IsProjectiveLimit ν ProbabilityTheory.BrownianReal.projectiveFamily →
    let μ : Measure (Fin 3 → NNReal → ℝ) := Measure.pi (fun _ : Fin 3 ↦ ν)
    let S : (Fin 3 → NNReal → ℝ) → (Fin 3 → NNReal → ℝ) := fun f i t ↦ 2 * f i (t / 4)
    MeasurePreserving S μ μ →
    ∀ s : Set (Fin 3 → NNReal → ℝ), MeasurableSet s →
      (∀ᵐ f ∂μ, S f ∈ s ↔ f ∈ s) → μ s = 0 ∨ μ s = 1

def H4 : Prop :=
  ∀ ν : Measure (NNReal → ℝ),
    IsProjectiveLimit ν ProbabilityTheory.BrownianReal.projectiveFamily →
    let μ : Measure (Fin 3 → NNReal → ℝ) := Measure.pi (fun _ : Fin 3 ↦ ν)
    let U (f : Fin 3 → NNReal → ℝ) : Set Space :=
      (closure (range (fun q : ℚ ↦ WithLp.toLp 2 (fun i ↦ f i (Real.toNNReal (q : ℝ))))))ᶜ
    ∃ (good : Set (Fin 3 → NNReal → ℝ)) (tests : ℕ → Set (Fin 3 → NNReal → ℝ)),
      (∀ᵐ f ∂μ, f ∈ good) ∧
      (∀ n, MeasurableSet (tests n)) ∧
      (∀ n, ∀ᵐ f ∂μ, (fun i t ↦ 2 * f i (t / 4)) ∈ tests n ↔ f ∈ tests n) ∧
      ∀ f ∈ good, ∀ g ∈ good,
        (∀ n, f ∈ tests n ↔ g ∈ tests n) → Nonempty (U f ≃ₜ U g)

section

private abbrev Paths := Fin 3 → ℝ≥0 → ℝ

private def encode {Ω : Type*} (B : ℝ≥0 → Ω → Space) (ω : Ω) : Paths :=
  fun i t ↦ B t ω i

private def evalPath (f : Paths) (t : ℝ≥0) : Space :=
  WithLp.toLp 2 (fun i ↦ f i t)

private noncomputable def time (q : ℚ) : ℝ≥0 := Real.toNNReal (q : ℝ)

private def domain (f : Paths) : Set Space :=
  (closure (range (evalPath f ∘ time)))ᶜ

private noncomputable def scale (f : Paths) : Paths := fun i t ↦ 2 * f i (t / 4)

private noncomputable def jointLaw (ν : Measure (ℝ≥0 → ℝ)) : Measure Paths :=
  Measure.pi (fun _ : Fin 3 ↦ ν)

private def BrownianMarginal (ν : Measure (ℝ≥0 → ℝ)) : Prop :=
  IsProjectiveLimit ν ProbabilityTheory.BrownianReal.projectiveFamily

private theorem denseTime : DenseRange time := by
  have hs : Function.Surjective Real.toNNReal := fun x ↦ ⟨x, by simp⟩
  exact hs.denseRange.comp Rat.denseRange_cast continuous_real_toNNReal

theorem aemeasurableBrownianPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal X P) :
    AEMeasurable (fun ω t ↦ X t ω) P := by
  classical
  let sample (q : ℚ) : Ω → ℝ :=
    (h.toIsPreBrownianReal.aemeasurable (time q)).mk (X (time q))
  have hsample (q : ℚ) : Measurable (sample q) :=
    (h.toIsPreBrownianReal.aemeasurable (time q)).measurable_mk
  let valid (ω : Ω) : Prop :=
    Continuous (X · ω) ∧ ∀ q : ℚ, X (time q) ω = sample q ω
  have hvalid : ∀ᵐ ω ∂P, valid ω :=
    h.cont.and (ae_all_iff.mpr fun q ↦
      (h.toIsPreBrownianReal.aemeasurable (time q)).ae_eq_mk)
  let good : Set Ω := (toMeasurable P {ω | ¬ valid ω})ᶜ
  have hgood : MeasurableSet good := (measurableSet_toMeasurable _ _).compl
  have hgood_ae : ∀ᵐ ω ∂P, ω ∈ good := by
    exact compl_mem_ae_iff.mpr (by rw [measure_toMeasurable]; exact ae_iff.mp hvalid)
  have hsub {ω : Ω} (hw : ω ∈ good) : valid ω := by
    by_contra hn
    exact hw (subset_toMeasurable _ _ hn)
  refine ⟨fun ω t ↦ good.indicator (X t) ω, measurable_pi_iff.mpr fun t ↦ ?_, ?_⟩
  · obtain ⟨s, hs, hst⟩ := mem_closure_iff_seq_limit.mp (denseTime t)
    choose q hq using hs
    refine measurable_of_tendsto_metrizable
      (fun n ↦ (hsample (q n)).indicator hgood) (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    by_cases hw : ω ∈ good
    · have hv := hsub hw
      simpa only [indicator_of_mem hw, ← hv.2, hq, Function.comp_def] using
        (hv.1.continuousAt.tendsto.comp hst)
    · simpa only [indicator_of_notMem hw] using tendsto_const_nhds
  · filter_upwards [hgood_ae] with ω hw
    funext t
    exact (indicator_of_mem hw _).symm

theorem measurableEncode {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → Space}
    (h : ∀ i : Fin 3, IsBrownianReal (fun t ω ↦ B t ω i) P) :
    AEMeasurable (encode B) P :=
  aemeasurable_pi_lambda _ fun i ↦ aemeasurableBrownianPath (h i)
private theorem pathDomain {Ω : Type*} {B : ℝ≥0 → Ω → Space} {ω : Ω}
    (hcont : Continuous (fun t ↦ B t ω))
    (hlim : Tendsto (fun t ↦ ‖B t ω‖) atTop atTop) :
    domain (encode B ω) = (range (fun t ↦ B t ω))ᶜ := by
  have hproper : IsProperMap (fun t ↦ B t ω) := by
    refine isProperMap_iff_tendsto_cocompact.mpr ⟨hcont, ?_⟩
    rw [cocompact_eq_atTop]
    exact tendsto_cocompact_of_tendsto_dist_comp_atTop 0 (by simpa using hlim)
  have hclosed : IsClosed (range (fun t ↦ B t ω)) := by
    rw [← image_univ]
    exact hproper.isClosedMap _ isClosed_univ
  change (closure (range ((fun t ↦ B t ω) ∘ time)))ᶜ = _
  congr 1
  rw [range_comp]
  exact (closure_minimal (image_subset_range _ _) hclosed).antisymm
    (hcont.range_subset_closure_image_dense denseTime)

private theorem commonPathLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : NNReal → Ω → Space)
    (hB : ∀ i : Fin 3, IsBrownianReal (fun t ω ↦ B t ω i) P)
    (hind : iIndepFun (fun (i : Fin 3) ω (t : NNReal) ↦ B t ω i) P) :
    ∃ ν : Measure (NNReal → ℝ), BrownianMarginal ν ∧ P.map (encode B) = jointLaw ν := by
  let coordPath (i : Fin 3) (ω : Ω) (t : NNReal) : ℝ := B t ω i
  have hm (i : Fin 3) : AEMeasurable (coordPath i) P :=
    aemeasurableBrownianPath (hB i)
  have hl (i : Fin 3) : BrownianMarginal (P.map (coordPath i)) := by
    intro I
    rw [AEMeasurable.map_map_of_aemeasurable (g := I.restrict) (measurable_pi_lambda _ fun _ ↦
      measurable_pi_apply _).aemeasurable (hm i)]
    exact ((hB i).toIsPreBrownianReal.hasLaw I).map_eq
  refine ⟨P.map (coordPath 0), hl 0, ?_⟩
  change P.map (fun ω i ↦ coordPath i ω) = _
  rw [hind.map_fun_eq_pi_map hm]
  exact congrArg Measure.pi (funext fun i ↦ IsProjectiveLimit.unique (hl i) (hl 0))

private noncomputable def grid (n : ℕ) (q : ℚ) : NNReal :=
  (n : NNReal) + min (time q) 1

private theorem escapeFromGrid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : NNReal → Ω → Space} (hB : ∀ i : Fin 3, IsBrownianReal (fun t ω ↦ B t ω i) P)
    (ht : ∀ᵐ ω ∂P, ∀ r : ℕ, ∀ᶠ n : ℕ in atTop, ∀ q : ℚ,
        ¬ ∀ i : Fin 3, |B (grid n q) ω i| ≤ (r : ℝ)) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ ‖B t ω‖) atTop atTop := by
  filter_upwards [ht, ae_all_iff.mpr fun i ↦ (hB i).cont] with ω hw hc
  apply tendsto_atTop.mpr
  intro R
  obtain ⟨r, hr⟩ := exists_nat_gt R
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hw r)
  filter_upwards [eventually_ge_atTop (N : ℝ≥0)] with t ht
  let n := ⌊t⌋₊
  have hn : N ≤ n := Nat.le_floor ht
  have hs (q : ℚ) : ¬ ∀ i : Fin 3, |B (grid n q) ω i| ≤ (r : ℝ) := hN n hn q
  let free : Set ℝ≥0 := (⋂ i : Fin 3, {u | |B u ω i| < (r : ℝ)})ᶜ
  have hclosed : IsClosed free :=
    (isOpen_iInter_of_finite fun i ↦ isOpen_lt (hc i).abs continuous_const).isClosed_compl
  have hsubset : range (grid n) ⊆ free := by
    rintro _ ⟨q, rfl⟩ hh
    apply hs q
    intro i
    exact (mem_iInter.mp hh i).le
  have hmajor : t ∈ closure (range (grid n)) := by
    let c (u : ℝ≥0) := (n : ℝ≥0) + min u 1
    change t ∈ closure (range (c ∘ time))
    rw [range_comp]
    have hcc : Continuous c := continuous_const.add (continuous_id.min continuous_const)
    apply hcc.range_subset_closure_image_dense denseTime
    refine ⟨t - n, ?_⟩
    have htn : (n : ℝ≥0) ≤ t := Nat.floor_le zero_le
    have hbound : t - (n : ℝ≥0) ≤ 1 := tsub_le_iff_right.mpr
      (by simpa [add_comm] using (Nat.lt_floor_add_one t).le)
    exact (congrArg ((n : ℝ≥0) + ·) (min_eq_left hbound)).trans (add_tsub_cancel_of_le htn)
  have hfree := closure_minimal hsubset hclosed hmajor
  by_contra! hsmall
  apply hfree
  refine mem_iInter.mpr fun i ↦ ?_
  have hcoord : |B t ω i| ≤ ‖B t ω‖ := by simpa using PiLp.norm_apply_le (B t ω) i
  exact hcoord.trans_lt (hsmall.trans hr)

private theorem homogeneousDomain {ν : Measure (ℝ≥0 → ℝ)} (hν : BrownianMarginal ν)
    (h1 : H1) (h3 : H3) (h4 : H4) :
    ∃ f : Paths, ∀ᵐ g ∂jointLaw ν, Nonempty (domain f ≃ₜ domain g) := by
  let : IsProbabilityMeasure ν := IsProjectiveLimit.isProbabilityMeasure hν
  have : IsProbabilityMeasure (jointLaw ν) := by
    unfold jointLaw
    infer_instance
  obtain ⟨good, tests, hgood, hmeas, hinv, hsep⟩ := h4 ν hν
  have hall : ∀ᵐ f ∂jointLaw ν, f ∈ good ∧
      ∀ n, f ∈ tests n ↔ jointLaw ν (tests n) = 1 := by
    refine hgood.and (ae_all_iff.mpr fun n ↦ ?_)
    rcases h3 ν hν (h1 ν hν) (tests n) (hmeas n) (hinv n) with hzero | hone
    · have hn : ∀ᵐ f ∂jointLaw ν, f ∉ tests n := by
        exact compl_mem_ae_iff.mpr hzero
      filter_upwards [hn] with f hf
      simp [hf, jointLaw, hzero]
    · have hn : ∀ᵐ f ∂jointLaw ν, f ∈ tests n :=
        (mem_ae_iff_prob_eq_one (hmeas n)).mpr hone
      filter_upwards [hn] with f hf
      simp [hf, jointLaw, hone]
  obtain ⟨f, hf, hfp⟩ := hall.exists
  exact ⟨f, hall.mono fun g ⟨hg, hgp⟩ ↦ hsep f hf g hg fun n ↦ (hfp n).trans (hgp n).symm⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_500979.main := by
  intro h1 h2 h3 h4
  classical
  by_cases hex : ∃ ν : Measure (ℝ≥0 → ℝ), BrownianMarginal ν
  · obtain ⟨ν, hν⟩ := hex
    obtain ⟨f, hf⟩ := homogeneousDomain hν h1 h3 h4
    refine ⟨domain f, isClosed_closure.isOpen_compl, ?_⟩
    intro Ω _ P _ B hB hind
    obtain ⟨ν', hν', hmap⟩ := commonPathLaw P B hB hind
    have hsafe := h2 ν' hν'
    change ∀ᵐ f ∂jointLaw ν', ∀ r : ℕ, ∀ᶠ n : ℕ in atTop, ∀ q : ℚ,
      ¬ ∀ i : Fin 3, |f i (grid n q)| ≤ (r : ℝ) at hsafe
    rw [← hmap] at hsafe
    have hescape := escapeFromGrid hB (ae_of_ae_map (measurableEncode hB) hsafe)
    rw [IsProjectiveLimit.unique hν' hν] at hmap
    rw [← hmap] at hf
    have hcf : ∀ᵐ ω ∂P, Continuous (fun t ↦ B t ω) := by
      filter_upwards [ae_all_iff.mpr fun i ↦ (hB i).cont] with ω hc
      exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi hc)
    filter_upwards [ae_of_ae_map (measurableEncode hB) hf, hcf, hescape]
      with ω hω hc ht
    rw [pathDomain hc ht] at hω
    exact hω
  · refine ⟨∅, isOpen_empty, ?_⟩
    intro Ω _ P _ B hB hind
    obtain ⟨ν, hν, _⟩ := commonPathLaw P B hB hind
    exact (hex ⟨ν, hν⟩).elim

end

end OMA.R_mo_500979_R1
