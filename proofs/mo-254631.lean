import OMAStatements.S_mo_254631
import Mathlib

namespace OMA.P_mo_254631

private lemma isProperMap_of_open_cover {Y : Type v} {Z : Type w}
    [TopologicalSpace Y] [TopologicalSpace Z] (g : Y → Z) (hcont : Continuous g)
    {ι : Type u} (U : ι → Set Z) (hopen : ∀ i, IsOpen (U i))
    (hcov : (⋃ i, U i) = Set.univ)
    (hprop : ∀ i, IsProperMap ((U i).restrictPreimage g)) :
    IsProperMap g := by
  rw [isProperMap_iff_ultrafilter]
  refine ⟨hcont, ?_⟩
  intro ℱ z hz
  have hmemZ : z ∈ ⋃ i, U i := by rw [hcov]; trivial
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmemZ
  have hmem_map : U i ∈ Filter.map g ℱ := hz ((hopen i).mem_nhds hi)
  have hmem_pre : g ⁻¹' U i ∈ ℱ := Filter.mem_map.mp hmem_map
  have hbot : (Filter.comap (Subtype.val : g ⁻¹' U i → Y) ℱ).NeBot := by
    rw [Filter.comap_neBot_iff]
    intro s hs
    have h1 : g ⁻¹' U i ∩ s ∈ ℱ := Filter.inter_mem hmem_pre hs
    obtain ⟨y, hyU, hys⟩ := Filter.nonempty_of_mem h1
    exact ⟨⟨y, hyU⟩, hys⟩
  let 𝒢 : Ultrafilter (g ⁻¹' U i) :=
    Ultrafilter.of (Filter.comap (Subtype.val : g ⁻¹' U i → Y) ℱ)
  have h𝒢_map : Ultrafilter.map (Subtype.val : g ⁻¹' U i → Y) 𝒢 = ℱ := by
    have hle : (Ultrafilter.map (Subtype.val : g ⁻¹' U i → Y) 𝒢 : Filter Y) ≤ (ℱ : Filter Y) :=
      (Filter.map_mono (Ultrafilter.of_le _)).trans Filter.map_comap_le
    exact Ultrafilter.ext fun s =>
      ⟨fun hs => by
        by_contra hns
        have hsc : sᶜ ∈ (ℱ : Filter Y) := ℱ.compl_mem_iff_notMem.mpr hns
        have hsc' : sᶜ ∈ (Ultrafilter.map (Subtype.val : g ⁻¹' U i → Y) 𝒢 : Filter Y) := hle hsc
        exact Filter.empty_notMem (Ultrafilter.map (Subtype.val : g ⁻¹' U i → Y) 𝒢 : Filter Y)
          (by simpa [Set.inter_compl_self] using Filter.inter_mem hs hsc'),
       fun hs => hle hs⟩
  have h𝒢_tend : Filter.Tendsto ((U i).restrictPreimage g) (𝒢 : Filter (g ⁻¹' U i)) (nhds ⟨z, hi⟩) := by
    rw [nhds_subtype_eq_comap, Filter.tendsto_comap_iff]
    have hcomp : (Subtype.val : U i → Z) ∘ (U i).restrictPreimage g = g ∘ (Subtype.val : g ⁻¹' U i → Y) := rfl
    rw [hcomp]
    calc Filter.map (g ∘ Subtype.val) (𝒢 : Filter (g ⁻¹' U i))
        = Filter.map g (Filter.map Subtype.val (𝒢 : Filter (g ⁻¹' U i))) :=
          (Filter.map_map).symm
      _ = Filter.map g (ℱ : Filter Y) := by
          rw [show Filter.map Subtype.val (𝒢 : Filter (g ⁻¹' U i)) = (ℱ : Filter Y) from
            congrArg Ultrafilter.toFilter h𝒢_map]
      _ ≤ nhds z := hz
  have hcomp_prop := (isProperMap_iff_ultrafilter.mp (hprop i)).2 h𝒢_tend
  obtain ⟨y₀, hy₀_eq, hy₀_tend⟩ := hcomp_prop
  refine ⟨y₀.1, congrArg Subtype.val hy₀_eq, ?_⟩
  rw [← h𝒢_map]
  exact (continuous_subtype_val.continuousAt.tendsto.comp hy₀_tend)

private lemma relCompact_pullback_and_inter {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y) (hf : Continuous f)
    (U U' : Set Y) (V V' : Set X)
    (hU : closure U ⊆ interior U') (hV : closure V ⊆ interior V') :
    closure (f ⁻¹' U) ⊆ interior (f ⁻¹' U') ∧
    closure (f ⁻¹' U ∩ V) ⊆ interior (f ⁻¹' U' ∩ V') := by
  have h1 : closure (f ⁻¹' U) ⊆ interior (f ⁻¹' U') :=
    (hf.closure_preimage_subset U).trans
      ((Set.preimage_mono hU).trans
        (interior_maximal (Set.preimage_mono interior_subset) (isOpen_interior.preimage hf)))
  refine ⟨h1, ?_⟩
  rw [interior_inter]
  exact Set.subset_inter
    ((closure_mono Set.inter_subset_left).trans h1)
    ((closure_mono Set.inter_subset_right).trans hV)

private lemma weak_to_common_refinement {Z : Type w} [TopologicalSpace Z]
    (Q : Set Z → Prop)
    (hshrink : ∀ U V : Set Z, V ⊆ U → Q U → Q V)
    (hweak : ∃ (ι : Type w) (U : ι → Set Z), (∀ i, IsOpen (U i)) ∧ (⋃ i, U i) = Set.univ ∧ ∀ i, Q (U i))
    {κ : Type w} (W : κ → Set Z) (hWopen : ∀ j, IsOpen (W j)) (hWcov : (⋃ j, W j) = Set.univ) :
    ∃ (R : Set Z → Prop),
      (∀ S, R S → IsOpen S ∧ Q S) ∧
      (⋃ (p : {S // R S} × κ), (p.1.1 ∩ W p.2)) = Set.univ ∧
      ∀ p : {S // R S} × κ, IsOpen (p.1.1 ∩ W p.2) ∧ Q (p.1.1 ∩ W p.2) := by
  obtain ⟨ι, U, hUopen, hUcov, hUQ⟩ := hweak
  let R : Set Z → Prop := fun S => IsOpen S ∧ Q S
  refine ⟨R, fun _ h => h, ?_, ?_⟩
  · ext z
    constructor
    · intro _; trivial
    · intro _
      have hzU : z ∈ ⋃ i, U i := by rw [hUcov]; trivial
      have hzW : z ∈ ⋃ j, W j := by rw [hWcov]; trivial
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzU
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hzW
      exact Set.mem_iUnion.mpr ⟨(⟨U i, hUopen i, hUQ i⟩, j), ⟨hi, hj⟩⟩
  · intro p
    exact ⟨p.1.2.1.inter (hWopen p.2), hshrink p.1.1 (p.1.1 ∩ W p.2) Set.inter_subset_left p.1.2.2⟩

private lemma real_precompact_witness :
    (∃ U : ℤ → Set ℝ, (∀ n, IsOpen (U n)) ∧ (⋃ n, U n) = Set.univ ∧ ∀ n, IsCompact (closure (U n))) ∧
    ¬ IsCompact (closure (Set.univ : Set ℝ)) := by
  refine ⟨⟨fun n : ℤ => Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1),
    fun _ => isOpen_Ioo, ?_, ?_⟩, ?_⟩
  · ext x
    constructor
    · intro _; trivial
    · intro _
      refine Set.mem_iUnion.mpr ⟨⌊x⌋, ?_⟩
      constructor
      · linarith [Int.floor_le x]
      · linarith [Int.lt_floor_add_one x]
  · intro n
    have hsub : closure (Set.Ioo ((n : ℝ) - 1) ((n : ℝ) + 1)) ⊆ Set.Icc ((n : ℝ) - 1) ((n : ℝ) + 1) :=
      closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc
    exact isCompact_Icc.of_isClosed_subset isClosed_closure hsub
  · rw [closure_univ]
    intro hcomp
    obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    have hmem : (max M 0 + 1 : ℝ) ∈ Metric.closedBall (0 : ℝ) M := hM (Set.mem_univ _)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_of_nonneg (by positivity)] at hmem
    linarith [le_max_left M 0]

end OMA.P_mo_254631

theorem OMA.solution : type_of% @OMA.S_mo_254631.main :=
  ⟨fun _ _ _ _ _ _ f g =>
    ⟨fun hf hg => hg.comp hf,
     fun hg S => hg.restrictPreimage S,
     fun hcont _ U hopen hcov hprop => OMA.P_mo_254631.isProperMap_of_open_cover g hcont U hopen hcov hprop,
     fun hf U U' V V' hU hV => OMA.P_mo_254631.relCompact_pullback_and_inter f hf U U' V V' hU hV⟩,
   fun _ _ Q hshrink hweak _ W hWopen hWcov =>
     OMA.P_mo_254631.weak_to_common_refinement Q hshrink hweak W hWopen hWcov,
   OMA.P_mo_254631.real_precompact_witness,
   fun _ _ _ _ ψ hψ _ c hc i => lt_of_le_of_lt (hψ (c i)) (hc i)⟩
