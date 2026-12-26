import OMAStatements.S_mo_473281
import Mathlib

open scoped Manifold ContinuousMap Topology

namespace OMA_Helpers

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

theorem cont_scale : Continuous (fun p : unitInterval × TangentBundle I M =>
    (⟨p.2.proj, (p.1 : ℝ) • p.2.snd⟩ : TangentBundle I M)) := by
  have hp : Continuous (fun v : TangentBundle I M => v.proj) :=
    FiberBundle.continuous_proj E (TangentSpace I : M → Type)
  rw [continuous_iff_continuousAt]
  rintro ⟨t, v⟩
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨(hp.comp continuous_snd).continuousAt, ?_⟩
  let e := trivializationAt E (TangentSpace I : M → Type) v.proj
  have hv : v.proj ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' v.proj
  have h1 : ContinuousAt (fun p : unitInterval × TangentBundle I M =>
      (p.1 : ℝ) • (e p.2).2) (t, v) := by
    have h2 : ContinuousAt e v := e.continuousAt (e.mem_source.2 hv)
    have h3 : ContinuousAt (fun p : unitInterval × TangentBundle I M => e p.2) (t, v) :=
      ContinuousAt.comp (f := Prod.snd) (g := e) h2 continuousAt_snd
    exact (continuous_subtype_val.comp continuous_fst).continuousAt.smul h3.snd
  refine h1.congr ?_
  have h4 : ∀ᶠ p : unitInterval × TangentBundle I M in 𝓝 (t, v), p.2.proj ∈ e.baseSet :=
    (hp.comp continuous_snd).continuousAt.eventually (e.open_baseSet.mem_nhds hv)
  filter_upwards [h4] with p hb
  exact ((e.linear ℝ hb).map_smul (p.1 : ℝ) p.2.snd).symm

theorem cont_zero : Continuous (fun x : M => (⟨x, 0⟩ : TangentBundle I M)) :=
  Bundle.Trivialization.continuous_zeroSection (F := E) (E := (TangentSpace I : M → Type)) ℝ

theorem equiv : Nonempty (TangentBundle I M ≃ₕ M) := by
  have hp : Continuous (fun v : TangentBundle I M => v.proj) :=
    FiberBundle.continuous_proj E (TangentSpace I : M → Type)
  refine ⟨⟨⟨_, hp⟩, ⟨_, cont_zero I M⟩, ⟨⟨⟨_, cont_scale I M⟩, ?_, ?_⟩⟩, ?_⟩⟩
  · intro v
    simp
  · intro v
    simp
  · exact ContinuousMap.Homotopic.refl _

theorem noncompact [Nontrivial E] [Nonempty M] [T2Space M] :
    ¬ CompactSpace (TangentBundle I M) := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  have hc := FiberBundle.totalSpaceMk_isClosedEmbedding E (TangentSpace I : M → Type) x
  have h1 : CompactSpace E := hc.compactSpace
  have : NoncompactSpace E := NormedSpace.noncompactSpace ℝ E
  exact not_compactSpace_iff.2 this h1

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_473281.main := by
  intro E _ _ H _ I M _ _ _
  refine ⟨OMA_Helpers.equiv I M, ?_, ?_⟩
  · intro _ _ _
    exact OMA_Helpers.noncompact I M
  · rintro E' _ _ H' _ I' M' _ _ _ ⟨f⟩
    obtain ⟨a⟩ := OMA_Helpers.equiv I M
    obtain ⟨b⟩ := OMA_Helpers.equiv I' M'
    exact ⟨(a.symm.trans f.toHomotopyEquiv).trans b⟩
