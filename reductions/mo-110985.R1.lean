import OMAStatements.S_mo_110985

-- Reduction mo-110985.R1 of Does S² × S² have an exotic smooth structure?
-- By Orlik-Raymond (1970), any closed simply connected smooth 4-manifold admitting
-- a smooth effective T²-action is standard, so an exotic S² × S² exists iff some
-- smooth 4-manifold homeomorphic to S² × S² admits no smooth effective T²-action.

open scoped Manifold ContDiff
open OMA.S_mo_110985

namespace OMA.R_mo_110985_R1

-- Existence of a smooth 4-manifold homeomorphic to S² × S² admitting no
-- smooth effective action of the 2-torus Circle × Circle.
def H1 : Prop :=
  ∃ (M : Type) (topology : TopologicalSpace M),
    letI := topology
    ∃ atlas : ChartedSpace ChartModel M,
      letI := atlas
      IsManifold SmoothModel ∞ M ∧
        Nonempty (M ≃ₜ (SphereTwo × SphereTwo)) ∧
        ¬ ∃ act : (Circle × Circle) → M → M,
            ContMDiff (((𝓡 1).prod (𝓡 1)).prod SmoothModel) SmoothModel ∞
              (fun p : (Circle × Circle) × M => act p.1 p.2) ∧
            (∀ x, act (1, 1) x = x) ∧
            (∀ g h x, act (g * h) x = act g (act h x)) ∧
            (∀ g, (∀ x, act g x = x) → g = (1, 1))

-- Standard S² × S² admits a smooth effective action of the 2-torus Circle × Circle.
def H2 : Prop :=
  ∃ act : (Circle × Circle) → (SphereTwo × SphereTwo) → (SphereTwo × SphereTwo),
    ContMDiff (((𝓡 1).prod (𝓡 1)).prod SmoothModel) SmoothModel ∞
      (fun p : (Circle × Circle) × (SphereTwo × SphereTwo) => act p.1 p.2) ∧
    (∀ x, act (1, 1) x = x) ∧
    (∀ g h x, act (g * h) x = act g (act h x)) ∧
    (∀ g, (∀ x, act g x = x) → g = (1, 1))

theorem main : H1 → H2 → type_of% @OMA.S_mo_110985.main := by
  intro h1 h2
  obtain ⟨M, topology, atlas, smooth, homeo, noAct⟩ := h1
  let _ := topology
  let _ := atlas
  refine ⟨M, topology, atlas, smooth, homeo, ?_⟩
  rintro ⟨d⟩
  obtain ⟨act, hsmooth, hone, hmul, heff⟩ := h2
  refine noAct ⟨fun g x => d.symm (act g (d x)), ?_, ?_, ?_, ?_⟩
  · exact d.symm.contMDiff.comp
      (hsmooth.comp (contMDiff_fst.prodMk (d.contMDiff.comp contMDiff_snd)))
  · intro x
    simp [hone]
  · intro g h x
    simp [hmul]
  · intro g hg
    apply heff
    intro y
    have h' := congrArg d (hg (d.symm y))
    simpa using h'

end OMA.R_mo_110985_R1
