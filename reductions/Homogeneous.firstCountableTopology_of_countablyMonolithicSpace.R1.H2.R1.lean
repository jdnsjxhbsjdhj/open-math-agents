import OMAReductions.R_Homogeneous_firstCountableTopology_of_countablyMonolithicSpace_R1

/-!
# Homogeneous point-character transport and cardinality split for ω-monolithic compacta

Refines `OMA.R_Homogeneous_firstCountableTopology_of_countablyMonolithicSpace_R1.H2` by proving
unconditionally:
1. Any empty space is vacuously first-countable (`IsEmpty X → FirstCountableTopology X`).
2. In any homogeneous topological space `X`, the existence of a single point `x : X` with
   `(𝓝 x).IsCountablyGenerated` implies `FirstCountableTopology X` globally, via transport along
   homeomorphisms `f : X ≃ₜ X` (`f.map_nhds_eq`).
3. Splits the remaining nonempty, non-separable homogeneous ω-monolithic compact Hausdorff spaces
   into continuum-bounded (`#X ≤ 𝔠`, `H1`) and super-continuum (`𝔠 < #X`, `H2`), reducing the
   conclusion in both branches to finding a single point of countable character.
-/

namespace OMA.R_Homogeneous_firstCountableTopology_of_countablyMonolithicSpace_R1_H2_R1

open TopologicalSpace Topology Filter
open scoped Cardinal

private lemma firstCountable_of_homogeneous_exists_point {X : Type} [TopologicalSpace X]
    (hhom : Homogeneous.HomogeneousSpace X) (hx : ∃ x : X, (𝓝 x).IsCountablyGenerated) :
    FirstCountableTopology X := by
  obtain ⟨x, hx_cg⟩ := hx
  refine ⟨fun y => ?_⟩
  obtain ⟨f, hfx⟩ := hhom.exists_equiv x y
  have hmap : Filter.map f (𝓝 x) = 𝓝 y := by
    rw [← hfx]
    exact f.map_nhds_eq x
  rw [← hmap]
  infer_instance

/-- Continuum-bounded (`#X ≤ 𝔠`) nonempty non-separable homogeneous ω-monolithic compact Hausdorff
spaces admit a point of countable character. -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    Nonempty X → Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
    ¬ SeparableSpace X → #X ≤ 𝔠 →
    ∃ x : X, (𝓝 x).IsCountablyGenerated

/-- Super-continuum (`𝔠 < #X`) nonempty non-separable homogeneous ω-monolithic compact Hausdorff
spaces admit a point of countable character. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T2Space X → CompactSpace X →
    Nonempty X → Homogeneous.HomogeneousSpace X → Homogeneous.CountablyMonolithicSpace X →
    ¬ SeparableSpace X → 𝔠 < #X →
    ∃ x : X, (𝓝 x).IsCountablyGenerated

theorem main : H1 → H2 →
    OMA.R_Homogeneous_firstCountableTopology_of_countablyMonolithicSpace_R1.H2 := by
  intro h1 h2 X t ht2 hcomp hhom hmon hnonsep
  let : TopologicalSpace X := t
  by_cases hne : Nonempty X
  · apply firstCountable_of_homogeneous_exists_point hhom
    by_cases hcard : #X ≤ 𝔠
    · exact h1 X t ht2 hcomp hne hhom hmon hnonsep hcard
    · exact h2 X t ht2 hcomp hne hhom hmon hnonsep (lt_of_not_ge hcard)
  · refine ⟨fun x => (hne ⟨x⟩).elim⟩

end OMA.R_Homogeneous_firstCountableTopology_of_countablyMonolithicSpace_R1_H2_R1
