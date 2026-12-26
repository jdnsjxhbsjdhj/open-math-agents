import FormalConjectures.Paper.Homogenous

/-!
# First-countable discharge and separability split for convergent sequences in infinite homogeneous compacta

Reduces `Homogeneous.homogeneousSpace_exists_inj_tendsto` (Arhangel'skii Problem 13) by:
1. Unconditionally proving that every infinite compact space with `FirstCountableTopology X`
   contains a non-trivial (injective) convergent sequence, via sequential compactness
   (`isSeqCompact_univ`) applied to `Infinite.natEmbedding X`.
2. Splitting the remaining non-first-countable infinite homogeneous compact Hausdorff spaces into:
   * `H1`: Separable non-first-countable infinite homogeneous compact Hausdorff spaces.
   * `H2`: Non-separable, non-first-countable infinite homogeneous compact Hausdorff spaces.
-/

namespace OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R2

open TopologicalSpace Topology Filter Set

private lemma exists_inj_tendsto_of_firstCountable (X : Type) [TopologicalSpace X]
    (hinf : ¬ Finite X) [CompactSpace X] [FirstCountableTopology X] :
    ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (nhds a) := by
  have : Infinite X := not_finite_iff_infinite.mp hinf
  let e : ℕ ↪ X := Infinite.natEmbedding X
  obtain ⟨a, _, φ, hφ_mono, hφ_tend⟩ :=
    isSeqCompact_univ (x := fun n => e n) (fun _ => Set.mem_univ _)
  exact ⟨e ∘ φ, e.injective.comp hφ_mono.injective, a, hφ_tend⟩

/-- Separable, non-first-countable infinite homogeneous compact Hausdorff spaces contain a
non-trivial convergent sequence. -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), ¬ Finite X → T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → ¬ FirstCountableTopology X → SeparableSpace X →
    ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (nhds a)

/-- Non-separable, non-first-countable infinite homogeneous compact Hausdorff spaces contain a
non-trivial convergent sequence. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), ¬ Finite X → T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → ¬ FirstCountableTopology X → ¬ SeparableSpace X →
    ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (nhds a)

theorem main : H1 → H2 → type_of% @Homogeneous.homogeneousSpace_exists_inj_tendsto := by
  intro h1 h2 X t hinf ht2 hcomp hhom
  let : TopologicalSpace X := t
  have : CompactSpace X := hcomp
  by_cases hfc : FirstCountableTopology X
  · have : FirstCountableTopology X := hfc
    exact exists_inj_tendsto_of_firstCountable X hinf
  · by_cases hsep : SeparableSpace X
    · exact h1 X t hinf ht2 hcomp hhom hfc hsep
    · exact h2 X t hinf ht2 hcomp hhom hfc hsep

end OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R2
