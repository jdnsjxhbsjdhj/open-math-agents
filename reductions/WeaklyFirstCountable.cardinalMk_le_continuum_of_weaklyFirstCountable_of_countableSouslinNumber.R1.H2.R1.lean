import OMAReductions.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1

/-!
# Urysohn non-second-countability, infinitude, and separability split for weakly first-countable ccc spaces

Refines `OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1.H2`
by proving unconditionally that every non-metrizable `T35Space` (hence `T3Space`) `X`:
1. Is not second-countable (`¬ SecondCountableTopology X`), by Urysohn's metrization theorem
   (`metrizableSpace_of_t3_secondCountable`).
2. Is infinite (`¬ Finite X`), since every finite `T2Space` is discrete and hence second-countable
   and metrizable.
3. Splits the remaining non-metrizable frontier into:
   * `H1`: Separable non-metrizable weakly first-countable ccc `T35Space`s.
   * `H2`: Non-separable, non-metrizable weakly first-countable ccc `T35Space`s.
-/

namespace OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R1

open TopologicalSpace Topology
open scoped Cardinal

private lemma non_secondCountable_and_infinite_of_nonmetrizable_t35 (X : Type)
    [TopologicalSpace X] [T35Space X] (hnm : ¬ MetrizableSpace X) :
    ¬ SecondCountableTopology X ∧ ¬ Finite X := by
  have hns : ¬ SecondCountableTopology X := by
    intro hsc
    have : SecondCountableTopology X := hsc
    exact hnm (metrizableSpace_of_t3_secondCountable X)
  have hinf : ¬ Finite X := by
    intro hfin
    have : Finite X := hfin
    have : DiscreteTopology X := inferInstance
    exact hns inferInstance
  exact ⟨hns, hinf⟩

/-- Separable, non-metrizable (hence non-second-countable, infinite) weakly first-countable ccc
`T35Space`s have cardinality at most `𝔠`. -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T35Space X →
    WeaklyFirstCountable.WeaklyFirstCountableTopology X →
      WeaklyFirstCountable.HasCountableSouslinNumber X →
        ¬ MetrizableSpace X → ¬ SecondCountableTopology X → ¬ Finite X →
          SeparableSpace X → #X ≤ 𝔠

/-- Non-separable, non-metrizable (hence non-second-countable, infinite) weakly first-countable ccc
`T35Space`s have cardinality at most `𝔠`. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), T35Space X →
    WeaklyFirstCountable.WeaklyFirstCountableTopology X →
      WeaklyFirstCountable.HasCountableSouslinNumber X →
        ¬ MetrizableSpace X → ¬ SecondCountableTopology X → ¬ Finite X →
          ¬ SeparableSpace X → #X ≤ 𝔠

theorem main : H1 → H2 →
    OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1.H2 := by
  intro h1 h2 X t ht35 hwfc hccc hnm
  let : TopologicalSpace X := t
  have : T35Space X := ht35
  obtain ⟨hns, hinf⟩ := non_secondCountable_and_infinite_of_nonmetrizable_t35 X hnm
  by_cases hsep : SeparableSpace X
  · exact h1 X t ht35 hwfc hccc hnm hns hinf hsep
  · exact h2 X t ht35 hwfc hccc hnm hns hinf hsep

end OMA.R_WeaklyFirstCountable_cardinalMk_le_continuum_of_weaklyFirstCountable_of_countableSouslinNumber_R1_H2_R1
