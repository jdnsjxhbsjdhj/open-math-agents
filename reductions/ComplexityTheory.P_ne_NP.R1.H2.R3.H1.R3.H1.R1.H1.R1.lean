import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R1.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R3.H1.R1.H1
-- Credit: @NotoriousPyro; reduction assembly by Mistral Vibe.
-- H1 is the padded-inversion hardness statement from the independent R2 branch.
-- H2 is projection closure. Ignoring padding turns a global left inverse into a padded inverter.

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1_H1_R1

open ComplexityTheory

/-- Padded inversion hardness from the independent R2 branch. -/
def H1 : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ¬ ∃ inv : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime inv ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 12 * x.length ≤ t ^ 4 →
        inv ((List.replicate t false, List.replicate (2 ^ t) false), f x) = x

/-- Polynomial-time functions remain polynomial-time after product projection. -/
def H2 : Prop :=
  ∀ I : List Bool → List Bool, IsPolyTime I →
    IsPolyTime (fun p : ((List Bool × List Bool) × List Bool) => I p.2)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1.H1 := by
  rintro ⟨f, hf, hinj, hlen, hard⟩ proj
  refine ⟨f, hf, hlen, hinj, ?_⟩
  intro I hI hleft
  apply hard
  let inv : ((List Bool × List Bool) × List Bool) → List Bool := fun p => I p.2
  have hinv : IsPolyTime inv := by
    simpa only [inv] using proj I hI
  refine ⟨inv, hinv, ?_⟩
  intro t ht x hx
  exact hleft x

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R3_H1_R1_H1_R1
