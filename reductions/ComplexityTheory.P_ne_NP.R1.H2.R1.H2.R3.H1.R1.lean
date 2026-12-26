import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R3.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R3.H1
-- Credit: @NotoriousPyro; reduction assembly by Mistral Vibe.
-- H1 is padded-inversion hardness from the independent R2 branch.
-- H2 is unary-padding closure. A unary-padded inverter becomes an R2 inverter
-- because the source function preserves length.

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3_H1_R1

open ComplexityTheory

/-- Padded inversion hardness from the independent R2 branch. -/
def H1 : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ Function.Injective f ∧
    (∀ x, (f x).length = x.length) ∧
    ¬ ∃ inv : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime inv ∧
      ∀ t : ℕ, 16 ≤ t → ∀ x : List Bool, 12 * x.length ≤ t ^ 4 →
        inv ((List.replicate t false, List.replicate (2 ^ t) false), f x) = x

/-- Polynomial-time inverters remain polynomial-time after attaching a unary length pad. -/
def H2 : Prop :=
  ∀ I : List Bool × List Bool → List Bool, IsPolyTime I →
    IsPolyTime (fun p : ((List Bool × List Bool) × List Bool) =>
      I (p.2, List.replicate p.2.length true))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3.H1 := by
  rintro ⟨f, hf, hinj, hlen, hard⟩ hclose
  refine ⟨f, hf, ?_, ?_⟩
  · intro x y _ h
    exact hinj h
  · intro I hI
    classical
    by_contra hnone
    have h : ∀ x, I (f x, List.replicate x.length true) = x := by
      intro x
      by_contra hx
      exact hnone ⟨x, hx⟩
    apply hard
    let inv : ((List Bool × List Bool) × List Bool) → List Bool := fun p =>
      I (p.2, List.replicate p.2.length true)
    have hinv : IsPolyTime inv := by
      simpa only [inv] using hclose I hI
    refine ⟨inv, hinv, ?_⟩
    intro _t _ht x _hx
    dsimp only [inv]
    rw [hlen x]
    exact h x

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R3_H1_R1
