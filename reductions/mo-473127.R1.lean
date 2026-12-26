import OMAStatements.S_mo_473127

-- Credit: @bigdegenenergy
namespace OMA.R_mo_473127_R1

open MeasureTheory OMA.S_mo_473127
open scoped BigOperators ENNReal ContDiff

/-- The energy case: the solution itself is an admissible test function. -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 < d →
    ∀ (Omega : Set (E d)), IsOpen Omega → IsConnected Omega →
      ∀ (A : E d → Matrix (Fin d) (Fin d) ℝ),
        UniformlyPositive Omega A →
        (∀ i j, MemW1p Omega (d : ℝ≥0∞) (fun x => A x i j)) →
        ∀ u : E d → ℝ, IsWeakSolution Omega A u →
          IsTestFunction Omega u →
          (∃ V : Set (E d), IsOpen V ∧ V.Nonempty ∧ V ⊆ Omega ∧
            ∀ᵐ x ∂volume.restrict V, u x = 0) →
          ∀ᵐ x ∂volume.restrict Omega, u x = 0

/-- The continuation problem when the solution cannot itself be used as a test. -/
def H2 : Prop :=
  ∀ (d : ℕ), 2 < d →
    ∀ (Omega : Set (E d)), IsOpen Omega → IsConnected Omega →
      ∀ (A : E d → Matrix (Fin d) (Fin d) ℝ),
        UniformlyPositive Omega A →
        (∀ i j, MemW1p Omega (d : ℝ≥0∞) (fun x => A x i j)) →
        ∀ u : E d → ℝ, IsWeakSolution Omega A u →
          ¬ IsTestFunction Omega u →
          (∃ V : Set (E d), IsOpen V ∧ V.Nonempty ∧ V ⊆ Omega ∧
            ∀ᵐ x ∂volume.restrict V, u x = 0) →
          ∀ᵐ x ∂volume.restrict Omega, u x = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_473127.main := by
  intro h₁ h₂ d hd Omega ho hc A hp hA u hu hz
  by_cases ht : IsTestFunction Omega u
  · exact h₁ d hd Omega ho hc A hp hA u hu ht hz
  · exact h₂ d hd Omega ho hc A hp hA u hu ht hz

end OMA.R_mo_473127_R1
