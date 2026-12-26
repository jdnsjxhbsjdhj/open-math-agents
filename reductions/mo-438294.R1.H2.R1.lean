import OMAReductions.R_mo_438294_R1

/-!
Split tail 3 ≤ d at d = 303.
-/

namespace OMA.R_mo_438294_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d → d ≤ 303 → Squarefree d → (d % 4 = 1 ∨ d % 4 = 3) →
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))]

def H2 : Prop :=
  ∀ d : ℕ, 303 < d → Squarefree d → (d % 4 = 1 ∨ d % 4 = 3) →
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))]

theorem main : H1 → H2 → OMA.R_mo_438294_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 303
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_mo_438294_R1_H2_R1
