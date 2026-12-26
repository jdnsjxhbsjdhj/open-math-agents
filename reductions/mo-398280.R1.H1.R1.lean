import OMAReductions.R_mo_398280_R1

/-!
Split H1 interval 3 ≤ N at N = 303.
-/

namespace OMA.R_mo_398280_R1_H1_R1

open OMA.S_mo_398280 (level eis degreeProducts)

def H1 : Prop :=
  ∀ N : ℕ, 3 ≤ N → N ≤ 303 → ∀ f : ModularForm (level N) 2,
    UpperHalfPlane.qExpansion (N : ℝ) f ∈ Submodule.span ℂ (degreeProducts N 2)

def H2 : Prop :=
  ∀ N : ℕ, 303 < N → ∀ f : ModularForm (level N) 2,
    UpperHalfPlane.qExpansion (N : ℝ) f ∈ Submodule.span ℂ (degreeProducts N 2)

theorem main : H1 → H2 → OMA.R_mo_398280_R1.H1 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 303
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_mo_398280_R1_H1_R1
