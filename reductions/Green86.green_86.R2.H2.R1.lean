import OMAReductions.R_Green86_green_86_R2

/-!
Split H2 interval 0 < j at j = 300.
-/

namespace OMA.R_Green86_green_86_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ 300 → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ #A →
    ∃ θ : ℝ, ∀ t : ℝ, Green86.numInInterval A θ t ^ j ≤ #A

def H2 : Prop :=
  ∀ j : ℕ, 300 < j → ∃ n₀ : ℕ, ∀ A : Finset ℤ, n₀ ≤ #A →
    ∃ θ : ℝ, ∀ t : ℝ, Green86.numInInterval A θ t ^ j ≤ #A

theorem main : H1 → H2 → OMA.R_Green86_green_86_R2.H2 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 300
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_Green86_green_86_R2_H2_R1
