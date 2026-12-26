import OMAReductions.R_OeisA228552_conjecture_R3

/-!
Split H1 interval 8 < m at m = 308.
-/

namespace OMA.R_OeisA228552_conjecture_R3_H1_R1

open scoped BigOperators Matrix

def H1 : Prop :=
  ∀ m : ℕ, 8 < m → m ≤ 308 → ¬ ∃ c : Fin m → ℚ, c ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, c j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 3) then 1 else 0) = 0

def H2 : Prop :=
  ∀ m : ℕ, 308 < m → ¬ ∃ c : Fin m → ℚ, c ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, c j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 3) then 1 else 0) = 0

theorem main : H1 → H2 → OMA.R_OeisA228552_conjecture_R3.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 308
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA228552_conjecture_R3_H1_R1
