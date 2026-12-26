import OMAReductions.R_OeisA228552_conjecture_R3

/-!
Split tail 8 < m at m = 308.
-/

namespace OMA.R_OeisA228552_conjecture_R3_H2_R1

open scoped BigOperators Matrix

def H1 : Prop :=
  ∀ m : ℕ, 8 < m → m ≤ 308 → ¬ ∃ c : Fin m → ℚ, c ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, c j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 5) then 1 else 0) = 0

/-- An order-m recurrence propagates the initial m zero convolutions
of a singular Hankel matrix to every window in the prefix. -/

def H2 : Prop :=
  ∀ m : ℕ, 308 < m → ¬ ∃ c : Fin m → ℚ, c ≠ 0 ∧
      ∀ t : ℕ, (∀ j : Fin m, c j ≠ 0 → t + j.val < 2 * m - 1) →
        ∑ j : Fin m, c j * (if Nat.Prime (2 * (t + j.val) + 5) then 1 else 0) = 0

/-- An order-m recurrence propagates the initial m zero convolutions
of a singular Hankel matrix to every window in the prefix. -/

theorem main : H1 → H2 → OMA.R_OeisA228552_conjecture_R3.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 308
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA228552_conjecture_R3_H2_R1
