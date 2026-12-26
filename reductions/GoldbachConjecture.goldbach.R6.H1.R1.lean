import OMAReductions.R_GoldbachConjecture_goldbach_R6

/-!
Split H1 interval 20 ≤ m at m = 320.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R6_H1_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, 20 ≤ m → m ≤ 320 → ∀ r : ℕ, r = 1 ∨ r = 5 →
    2 * (m : ℝ) ≤ ∑ a ∈ (Ico 1 m).filter (fun a => Nat.Prime (6*a+r)),
      Real.log (6*a+r : ℕ)

def H2 : Prop :=
  ∀ m : ℕ, 320 < m → ∀ r : ℕ, r = 1 ∨ r = 5 →
    2 * (m : ℝ) ≤ ∑ a ∈ (Ico 1 m).filter (fun a => Nat.Prime (6*a+r)),
      Real.log (6*a+r : ℕ)

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R6.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 320
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_GoldbachConjecture_goldbach_R6_H1_R1
