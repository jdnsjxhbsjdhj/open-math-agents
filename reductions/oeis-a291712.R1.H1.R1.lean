import OMAReductions.R_oeis_a291712_R1

/-!
Split H1 interval 1 ≤ i at i = 301.
-/

namespace OMA.R_oeis_a291712_R1_H1_R1

open OMA.S_oeis_a291712

def H1 : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ 301 → a i < a (i + 1) →
    ∃ j : ℕ, 1 ≤ j ∧ a j = a (i + 1) ∧ a (j + 1) = a i

def H2 : Prop :=
  ∀ i : ℕ, 301 < i → a i < a (i + 1) →
    ∃ j : ℕ, 1 ≤ j ∧ a j = a (i + 1) ∧ a (j + 1) = a i

theorem main : H1 → H2 → OMA.R_oeis_a291712_R1.H1 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 301
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a291712_R1_H1_R1
