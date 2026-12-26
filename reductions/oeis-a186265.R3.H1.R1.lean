import OMAReductions.R_oeis_a186265_R3

/-!
Split H1 interval 7 ≤ i at i = 307.
-/

namespace OMA.R_oeis_a186265_R3_H1_R1

open OMA.S_oeis_a186265

def H1 : Prop :=
  ∀ i : ℕ, 7 ≤ i → i ≤ 307 → (¬ ∃ x : ℕ, 3 ≤ x ∧ x < a i ∧ (u x).natAbs = 0 ∧
      (u (a i)).natAbs = 0 ∧
      (∀ j, x < j → j < a i → 0 < (u j).natAbs) ∧
      7 ≤ a i ∧
      (2 * x + 3 - a i + 2)^2 * (2 * x + 5) ≤ (a i - (x + 1))^2) →
    (a i).Prime

def H2 : Prop :=
  ∀ i : ℕ, 307 < i → (¬ ∃ x : ℕ, 3 ≤ x ∧ x < a i ∧ (u x).natAbs = 0 ∧
      (u (a i)).natAbs = 0 ∧
      (∀ j, x < j → j < a i → 0 < (u j).natAbs) ∧
      7 ≤ a i ∧
      (2 * x + 3 - a i + 2)^2 * (2 * x + 5) ≤ (a i - (x + 1))^2) →
    (a i).Prime

theorem main : H1 → H2 → OMA.R_oeis_a186265_R3.H1 := by
  intro h1 h2 i hlo
  by_cases hle : i ≤ 307
  · exact h1 i hlo hle
  · exact h2 i (by omega)

end OMA.R_oeis_a186265_R3_H1_R1
