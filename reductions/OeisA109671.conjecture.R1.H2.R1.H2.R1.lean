import OMAReductions.R_OeisA109671_conjecture_R1_H2_R1

/-!
Split tail 0 < m at m = 300.
-/

namespace OMA.R_OeisA109671_conjecture_R1_H2_R1_H2_R1

open OeisA109671 Finset
open OMA.R_OeisA109671_conjecture_R1 (a_even a_odd a_dyadic a_block_scale)

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → m % 3 = 2 → (∀ j : ℕ, m + 1 ≠ 3 ^ j) →
    ∃ n : ℕ, 0 < n ∧ a n = m

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → m % 3 = 2 → (∀ j : ℕ, m + 1 ≠ 3 ^ j) →
    ∃ n : ℕ, 0 < n ∧ a n = m

theorem main : H1 → H2 → OMA.R_OeisA109671_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_OeisA109671_conjecture_R1_H2_R1_H2_R1
