import OMAReductions.R_oeis_a208884_R1_H2_R2

/-!
Split tail 303 < m at m = 603.
-/

namespace OMA.R_oeis_a208884_R1_H2_R2_H2_R1

open OMA.S_oeis_a208884

def H1 : Prop :=
  ∀ m : ℕ, 303 < m → m ≤ 603 → ¬ Nat.Prime m → m % 4 = 1 → ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m

def H2 : Prop :=
  ∀ m : ℕ, 603 < m → ¬ Nat.Prime m → m % 4 = 1 → ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m

theorem main : H1 → H2 → OMA.R_oeis_a208884_R1_H2_R2.H2 := by
  intro h1 h2 m hm hnp h4
  by_cases hle : m ≤ 603
  · exact h1 m hm hle hnp h4
  · exact h2 m (by omega) hnp h4

end OMA.R_oeis_a208884_R1_H2_R2_H2_R1
