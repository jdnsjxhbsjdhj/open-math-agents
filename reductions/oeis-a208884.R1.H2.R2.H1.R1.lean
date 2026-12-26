import OMAReductions.R_oeis_a208884_R1_H2_R2

/-!
Split H1 interval 303 < p at p = 603.
-/

namespace OMA.R_oeis_a208884_R1_H2_R2_H1_R1

open OMA.S_oeis_a208884

def H1 : Prop :=
  ∀ p : ℕ, 303 < p → p ≤ 603 → Nat.Prime p →
    ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * p

def H2 : Prop :=
  ∀ p : ℕ, 603 < p → Nat.Prime p →
    ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * p

theorem main : H1 → H2 → OMA.R_oeis_a208884_R1_H2_R2.H1 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 603
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a208884_R1_H2_R2_H1_R1
