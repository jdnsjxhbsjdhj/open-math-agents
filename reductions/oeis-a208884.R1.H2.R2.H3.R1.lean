import OMAReductions.R_oeis_a208884_R1_H2_R2

/-!
Split H3 interval 303 < m at m = 603.
-/

namespace OMA.R_oeis_a208884_R1_H2_R2_H3_R1

open OMA.S_oeis_a208884

def H1 : Prop :=
  ∀ m : ℕ, 303 < m → m ≤ 603 → ¬ Nat.Prime m → m % 4 = 3 →
    ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m

def H2 : Prop :=
  ∀ m : ℕ, 603 < m → ¬ Nat.Prime m → m % 4 = 3 →
    ∃ j k : ℕ, 1 ≤ j ∧ 1 ≤ k ∧ OMA.S_oeis_a208884.a (2 * j - 1) + 4 * j + 1 = 2 ^ k * m

theorem main : H1 → H2 → OMA.R_oeis_a208884_R1_H2_R2.H3 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 603
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a208884_R1_H2_R2_H3_R1
