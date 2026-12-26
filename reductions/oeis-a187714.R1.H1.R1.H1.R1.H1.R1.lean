import OMAReductions.R_oeis_a187714_R1_H1_R1_H1_R1

/-!
Split H1 at u = 300.
-/

namespace OMA.R_oeis_a187714_R1_H1_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ u : ℕ, u ≤ 300 → u < 222808699 → (6 * u + 3) ^ 2 < 7148695169714208807 →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 2 - 1) →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 8 - 1) →
    ∃ j : ℕ, 2 ≤ j ∧ Nat.Prime (2 * ((6 * u + 3) * 2 ^ j) ^ 2 - 1)

def H2 : Prop :=
  ∀ u : ℕ, 300 < u → u < 222808699 → (6 * u + 3) ^ 2 < 7148695169714208807 →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 2 - 1) →
    ¬ Nat.Prime ((6 * u + 3) ^ 2 * 8 - 1) →
    ∃ j : ℕ, 2 ≤ j ∧ Nat.Prime (2 * ((6 * u + 3) * 2 ^ j) ^ 2 - 1)

theorem main : H1 → H2 → OMA.R_oeis_a187714_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 u
  by_cases hle : u ≤ 300
  · exact h1 u hle
  · exact h2 u (by omega)

end OMA.R_oeis_a187714_R1_H1_R1_H1_R1_H1_R1
