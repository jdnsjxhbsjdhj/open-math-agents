import OMAReductions.R_oeis_a376337_R1_H2_R1_H1_R1_H3_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a376337_R1_H2_R1_H1_R1_H3_R1_H1_R1

open OMA.S_oeis_a376337
open scoped BigOperators

def H1 : Prop :=
  ∀ p a : ℕ, p ≤ 300 → p.Prime → 59 ≤ p → 0 < a → a % 8 = 2 → p % 64 = 27 →
    21 ≤ (2 * p ^ a + 1).primeFactors.card →
    2 ^ 22 ∣ (p - 1) * p ^ (a - 1) + 2 →
    ¬ IsTerm (2 * p ^ a)

def H2 : Prop :=
  ∀ p a : ℕ, 300 < p → p.Prime → 59 ≤ p → 0 < a → a % 8 = 2 → p % 64 = 27 →
    21 ≤ (2 * p ^ a + 1).primeFactors.card →
    2 ^ 22 ∣ (p - 1) * p ^ (a - 1) + 2 →
    ¬ IsTerm (2 * p ^ a)

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro h1 h2 p a
  by_cases hle : p ≤ 300
  · exact h1 p a hle
  · exact h2 p a (by omega)

end OMA.R_oeis_a376337_R1_H2_R1_H1_R1_H3_R1_H1_R1
