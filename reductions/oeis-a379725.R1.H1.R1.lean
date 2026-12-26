import OMAReductions.R_oeis_a379725_R1

/-!
Split H1 at P = 300.
-/

namespace OMA.R_oeis_a379725_R1_H1_R1

open ArithmeticFunction Finset
open scoped sigma

def H1 : Prop :=
  ∀ P : ℕ, P ≤ 300 → Odd P → ∑ d ∈ P.divisors, d = 2 * P →
    Odd (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) ∧
      Nat.Coprime (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) P

def H2 : Prop :=
  ∀ P : ℕ, 300 < P → Odd P → ∑ d ∈ P.divisors, d = 2 * P →
    Odd (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) ∧
      Nat.Coprime (Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ P}) P

theorem main : H1 → H2 → OMA.R_oeis_a379725_R1.H1 := by
  intro h1 h2 P
  by_cases hle : P ≤ 300
  · exact h1 P hle
  · exact h2 P (by omega)

end OMA.R_oeis_a379725_R1_H1_R1
