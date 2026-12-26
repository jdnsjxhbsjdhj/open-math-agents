import OMAReductions.R_oeis_a379725_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a379725_R1_H2_R1

open ArithmeticFunction Finset
open scoped sigma

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → (2 ^ (k + 1) - 1).Prime →
    (∃ m : ℕ, Odd m ∧ ∑ d ∈ m.divisors, d = 2 * m ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)) →
    ¬ (2 ^ (k + 1) - 1) ∣
      Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)}

/-! Euclid-Euler, copied from Mathlib Archive/Wiedijk100Theorems/PerfectNumbers.lean -/

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → (2 ^ (k + 1) - 1).Prime →
    (∃ m : ℕ, Odd m ∧ ∑ d ∈ m.divisors, d = 2 * m ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)) →
    ¬ (2 ^ (k + 1) - 1) ∣
      Set.ncard {m : ℕ | (1 ≤ m ∧ ∑ d ∈ m.divisors, d = 2 * m) ∧ m ≤ 2 ^ k * (2 ^ (k + 1) - 1)}

/-! Euclid-Euler, copied from Mathlib Archive/Wiedijk100Theorems/PerfectNumbers.lean -/

theorem main : H1 → H2 → OMA.R_oeis_a379725_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a379725_R1_H2_R1
