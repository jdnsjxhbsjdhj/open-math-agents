import OMAReductions.R_oeis_a274242_R1

/-!
Split H1 interval 1 ≤ r at r = 301.
-/

namespace OMA.R_oeis_a274242_R1_H1_R1

open Filter Asymptotics
open OMA.S_oeis_a274242
open scoped Topology Classical

def H1 : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ 301 → ∀ B : ℕ, ∃ a : ℕ, B ≤ a ∧
    HasOnlyGreaterTwinPrimeFactors a ∧ HasOnlyGreaterTwinPrimeFactors (a + 2 * r) ∧
    ∀ j : ℕ, 0 < j → j < 2 * r →
      ∃ p ∈ (a + j).primeFactors, ¬ (p - 2).Prime

def H2 : Prop :=
  ∀ r : ℕ, 301 < r → ∀ B : ℕ, ∃ a : ℕ, B ≤ a ∧
    HasOnlyGreaterTwinPrimeFactors a ∧ HasOnlyGreaterTwinPrimeFactors (a + 2 * r) ∧
    ∀ j : ℕ, 0 < j → j < 2 * r →
      ∃ p ∈ (a + j).primeFactors, ¬ (p - 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a274242_R1.H1 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 301
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_oeis_a274242_R1_H1_R1
