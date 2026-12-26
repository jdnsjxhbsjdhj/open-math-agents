import OMAReductions.R_oeis_a064114_R1_H2_R1

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_oeis_a064114_R1_H2_R1_H1_R1

open Finset ArithmeticFunction
open scoped BigOperators
open OMA.S_oeis_a064114
open OMA.S_oeis_a064114 UnitaryWeirdBounds

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → 2 ∣ n → ¬ 4 ∣ n → ¬ 5 ∣ n → 6 ∉ unitaryDivisors n →
    IsUnitaryAbundant n → (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    5 ≤ n.primeFactors.card → IsUnitaryPseudoperfect n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 2 ∣ n → ¬ 4 ∣ n → ¬ 5 ∣ n → 6 ∉ unitaryDivisors n →
    IsUnitaryAbundant n → (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    5 ≤ n.primeFactors.card → IsUnitaryPseudoperfect n

theorem main : H1 → H2 → OMA.R_oeis_a064114_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a064114_R1_H2_R1_H1_R1
