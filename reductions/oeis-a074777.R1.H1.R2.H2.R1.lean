import OMAReductions.R_oeis_a074777_R1_H1_R2

/-!
Split tail 0 < n at n = 300.
-/

namespace OMA.R_oeis_a074777_R1_H1_R2_H2_R1

open ArithmeticFunction Finset
open ArithmeticFunction Finset
open ArithmeticFunction Finset
open ArithmeticFunction
open ArithmeticFunction Finset Nat
open ArithmeticFunction Finset Nat OddTotient

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → 2 * sigma 1 (Nat.totient n) = n →
    ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors.erase 2,
      ordCompl[2] (p-1) ≠ ordCompl[2] (q-1) →
      ∀ r : ℕ, r.Prime → 5 ≤ r →
        ¬ (r ∣ ordCompl[2] (p-1) ∧ r ∣ ordCompl[2] (q-1))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 2 * sigma 1 (Nat.totient n) = n →
    ∀ p ∈ n.primeFactors.erase 2, ∀ q ∈ n.primeFactors.erase 2,
      ordCompl[2] (p-1) ≠ ordCompl[2] (q-1) →
      ∀ r : ℕ, r.Prime → 5 ≤ r →
        ¬ (r ∣ ordCompl[2] (p-1) ∧ r ∣ ordCompl[2] (q-1))

theorem main : H1 → H2 → OMA.R_oeis_a074777_R1_H1_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a074777_R1_H1_R2_H2_R1
