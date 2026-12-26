import OMAReductions.R_oeis_a209312_R1_H2_R2

/-!
Split tail 3000 < n at n = 4000.
-/

namespace OMA.R_oeis_a209312_R1_H2_R2_H2_R1

open Finset
open OMA.S_oeis_a209312

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 4000 → Even n →
    ¬ (∃ m t : ℕ, Practical m ∧ 2 ≤ t ∧ t ≤ ∑ d ∈ m.divisors, d ∧ n = m * t) →
    ¬ ((n - 1).Prime ∧ (n + 1).Prime) →
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ Practical (n - p) ∧ Practical (n + p)

def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → Even n →
    ¬ (∃ m t : ℕ, Practical m ∧ 2 ≤ t ∧ t ≤ ∑ d ∈ m.divisors, d ∧ n = m * t) →
    ¬ ((n - 1).Prime ∧ (n + 1).Prime) →
    ∃ p : ℕ, Practical p ∧ Even p ∧ p < n ∧ Practical (n - p) ∧ Practical (n + p)

theorem main : H1 → H2 → OMA.R_oeis_a209312_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 4000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a209312_R1_H2_R2_H2_R1
