import OMAReductions.R_mo_306760_R1_H2_R1

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_mo_306760_R1_H2_R1_H1_R1

open Finset OMA.S_mo_306760

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → 4 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p * p ∣ n) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p * p ∣ n → 2 ^ (n.factorization 2) < p) →
    nonunitaryDivisorSum n = n →
    ∃ k : ℕ, n = 4 * k ∧ Nat.Perfect k ∧ Even k

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 4 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p * p ∣ n) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p * p ∣ n → 2 ^ (n.factorization 2) < p) →
    nonunitaryDivisorSum n = n →
    ∃ k : ℕ, n = 4 * k ∧ Nat.Perfect k ∧ Even k

theorem main : H1 → H2 → OMA.R_mo_306760_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_306760_R1_H2_R1_H1_R1
