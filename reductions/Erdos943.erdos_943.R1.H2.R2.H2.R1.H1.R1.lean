import OMAReductions.R_Erdos943_erdos_943_R1_H2_R2_H2_R1

/-!
Split H1 interval 1 ≤ q at q = 301.
-/

namespace OMA.R_Erdos943_erdos_943_R1_H2_R2_H2_R1_H1_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ q : ℕ, 1 ≤ q → q ≤ 301 → ∃ N : ℕ, ∃ P : MvPolynomial (Fin (2*q)) ℚ, P ≠ 0 ∧
    ∀ n : ℕ, N ≤ n → ∀ x r : Fin (2*q) → ℕ,
    (∀ i, 0 < x i ∧ x i < n ∧ 0 < r i ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ n → p ∣ x i * (n - x i) → p ∣ r i) →
    MvPolynomial.eval (fun i => (x i : ℚ) / n) P ≠ 0 →
    (∏ i, (n / Nat.gcd (x i) (n - x i)) ^ q) ≤ n ^ (2*q) * ∏ i, r i ^ q

def H2 : Prop :=
  ∀ q : ℕ, 301 < q → ∃ N : ℕ, ∃ P : MvPolynomial (Fin (2*q)) ℚ, P ≠ 0 ∧
    ∀ n : ℕ, N ≤ n → ∀ x r : Fin (2*q) → ℕ,
    (∀ i, 0 < x i ∧ x i < n ∧ 0 < r i ∧
      ∀ p : ℕ, p.Prime → ¬ p ∣ n → p ∣ x i * (n - x i) → p ∣ r i) →
    MvPolynomial.eval (fun i => (x i : ℚ) / n) P ≠ 0 →
    (∏ i, (n / Nat.gcd (x i) (n - x i)) ^ q) ≤ n ^ (2*q) * ∏ i, r i ^ q

theorem main : H1 → H2 → OMA.R_Erdos943_erdos_943_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 q hlo
  by_cases hle : q ≤ 301
  · exact h1 q hlo hle
  · exact h2 q (by omega)

end OMA.R_Erdos943_erdos_943_R1_H2_R2_H2_R1_H1_R1
