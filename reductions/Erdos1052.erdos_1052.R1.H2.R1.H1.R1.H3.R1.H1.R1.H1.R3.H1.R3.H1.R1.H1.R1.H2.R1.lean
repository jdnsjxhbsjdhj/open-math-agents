import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H1_R1_H1_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H1_R1_H1_R1_H2_R1

open Classical Finset
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H1_R1 hiding H1 H2 H3 main

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → ∃ B : ℕ,
    ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (S.filter (fun r => 2*q+1 < r ∧ ∃ p ∈ n.primeFactors, ∃ t k ℓ : ℕ,
      t = orderOf ((p : ZMod r)^2) ∧ 1 < t ∧ n.factorization p = t*(2*k+1) ∧
      2*t ∣ r-1 ∧ (p : ZMod r)^t = -1 ∧ ℓ.Prime ∧ ℓ ∣ t ∧
      2^((n.factorization p).factorization 2+1) ∣ r-1)).card ≤ B

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → ∃ B : ℕ,
    ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) →
    (S.filter (fun r => 2*q+1 < r ∧ ∃ p ∈ n.primeFactors, ∃ t k ℓ : ℕ,
      t = orderOf ((p : ZMod r)^2) ∧ 1 < t ∧ n.factorization p = t*(2*k+1) ∧
      2*t ∣ r-1 ∧ (p : ZMod r)^t = -1 ∧ ℓ.Prime ∧ ℓ ∣ t ∧
      2^((n.factorization p).factorization 2+1) ∣ r-1)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H1_R1_H1_R1.H2 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H1_R1_H1_R1_H2_R1
