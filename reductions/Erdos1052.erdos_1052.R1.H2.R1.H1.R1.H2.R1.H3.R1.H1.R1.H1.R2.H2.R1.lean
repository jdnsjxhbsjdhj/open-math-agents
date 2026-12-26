import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R2

/-!
Split H2 at E = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_pow_mul_pow_of_odd_primes_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5 kill_sq kill_v5)

def H1 : Prop :=
  ∀ E : ℕ, E ≤ 300 → ∃ B : ℕ, ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n = 2 * t → t % 8 = 1 →
    (∀ d, d ∣ t → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({17, 41, 43, 59, 67, 73, 97} : Finset ℕ), ¬ d ∣ t) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    n.factorization 5 ≤ E → ∀ p : ℕ, p.Prime → p ≠ 5 → p ∣ 2 ^ (2 * t) + 1 →
      2 * 5 ^ n.factorization 5 < p →
      (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p + 1) → p ≤ B

def H2 : Prop :=
  ∀ E : ℕ, 300 < E → ∃ B : ℕ, ∀ n t : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Odd (n.factorization 5) →
    (∀ d, d ∣ n.factorization 5 → d % 6 = 1) →
    (∀ d, 3 ≤ d → d ≤ 283 → ¬ d ∣ n.factorization 5) →
    padicValNat 2 n = 2 * t → t % 8 = 1 →
    (∀ d, d ∣ t → d % 8 = 1 ∨ d % 8 = 3) →
    (∀ d ∈ ({17, 41, 43, 59, 67, 73, 97} : Finset ℕ), ¬ d ∣ t) →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    n.factorization 5 ≤ E → ∀ p : ℕ, p.Prime → p ≠ 5 → p ∣ 2 ^ (2 * t) + 1 →
      2 * 5 ^ n.factorization 5 < p →
      (∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ 5 ∧ r ∣ p + 1) → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R2.H2 := by
  intro h1 h2 E
  by_cases hle : E ≤ 300
  · exact h1 E hle
  · exact h2 E (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R2_H2_R1
