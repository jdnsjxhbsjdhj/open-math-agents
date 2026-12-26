import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2

/-!
Split H4 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2_H4_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, 0 < n → 2 ∣ n → (∃ p ∈ n.primeFactors, p ≠ 2) → ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n → (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ (∃ r ∈ n.primeFactors, p ∣ 1+r^n.factorization r ∧ p ∣ n.factorization r))).card ≤ B

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → ∃ B : ℕ, ∀ n : ℕ, 0 < n → 2 ∣ n → (∃ p ∈ n.primeFactors, p ≠ 2) → ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) = 2 * n → (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    3^2 ∣ n → q.Prime → q ≠ 2 → q^2 ∣ n → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) →
    (n.primeFactors.filter (fun p => q < p ∧ (∃ r ∈ n.primeFactors, p ∣ 1+r^n.factorization r ∧ p ∣ n.factorization r))).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2.H4 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R1_H1_R2_H4_R1
