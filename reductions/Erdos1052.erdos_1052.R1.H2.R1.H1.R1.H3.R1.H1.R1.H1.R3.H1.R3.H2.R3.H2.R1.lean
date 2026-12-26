import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R3

/-!
Split H2 at q = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R3_H2_R1

open Classical

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32,
      33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) = d) →
    (n.primeFactors.erase 2).card + 2 * q + 1 < n.factorization 2 + 1 →
    (n.primeFactors.filter (fun r => 3 < r ∧
      ∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
        n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t + 1 ∧
        ∃ a k : ℕ, s + 1 = 2 ^ a * r ∧ t + 1 = 4 ^ (k + 1) * (s + 1) ∧
          ∃ u ∈ n.primeFactors, Relation.ReflTransGen (fun a b =>
        a < b ∧ b ∈ n.primeFactors ∧ n.factorization b = 1 ∧ a ∣ b + 1) t u ∧
          (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ 1 < n.factorization p ∧
        u ∣ 1 + p ^ n.factorization p ∧ (8 ∣ u + 1 → n.factorization p % 2 = 1)))).card ≤ B

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → ∃ B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32,
      33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) = d) →
    (n.primeFactors.erase 2).card + 2 * q + 1 < n.factorization 2 + 1 →
    (n.primeFactors.filter (fun r => 3 < r ∧
      ∃ s ∈ n.primeFactors, ∃ t ∈ n.primeFactors, s < t ∧
        n.factorization s = 1 ∧ n.factorization t = 1 ∧ 8 ∣ t + 1 ∧
        ∃ a k : ℕ, s + 1 = 2 ^ a * r ∧ t + 1 = 4 ^ (k + 1) * (s + 1) ∧
          ∃ u ∈ n.primeFactors, Relation.ReflTransGen (fun a b =>
        a < b ∧ b ∈ n.primeFactors ∧ n.factorization b = 1 ∧ a ∣ b + 1) t u ∧
          (∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ 3 ∧ 1 < n.factorization p ∧
        u ∣ 1 + p ^ n.factorization p ∧ (8 ∣ u + 1 → n.factorization p % 2 = 1)))).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R3.H2 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H1_R3_H2_R3_H2_R1
