import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4

/-!
Split H4 at K = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4_H4_R1

def H1 : Prop :=
  ∀ K p E : ℕ, K ≤ 300 → p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ E →
    1 ≤ n.factorization 2 →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun r => r % 4 = 3 ∧ Odd (n.factorization r))).card ≤
      n.factorization 2 + 1 →
    p ≤ 526 * S.card * (S.card + 3) →
    ((n.primeFactors.erase 2).filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤ n.factorization p →
    (∀ q ∈ (n.primeFactors \ S).erase 2, n.factorization q = 1) →
    (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ n.factorization 2 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1 ∧ q ∈ n.primeFactors.erase 2) →
    (((n.primeFactors.erase 2).filter (fun r => r % 3 = 2 ∧ Odd (n.factorization r))).card +
      (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3) →
    ((n.primeFactors \ S).filter (fun q => ¬ p ∣ 1 + q ^ n.factorization q)).card ≤ A

def H2 : Prop :=
  ∀ K p E : ℕ, 300 < K → p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ E →
    1 ≤ n.factorization 2 →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun r => r % 4 = 3 ∧ Odd (n.factorization r))).card ≤
      n.factorization 2 + 1 →
    p ≤ 526 * S.card * (S.card + 3) →
    ((n.primeFactors.erase 2).filter (fun q => p ∣ 1 + q ^ n.factorization q)).card ≤ n.factorization p →
    (∀ q ∈ (n.primeFactors \ S).erase 2, n.factorization q = 1) →
    (∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ n.factorization 2 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ q - 1 ∧ q ∈ n.primeFactors.erase 2) →
    (((n.primeFactors.erase 2).filter (fun r => r % 3 = 2 ∧ Odd (n.factorization r))).card +
      (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3) →
    ((n.primeFactors \ S).filter (fun q => ¬ p ∣ 1 + q ^ n.factorization q)).card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4.H4 := by
  intro h1 h2 K p E
  by_cases h : K ≤ 300
  · exact h1 K p E h
  · exact h2 K p E (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H3_R4_H4_R1
