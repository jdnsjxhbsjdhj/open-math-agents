import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1

/-!
Split H4 at K = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1_H4_R1

def H1 : Prop :=
  ∀ K z : ℕ, K ≤ 300 → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1 →
    (∀ r : ℕ, r.Prime → r ∣ 1 + 2 ^ n.factorization 2 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ r - 1 ∧ r ∈ n.primeFactors.erase 2) →
    (((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card +
      (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → ¬ ((q + 1) / 2).Prime →
    n.factorization q = 1 →
    (q = 3 ∨ 4 ∣ q + 1 ∨ (q % 4 = 1 ∧ ∃ r : ℕ, r.Prime ∧ r ∣ (q + 1) / 2 ∧ r < (q + 1) / 2)) →
    q ∣ (1 + 2 ^ n.factorization 2) *
      ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r) →
    q ≤ B

def H2 : Prop :=
  ∀ K z : ℕ, 300 < K → ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n → 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S →
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤
      n.factorization 2 + 1 →
    (∀ r : ℕ, r.Prime → r ∣ 1 + 2 ^ n.factorization 2 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ r - 1 ∧ r ∈ n.primeFactors.erase 2) →
    (((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card +
      (1 + 2 ^ n.factorization 2).factorization 3 ≤ n.factorization 3) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → q ∉ S → ¬ ((q + 1) / 2).Prime →
    n.factorization q = 1 →
    (q = 3 ∨ 4 ∣ q + 1 ∨ (q % 4 = 1 ∧ ∃ r : ℕ, r.Prime ∧ r ∣ (q + 1) / 2 ∧ r < (q + 1) / 2)) →
    q ∣ (1 + 2 ^ n.factorization 2) *
      ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r) →
    q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1.H4 := by
  intro h1 h2 K z
  by_cases hle : K ≤ 300
  · exact h1 K z hle
  · exact h2 K z (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H1_R2_H2_R1_H4_R1
