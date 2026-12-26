import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R2

/-!
Split H3 at K = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R2_H3_R1

def H1 : Prop :=
  ∀ K p : ℕ, K ≤ 300 → p < 2^76 → ∃ C : ℕ,
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ n / 2 ^ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧
      z ∣ 2 ^ padicValNat 2 n + 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1) →
    48 ≤ padicValNat 2 n → S.card ≤ K → p ∈ S →
    (∀ z ∈ S, z ∣ 2^(padicValNat 2 n)+1 → 2^76 ≤ z) →
    (∃ q ∈ S, p ≠ q ∧ 2^76 ≤ q ∧ q % 3 = 2 ∧ Even (n.factorization q) ∧
      q ∣ 2^(padicValNat 2 n)+1) →
    padicValNat 2 n ≤ C

def H2 : Prop :=
  ∀ K p : ℕ, 300 < K → p < 2^76 → ∃ C : ℕ,
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →
    3 ≤ ordCompl[2] (padicValNat 2 n) → Odd (ordCompl[2] (padicValNat 2 n)) →
    n.factorization 3 = 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →
    2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ n / 2 ^ padicValNat 2 n →
    padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∃ z ∈ S, z.Prime ∧ 137 ≤ z ∧ z % 24 = 17 ∧
      z ∣ 2 ^ padicValNat 2 n + 1 ∧ Even (n.factorization z) ∧
      (1 + z ^ n.factorization z).factorization 2 = 1) →
    48 ≤ padicValNat 2 n → S.card ≤ K → p ∈ S →
    (∀ z ∈ S, z ∣ 2^(padicValNat 2 n)+1 → 2^76 ≤ z) →
    (∃ q ∈ S, p ≠ q ∧ 2^76 ≤ q ∧ q % 3 = 2 ∧ Even (n.factorization q) ∧
      q ∣ 2^(padicValNat 2 n)+1) →
    padicValNat 2 n ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R2.H3 := by
  intro h1 h2 K p
  by_cases hle : K ≤ 300
  · exact h1 K p hle
  · exact h2 K p (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H2_R2_H3_R1
