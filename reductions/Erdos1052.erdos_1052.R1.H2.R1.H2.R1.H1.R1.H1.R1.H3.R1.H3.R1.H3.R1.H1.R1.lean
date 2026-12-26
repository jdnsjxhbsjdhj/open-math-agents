import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1

/-!
Split H1 at z = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ z : ℕ, z ≤ 300 → ∃ A : ℕ, ∀ n : ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → z ∈ S → (∀ p ∈ S, z ≤ p) → 256 ∣ n.factorization z →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ z^n.factorization z+1 → z ≤ q ∧ 7681 ≤ q ∧ 512 ∣ q-1) → 
    ∀ t u q : ℕ, 7 ≤ t → Odd u → n.factorization z = 2^(t+1)*u →
    q.Prime → z < q → 7681 ≤ q → q ∣ z^(2^(t+1))+1 → q ∣ n →
    2^(t+2) ∣ q-1 → ¬ 2^(t+18) ∣ q-1 →
    (2^(t+17) ∣ padicValNat 2 n → ¬ q ∣ 2^padicValNat 2 n+1) →
    padicValNat q (z^(2^(t+1))+1) + padicValNat q u + padicValNat q (2^padicValNat 2 n+1)
      ≤ n.factorization q → q ∈ S → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ z : ℕ, 300 < z → ∃ A : ℕ, ∀ n : ℕ, z.Prime → 2622 ≤ z → z < 250100 →
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → 128 ∣ padicValNat 2 n →
    S.card ≤ 20 → z ∈ S → (∀ p ∈ S, z ≤ p) → 256 ∣ n.factorization z →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ z^n.factorization z+1 → z ≤ q ∧ 7681 ≤ q ∧ 512 ∣ q-1) → 
    ∀ t u q : ℕ, 7 ≤ t → Odd u → n.factorization z = 2^(t+1)*u →
    q.Prime → z < q → 7681 ≤ q → q ∣ z^(2^(t+1))+1 → q ∣ n →
    2^(t+2) ∣ q-1 → ¬ 2^(t+18) ∣ q-1 →
    (2^(t+17) ∣ padicValNat 2 n → ¬ q ∣ 2^padicValNat 2 n+1) →
    padicValNat q (z^(2^(t+1))+1) + padicValNat q u + padicValNat q (2^padicValNat 2 n+1)
      ≤ n.factorization q → q ∈ S → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 z
  by_cases hle : z ≤ 300
  · exact h1 z hle
  · exact h2 z (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
