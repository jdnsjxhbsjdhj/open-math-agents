import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R1

/-!
Split H2 at k₀ = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k₀ j : ℕ, k₀ ≤ 300 → 2 ≤ k₀ → 2 ≤ j → 2 ^ (k₀ - 1) < 3 ^ j →
    (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((8388608 : ℚ) / 5803245) *
        min (((3 : ℚ) / 2) ^ (j - 1))
          (∏ t ∈ Finset.Icc 1 (j - 1), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ a → Odd a → a.factorization 3 ≤ j - 1 →
      Squarefree (ordCompl[3] (2 ^ a + 1)) →
      1 ≤ S'.card → S'.card ≤ a + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p →
      (S'.filter (fun p => (∀ q ∈ (1 + p).primeFactors, q = 2 ∨ q % 3 = 1) ∧
        (1 + p).primeFactors ≠ {2})).card ≤ M

def H2 : Prop :=
  ∀ k₀ j : ℕ, 300 < k₀ → 2 ≤ k₀ → 2 ≤ j → 2 ^ (k₀ - 1) < 3 ^ j →
    (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((8388608 : ℚ) / 5803245) *
        min (((3 : ℚ) / 2) ^ (j - 1))
          (∏ t ∈ Finset.Icc 1 (j - 1), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ a → Odd a → a.factorization 3 ≤ j - 1 →
      Squarefree (ordCompl[3] (2 ^ a + 1)) →
      1 ≤ S'.card → S'.card ≤ a + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p →
      (S'.filter (fun p => (∀ q ∈ (1 + p).primeFactors, q = 2 ∨ q % 3 = 1) ∧
        (1 + p).primeFactors ≠ {2})).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R1.H2 := by
  intro h1 h2 k₀ j
  by_cases hle : k₀ ≤ 300
  · exact h1 k₀ j hle
  · exact h2 k₀ j (by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R1_H2_R1
