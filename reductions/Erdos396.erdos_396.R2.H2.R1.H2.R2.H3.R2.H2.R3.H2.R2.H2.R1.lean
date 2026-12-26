import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2_H2_R1

open Finset Classical

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → ∃ L B₀ : ℕ, 0 < L ∧ 2 * k ≤ B₀ ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ C : ℕ, 2 ≤ C → ∃ H : ℕ, ∀ m ≥ H,
      ∃ I : Finset ℕ, I ⊆ range (4 ^ m) ∧
        (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p →
          p ∣ (M * (t + 1) - 1).descFactorial (k + 1) → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
        (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → p < 2 ^ (m - m / C) →
          p ^ 2 ≤ M * (t + 1) - 1 →
          p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
          p ∣ Nat.centralBinom (M * (t + 1) - 1)) ∧
        ((range (4 ^ m)).filter (fun t => ∀ p : ℕ, p.Prime → B < p →
          p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
          p ^ 2 ≤ 2 * (M * (t + 1) - 1))).card ≤ L * I.card

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ L B₀ : ℕ, 0 < L ∧ 2 * k ≤ B₀ ∧ ∀ B ≥ B₀, 2 ≤ B → k < B →
    ∀ M : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∀ C : ℕ, 2 ≤ C → ∃ H : ℕ, ∀ m ≥ H,
      ∃ I : Finset ℕ, I ⊆ range (4 ^ m) ∧
        (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p →
          p ∣ (M * (t + 1) - 1).descFactorial (k + 1) → p ^ 2 ≤ 2 * (M * (t + 1) - 1)) ∧
        (∀ t ∈ I, ∀ p : ℕ, p.Prime → B < p → p < 2 ^ (m - m / C) →
          p ^ 2 ≤ M * (t + 1) - 1 →
          p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
          p ∣ Nat.centralBinom (M * (t + 1) - 1)) ∧
        ((range (4 ^ m)).filter (fun t => ∀ p : ℕ, p.Prime → B < p →
          p ∣ (M * (t + 1) - 1).descFactorial (k + 1) →
          p ^ 2 ≤ 2 * (M * (t + 1) - 1))).card ≤ L * I.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H2_R3_H2_R2_H2_R1
