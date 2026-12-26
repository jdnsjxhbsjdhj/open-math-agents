import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1

/-!
Split tail 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ C₁ c₁ ε : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ (p : ℕ) [Fact p.Prime], (8 * k) ^ 3 < p → ∀ B : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ B) →
      (8 * k) ^ 3 * p ^ 2 < B.card ^ 3 →
      B.card * (B.card - 1) ≤ p * (B.filter (fun y => y + 1 ∈ B)).card →
      (∀ y : ZMod p, ¬ ∀ i : ℕ, i < k - 1 → y + (i : ZMod p) ∈ B.filter (fun z => z + 1 ∈ B)) →
      (∃ h₂ : ZMod p, (∀ j : ℕ, j < k → h₂ ≠ (j : ZMod p) ∧ h₂ ≠ -(j : ZMod p)) ∧
        B.card ^ 3 ≤ 3 * p ^ 2 * (B.filter (fun y => y + 1 ∈ B ∧ y + h₂ ∈ B)).card) →
      (B.card : ℝ) ≤ C₁ * (p : ℝ) * Real.exp (-c₁ * Real.log (p : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ C₁ c₁ ε : ℝ, 0 < C₁ ∧ 0 < c₁ ∧ 0 < ε ∧ ε ≤ 1 ∧
    ∀ (p : ℕ) [Fact p.Prime], (8 * k) ^ 3 < p → ∀ B : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ B) →
      (8 * k) ^ 3 * p ^ 2 < B.card ^ 3 →
      B.card * (B.card - 1) ≤ p * (B.filter (fun y => y + 1 ∈ B)).card →
      (∀ y : ZMod p, ¬ ∀ i : ℕ, i < k - 1 → y + (i : ZMod p) ∈ B.filter (fun z => z + 1 ∈ B)) →
      (∃ h₂ : ZMod p, (∀ j : ℕ, j < k → h₂ ≠ (j : ZMod p) ∧ h₂ ≠ -(j : ZMod p)) ∧
        B.card ^ 3 ≤ 3 * p ^ 2 * (B.filter (fun y => y + 1 ∈ B ∧ y + h₂ ∈ B)).card) →
      (B.card : ℝ) ≤ C₁ * (p : ℝ) * Real.exp (-c₁ * Real.log (p : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R4_H2_R1_H2_R1
