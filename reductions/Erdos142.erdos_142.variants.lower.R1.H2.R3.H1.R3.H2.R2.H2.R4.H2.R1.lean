import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R4

/-!
Split tail 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R4_H2_R1

open Erdos142 Real

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ →
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ p : ℕ, p.Prime → 2 ^ k ≤ p → ∀ A : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ A) →
        0 < A.card →
        (∃ a d : ZMod p, d ≠ 0 ∧ ∃ M : ℕ, 1 ≤ M ∧ M ≤ p ∧
          (p : ℝ) ^ ((((A.card : ℝ) / (p : ℝ)) ^ k / (2 * ((k : ℝ) - 1))) ^ C₁) / 2 ≤ (M : ℝ) ∧
          ((Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A)).card ≤ Erdos142.r k M ∧
          (¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < k → b + i * e ∈ (Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A)) ∧
          ∃ φ : Polynomial ℝ, φ.natDegree ≤ k - 2 ∧
            (((A.card : ℝ) / (p : ℝ)) ^ k / (2 * ((k : ℝ) - 1))) ^ C₂ * (M : ℝ) ≤
              ‖∑ j ∈ Finset.range M,
                (Complex.ofReal ((if a + (j : ZMod p) * d ∈ A then (1 : ℝ) else 0) -
                  (A.card : ℝ) / (p : ℝ)) *
                  Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (φ.eval (j : ℝ))))‖) →
        (A.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∀ C₁ C₂ : ℝ, 0 < C₁ → 0 < C₂ →
    ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ p : ℕ, p.Prime → 2 ^ k ≤ p → ∀ A : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ A) →
        0 < A.card →
        (∃ a d : ZMod p, d ≠ 0 ∧ ∃ M : ℕ, 1 ≤ M ∧ M ≤ p ∧
          (p : ℝ) ^ ((((A.card : ℝ) / (p : ℝ)) ^ k / (2 * ((k : ℝ) - 1))) ^ C₁) / 2 ≤ (M : ℝ) ∧
          ((Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A)).card ≤ Erdos142.r k M ∧
          (¬ ∃ b e : ℕ, 0 < e ∧ ∀ i : ℕ, i < k → b + i * e ∈ (Finset.range M).filter (fun j : ℕ => a + (j : ZMod p) * d ∈ A)) ∧
          ∃ φ : Polynomial ℝ, φ.natDegree ≤ k - 2 ∧
            (((A.card : ℝ) / (p : ℝ)) ^ k / (2 * ((k : ℝ) - 1))) ^ C₂ * (M : ℝ) ≤
              ‖∑ j ∈ Finset.range M,
                (Complex.ofReal ((if a + (j : ZMod p) * d ∈ A then (1 : ℝ) else 0) -
                  (A.card : ℝ) / (p : ℝ)) *
                  Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (φ.eval (j : ℝ))))‖) →
        (A.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R4.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R2_H2_R4_H2_R1
