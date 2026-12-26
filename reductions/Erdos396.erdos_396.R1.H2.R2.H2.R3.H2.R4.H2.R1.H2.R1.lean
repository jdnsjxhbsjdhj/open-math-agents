import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1

/-!
Split H2 at K₁ = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ K₁ : ℕ, K₁ ≤ 300 → ∃ D : ℕ,
      ∀ k : ℕ,
      5 ≤ k →
      k ≤ K₁ →
      0 < D ∧ ∀ N : ℕ, ∃ X ≥ N,
    X ≤ D * ((range X).filter (fun n => k < n ∧ ∀ i ∈ range (k + 1),
      (n - i).primeFactors ⊆ (Nat.centralBinom (n - i)).primeFactors)).card

def H2 : Prop :=
  ∀ K₁ : ℕ, 300 < K₁ → ∃ D : ℕ,
      ∀ k : ℕ,
      5 ≤ k →
      k ≤ K₁ →
      0 < D ∧ ∀ N : ℕ, ∃ X ≥ N,
    X ≤ D * ((range X).filter (fun n => k < n ∧ ∀ i ∈ range (k + 1),
      (n - i).primeFactors ⊆ (Nat.centralBinom (n - i)).primeFactors)).card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1.H2 := by
  intro h1 h2 K₁
  by_cases hle : K₁ ≤ 300
  · exact h1 K₁ hle
  · exact h2 K₁ (by omega)

end OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R4_H2_R1_H2_R1
