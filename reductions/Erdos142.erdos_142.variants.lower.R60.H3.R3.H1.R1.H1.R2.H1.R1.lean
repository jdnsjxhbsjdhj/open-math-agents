import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R2

/-!
Split H1 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R2_H1_R1

open Real

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → (k % 7 = 5 ∨ k % 7 = 6) →
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ N : ℕ, ∀ A : Finset ℕ,
      A ⊆ Finset.range N →
      D * (N + 1 : ℝ) < A.card * log ((N : ℝ) + 2) ^ (1 + δ) →
      (N + 1) * (Nat.sqrt N + 1) ≤
        (((Finset.range N).product (Finset.range N)).filter
          (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → (k % 7 = 5 ∨ k % 7 = 6) →
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ N : ℕ, ∀ A : Finset ℕ,
      A ⊆ Finset.range N →
      D * (N + 1 : ℝ) < A.card * log ((N : ℝ) + 2) ^ (1 + δ) →
      (N + 1) * (Nat.sqrt N + 1) ≤
        (((Finset.range N).product (Finset.range N)).filter
          (fun p => ∀ i ∈ Finset.range k, p.1 + i * p.2 ∈ A)).card

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R2.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H3_R3_H1_R1_H1_R2_H1_R1
