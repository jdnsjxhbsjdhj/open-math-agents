import OMAReductions.R_Erdos838_erdos_838_parts_ii_R1

/-!
Split tail 1 ≤ k at k = 301.
-/

namespace OMA.R_Erdos838_erdos_838_parts_ii_R1_H2_R1

open Filter EuclideanGeometry

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → ∃ p q N : ℕ, 1 ≤ q ∧ 4 ≤ N ∧ ∀ n ≥ N,
    (∀ P : Finset ℝ², P.card = n → NonTrilinear (P : Set ℝ²) →
      2 ^ (p * (Nat.log 2 n) ^ 2) ≤ (Erdos838.numConvexSubsets P) ^ q) ∧
    (∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
      (Erdos838.numConvexSubsets P) ^ (k * q) ≤ 2 ^ ((k * p + q) * (Nat.log 2 n) ^ 2))

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → ∃ p q N : ℕ, 1 ≤ q ∧ 4 ≤ N ∧ ∀ n ≥ N,
    (∀ P : Finset ℝ², P.card = n → NonTrilinear (P : Set ℝ²) →
      2 ^ (p * (Nat.log 2 n) ^ 2) ≤ (Erdos838.numConvexSubsets P) ^ q) ∧
    (∃ P : Finset ℝ², P.card = n ∧ NonTrilinear (P : Set ℝ²) ∧
      (Erdos838.numConvexSubsets P) ^ (k * q) ≤ 2 ^ ((k * p + q) * (Nat.log 2 n) ^ 2))

theorem main : H1 → H2 → OMA.R_Erdos838_erdos_838_parts_ii_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos838_erdos_838_parts_ii_R1_H2_R1
