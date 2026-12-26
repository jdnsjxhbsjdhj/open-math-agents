import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H1_R1

/-!
Split tail 5 ≤ k at k = 305.
-/

namespace OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H1_R1_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k → k ≤ 305 → ∃ v ≥ 2, ∀ u : ℕ, ∃ T : ℕ, ∀ N ≥ T,
    let W := (Finset.range N).filter fun n =>
      k < n ∧ (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ v ≤ n
    ∀ B : Finset ℕ, B ⊆ W →
      (∀ n ∈ B, ∃ p : ℕ, p.Prime ∧ 2 * k < p ∧ n < p ^ u ∧
        (∃ i ≤ k, p ∣ n - i) ∧
        ∀ j ≥ 2, j ≤ Nat.log p (2 * n) → 2 * (n % p ^ j) < p ^ j) →
      2 * B.card ≤ W.card

def H2 : Prop :=
  ∀ k : ℕ, 305 < k → ∃ v ≥ 2, ∀ u : ℕ, ∃ T : ℕ, ∀ N ≥ T,
    let W := (Finset.range N).filter fun n =>
      k < n ∧ (2 * k).factorial ^ (k + 1) ∣ n + 1 ∧
      ∀ i ≤ k, ∀ p : ℕ, p.Prime → p ∣ n - i → p ^ v ≤ n
    ∀ B : Finset ℕ, B ⊆ W →
      (∀ n ∈ B, ∃ p : ℕ, p.Prime ∧ 2 * k < p ∧ n < p ^ u ∧
        (∃ i ≤ k, p ∣ n - i) ∧
        ∀ j ≥ 2, j ≤ Nat.log p (2 * n) → 2 * (n % p ^ j) < p ^ j) →
      2 * B.card ≤ W.card

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 305
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R3_H1_R2_H1_R1_H2_R1
