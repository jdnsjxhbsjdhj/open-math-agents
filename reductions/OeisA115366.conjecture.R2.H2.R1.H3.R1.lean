import OMAReductions.R_OeisA115366_conjecture_R2_H2_R1

/-!
Split H3 interval 0 < k at k = 300.
-/

namespace OMA.R_OeisA115366_conjecture_R2_H2_R1_H3_R1

open OeisA115366

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 177 * Nat.primeCounting' (10 ^ n) ≤ 100 * OeisA115366.a n

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, 177 * Nat.primeCounting' (10 ^ n) ≤ 100 * OeisA115366.a n

theorem main : H1 → H2 → OMA.R_OeisA115366_conjecture_R2_H2_R1.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA115366_conjecture_R2_H2_R1_H3_R1
