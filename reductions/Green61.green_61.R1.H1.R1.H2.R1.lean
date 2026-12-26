import OMAReductions.R_Green61_green_61_R1_H1_R1

/-!
Split tail 2 ≤ k at k = 10.
-/

namespace OMA.R_Green61_green_61_R1_H1_R1_H2_R1

open Filter Pointwise

def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → k ≤ 10 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Finset ℕ), (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → n ^ (k - 1) ≤ A.card ^ k

def H2 : Prop :=
  ∀ k : ℕ, 10 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Finset ℕ), (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → n ^ (k - 1) ≤ A.card ^ k

theorem main : H1 → H2 → OMA.R_Green61_green_61_R1_H1_R1.H2 := by
  intro h1 h2 k hk
  by_cases hle : k ≤ 10
  · exact h1 k hk hle
  · exact h2 k (by omega)

end OMA.R_Green61_green_61_R1_H1_R1_H2_R1
