import OMAReductions.R_arxiv_2608_27718_R1

/-!
Split H1 interval 0 < k at k = 300.
-/

namespace OMA.R_arxiv_2608_27718_R1_H1_R1

open scoped BigOperators
open OMA.S_arxiv_2608_27718

def H1 : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ 300 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset (ℕ × ℕ), S.card ^ k ≤ n ∧
      ∀ σ : SymmetricGroup n, ZeroFree (ConjClasses.mk σ) →
        (∀ m ∈ σ.cycleType, m = 2 ∨ m = 3) ∧
        (σ.cycleType.count 2, σ.cycleType.count 3) ∈ S

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∃ S : Finset (ℕ × ℕ), S.card ^ k ≤ n ∧
      ∀ σ : SymmetricGroup n, ZeroFree (ConjClasses.mk σ) →
        (∀ m ∈ σ.cycleType, m = 2 ∨ m = 3) ∧
        (σ.cycleType.count 2, σ.cycleType.count 3) ∈ S

theorem main : H1 → H2 → OMA.R_arxiv_2608_27718_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 300
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_arxiv_2608_27718_R1_H1_R1
