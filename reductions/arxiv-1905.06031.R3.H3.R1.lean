import OMAReductions.R_arxiv_1905_06031_R3

/-!
Split H3 interval 4 ≤ k at k = 304.
-/

namespace OMA.R_arxiv_1905_06031_R3_H3_R1

open OMA.S_arxiv_1905_06031 Finset
open scoped Classical

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m k →
    ∀ S : Finset (MEdge m), ∀ d : ℕ, 3 ≤ d → d % 2 = 1 →
    (∀ v, #{e ∈ S | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ d) →
    (¬ ∃ b : ℕ, 0 < b ∧ b < d ∧ ∃ T ⊆ S,
      (∀ v, #{e ∈ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ b) ∧
      (∀ v, #{e ∈ S \ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ d - b)) →
    ∃ f : MEdge m → ℕ, (∀ e ∈ S, f e < 3*(k-2)*d/2) ∧
      ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e'

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∀ (n : ℕ) (m : Fin n → Fin n → ℕ),
    (∀ a b, m a b = m b a) → (∀ a, m a a = 0) → ¬ HasKMinor m k →
    ∀ S : Finset (MEdge m), ∀ d : ℕ, 3 ≤ d → d % 2 = 1 →
    (∀ v, #{e ∈ S | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ d) →
    (¬ ∃ b : ℕ, 0 < b ∧ b < d ∧ ∃ T ⊆ S,
      (∀ v, #{e ∈ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ b) ∧
      (∀ v, #{e ∈ S \ T | e.val.1.1 = v ∨ e.val.1.2 = v} ≤ d - b)) →
    ∃ f : MEdge m → ℕ, (∀ e ∈ S, f e < 3*(k-2)*d/2) ∧
      ∀ e ∈ S, ∀ e' ∈ S, e ≠ e' → Conflict m e e' → f e ≠ f e'

theorem main : H1 → H2 → OMA.R_arxiv_1905_06031_R3.H3 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_arxiv_1905_06031_R3_H3_R1
