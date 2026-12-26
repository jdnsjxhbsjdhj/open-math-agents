import OMAReductions.R_oeis_a301743_R1

namespace OMA.R_oeis_a301743_R1_H2_R1

open OMA.S_oeis_a301743

/-- Base target `m = 1`: the lexicographically earliest valid stream always begins with `a 0 = 1`. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a → ∀ N : ℕ,
    (∀ i < N, a i ≠ 1) →
    ∃ n, N ≤ n ∧ ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = 1

/-- Remaining missing-value targets `1 < m`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsLexEarliest a → Valid a → ∀ m N : ℕ, 1 < m →
    (∀ j, 0 < j → j < m → ∃ i < N, a i = j) →
    (∀ i < N, a i ≠ m) →
    ∃ n, N ≤ n ∧ ∃ f : ℕ → ℕ, Valid f ∧ (∀ i < n, f i = a i) ∧ f n = m

theorem main : H1 → H2 → OMA.R_oeis_a301743_R1.H2 := by
  intro h1 h2 a ha hv m N hm hcov hmiss
  by_cases hm1 : m = 1
  · subst hm1
    exact h1 a ha hv N hmiss
  · exact h2 a ha hv m N (by omega) hcov hmiss

end OMA.R_oeis_a301743_R1_H2_R1
