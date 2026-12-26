import OMAReductions.R_oeis_a372128_R2

/-!
Split tail 0 < m at m = 300.
-/

namespace OMA.R_oeis_a372128_R2_H2_R1

open OMA.S_oeis_a372128

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → (∀ z : ℕ, m < z → (z ||| m) = z → ∃ k, a (k + 1) = z) →
    ∃ i, a (i + 1) = m

-- History and greedy-choice lemmas adapted from the merged reduction R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/170873

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → (∀ z : ℕ, m < z → (z ||| m) = z → ∃ k, a (k + 1) = z) →
    ∃ i, a (i + 1) = m

-- History and greedy-choice lemmas adapted from the merged reduction R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/170873

theorem main : H1 → H2 → OMA.R_oeis_a372128_R2.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a372128_R2_H2_R1
