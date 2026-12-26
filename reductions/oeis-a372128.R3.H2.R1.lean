import OMAReductions.R_oeis_a372128_R3

/-!
Split H2 at h = 300.
-/

namespace OMA.R_oeis_a372128_R3_H2_R1

open OMA.S_oeis_a372128

def H1 : Prop :=
  ∀ h : ℕ, h ≤ 300 → ∃ c K : ℕ, 0 < c ∧
    ∀ k s : ℕ, K ≤ k → 2*k ≤ 2^s →
      ∃ D : Finset ℕ, k ≤ c * D.card ∧
        ∀ u ∈ D, k ≤ u ∧ u < 2*k ∧
          ∀ i : ℕ, a (i+1) = 2^s+u →
            (a (i+1)).testBit h = false ∧ (a (2*i+2)).testBit h = false

-- History and greedy-choice lemmas adapted from the merged reduction R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/170873

def H2 : Prop :=
  ∀ h : ℕ, 300 < h → ∃ c K : ℕ, 0 < c ∧
    ∀ k s : ℕ, K ≤ k → 2*k ≤ 2^s →
      ∃ D : Finset ℕ, k ≤ c * D.card ∧
        ∀ u ∈ D, k ≤ u ∧ u < 2*k ∧
          ∀ i : ℕ, a (i+1) = 2^s+u →
            (a (i+1)).testBit h = false ∧ (a (2*i+2)).testBit h = false

-- History and greedy-choice lemmas adapted from the merged reduction R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/170873

theorem main : H1 → H2 → OMA.R_oeis_a372128_R3.H2 := by
  intro h1 h2 h
  by_cases hle : h ≤ 300
  · exact h1 h hle
  · exact h2 h (by omega)

end OMA.R_oeis_a372128_R3_H2_R1
