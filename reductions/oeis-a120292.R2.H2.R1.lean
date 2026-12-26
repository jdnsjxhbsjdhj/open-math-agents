import OMAReductions.R_oeis_a120292_R2

/-!
Split H2 at q = 300.
-/

namespace OMA.R_oeis_a120292_R2_H2_R1

open OMA.S_oeis_a120292 Matrix

def H1 : Prop :=
  ∀ q k : ℕ, q ≤ 300 → q.Prime → Odd q → 2 ≤ k →
    ∃ s : Finset ℕ, s.card = k ∧
      ∀ p ∈ s, p.Prime ∧ q ∣ p + 1 ∧ (p + 1) ^ 2 ≤ 8 * q ^ (k + 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a120292.R1.lean#L19-L49 (via LTS Wiki)

def H2 : Prop :=
  ∀ q k : ℕ, 300 < q → q.Prime → Odd q → 2 ≤ k →
    ∃ s : Finset ℕ, s.card = k ∧
      ∀ p ∈ s, p.Prime ∧ q ∣ p + 1 ∧ (p + 1) ^ 2 ≤ 8 * q ^ (k + 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a120292.R1.lean#L19-L49 (via LTS Wiki)

theorem main : H1 → H2 → OMA.R_oeis_a120292_R2.H2 := by
  intro h1 h2 q k
  by_cases hle : q ≤ 300
  · exact h1 q k hle
  · exact h2 q k (by omega)

end OMA.R_oeis_a120292_R2_H2_R1
