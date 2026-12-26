import OMAReductions.R_oeis_a143224_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a143224_R1_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ p k : ℕ, p ≤ 300 → p.Prime → Odd k → 3 ≤ k → 500 < (p ^ k).sqrt →
    ∃ q : ℕ, q.Prime ∧ (p ^ k).sqrt ^ 2 < q ∧ q < ((p ^ k).sqrt + 1) ^ 2

def H2 : Prop :=
  ∀ p k : ℕ, 300 < p → p.Prime → Odd k → 3 ≤ k → 500 < (p ^ k).sqrt →
    ∃ q : ℕ, q.Prime ∧ (p ^ k).sqrt ^ 2 < q ∧ q < ((p ^ k).sqrt + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a143224_R1_H2_R1.H2 := by
  intro h1 h2 p k
  by_cases hle : p ≤ 300
  · exact h1 p k hle
  · exact h2 p k (by omega)

end OMA.R_oeis_a143224_R1_H2_R1_H2_R1
