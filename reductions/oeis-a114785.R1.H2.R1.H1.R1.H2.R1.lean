import OMAReductions.R_oeis_a114785_R1_H2_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a114785 (prefixed prime)

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → p.Prime → prime 100 < p → q.Prime → p < q →
    ∃ k : ℕ, 0 < k ∧ k ≤ q.factorial ∧ (prefixed k p).Coprime q.factorial

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p.Prime → prime 100 < p → q.Prime → p < q →
    ∃ k : ℕ, 0 < k ∧ k ≤ q.factorial ∧ (prefixed k p).Coprime q.factorial

theorem main : H1 → H2 → OMA.R_oeis_a114785_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_oeis_a114785_R1_H2_R1_H1_R1_H2_R1
