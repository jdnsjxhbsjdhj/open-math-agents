import OMAReductions.R_oeis_a211200_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a211200_R1_H1_R1

def H1 : Prop :=
  ∀ p a : ℕ, p ≤ 300 → p.Prime → 5 ≤ p → 2 ≤ a → 55 ≤ p ^ a →
    ¬ OMA.S_oeis_a211200.IsRecordIndex (p ^ a)

def H2 : Prop :=
  ∀ p a : ℕ, 300 < p → p.Prime → 5 ≤ p → 2 ≤ a → 55 ≤ p ^ a →
    ¬ OMA.S_oeis_a211200.IsRecordIndex (p ^ a)

theorem main : H1 → H2 → OMA.R_oeis_a211200_R1.H1 := by
  intro h1 h2 p a
  by_cases hle : p ≤ 300
  · exact h1 p a hle
  · exact h2 p a (by omega)

end OMA.R_oeis_a211200_R1_H1_R1
