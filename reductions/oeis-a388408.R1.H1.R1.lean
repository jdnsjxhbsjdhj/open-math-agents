import OMAReductions.R_oeis_a388408_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a388408_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → k ≠ 2 →
    ¬ (_root_.OMA.S_oeis_a388408.IsTerm k ∧ _root_.OMA.S_oeis_a388408.IsTermMinus k)

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k ≠ 2 →
    ¬ (_root_.OMA.S_oeis_a388408.IsTerm k ∧ _root_.OMA.S_oeis_a388408.IsTermMinus k)

theorem main : H1 → H2 → OMA.R_oeis_a388408_R1.H1 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a388408_R1_H1_R1
