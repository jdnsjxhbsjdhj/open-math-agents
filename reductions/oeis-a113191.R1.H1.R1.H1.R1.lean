import OMAReductions.R_oeis_a113191_R1_H1_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a113191_R1_H1_R1_H1_R1

open OMA.S_oeis_a113191 (lucas)

def H1 : Prop :=
  ∀ k a : ℕ, k ≤ 300 → k % 12 ≠ 0 → k % 12 ≠ 3 → k % 12 ≠ 6 → ¬ IsSquare a →
    lucas k ≠ a ^ 3

def H2 : Prop :=
  ∀ k a : ℕ, 300 < k → k % 12 ≠ 0 → k % 12 ≠ 3 → k % 12 ≠ 6 → ¬ IsSquare a →
    lucas k ≠ a ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a113191_R1_H1_R1.H1 := by
  intro h1 h2 k a
  by_cases hle : k ≤ 300
  · exact h1 k a hle
  · exact h2 k a (by omega)

end OMA.R_oeis_a113191_R1_H1_R1_H1_R1
