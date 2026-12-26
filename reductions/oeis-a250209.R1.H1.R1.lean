import OMAReductions.R_oeis_a250209_R1

/-!
Split H1 interval 6 ≤ r at r = 306.
-/

namespace OMA.R_oeis_a250209_R1_H1_R1

def H1 : Prop :=
  ∀ r : ℕ, 6 ≤ r → r ≤ 306 → ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * 2 ^ r)

def H2 : Prop :=
  ∀ r : ℕ, 306 < r → ∃ k : ℕ, 0 < k ∧ OMA.S_oeis_a250209.InA072226 (k * 2 ^ r)

theorem main : H1 → H2 → OMA.R_oeis_a250209_R1.H1 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 306
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_oeis_a250209_R1_H1_R1
