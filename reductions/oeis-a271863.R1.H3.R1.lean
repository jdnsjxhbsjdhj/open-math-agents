import OMAReductions.R_oeis_a271863_R1

/-!
Split H3 interval 0 < m at m = 300.
-/

namespace OMA.R_oeis_a271863_R1_H3_R1

open OMA.S_oeis_a271863

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → ∃ i, a i = m

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∃ i, a i = m

theorem main : H1 → H2 → OMA.R_oeis_a271863_R1.H3 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a271863_R1_H3_R1
