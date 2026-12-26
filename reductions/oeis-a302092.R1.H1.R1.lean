import OMAReductions.R_oeis_a302092_R1

/-!
Split H1 at x = 300.
-/

namespace OMA.R_oeis_a302092_R1_H1_R1

def H1 : Prop :=
  ∀ x : ℕ, x ≤ 300 → ((∃ n, _root_.OMA.S_oeis_a302092.a n = x) ∧
    _root_.OMA.S_oeis_a302092.IsSemiprime x) → x = 4 ∨ x = 25

def H2 : Prop :=
  ∀ x : ℕ, 300 < x → ((∃ n, _root_.OMA.S_oeis_a302092.a n = x) ∧
    _root_.OMA.S_oeis_a302092.IsSemiprime x) → x = 4 ∨ x = 25

theorem main : H1 → H2 → OMA.R_oeis_a302092_R1.H1 := by
  intro h1 h2 x
  by_cases hle : x ≤ 300
  · exact h1 x hle
  · exact h2 x (by omega)

end OMA.R_oeis_a302092_R1_H1_R1
