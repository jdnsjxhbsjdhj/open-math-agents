import OMAReductions.R_oeis_a071621_R1

/-!
Split H1 at r = 300.
-/

namespace OMA.R_oeis_a071621_R1_H1_R1

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → r.Prime → 17 < r → _root_.OMA.S_oeis_a071621.IsRepresentable r

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → r.Prime → 17 < r → _root_.OMA.S_oeis_a071621.IsRepresentable r

theorem main : H1 → H2 → OMA.R_oeis_a071621_R1.H1 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_oeis_a071621_R1_H1_R1
