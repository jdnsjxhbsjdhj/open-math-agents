import OMAReductions.R_oeis_a383047_R1

/-!
Split H1 interval 2 ≤ d at d = 302.
-/

namespace OMA.R_oeis_a383047_R1_H1_R1

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 302 → Squarefree d →
    (∃ X Y : OMA.S_oeis_a383047.quadraticField d, Y ^ 2 = X ^ 3 - 432 ∧ X ≠ 12) →
      OMA.S_oeis_a383047.CountsAgree d

def H2 : Prop :=
  ∀ d : ℕ, 302 < d → Squarefree d →
    (∃ X Y : OMA.S_oeis_a383047.quadraticField d, Y ^ 2 = X ^ 3 - 432 ∧ X ≠ 12) →
      OMA.S_oeis_a383047.CountsAgree d

theorem main : H1 → H2 → OMA.R_oeis_a383047_R1.H1 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 302
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_oeis_a383047_R1_H1_R1
