import OMAReductions.R_oeis_a383047_R1

/-!
Split tail 2 ≤ d at d = 302.
-/

namespace OMA.R_oeis_a383047_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → d ≤ 302 → Squarefree d →
    OMA.S_oeis_a383047.CountsAgree d →
      ∃ X Y : OMA.S_oeis_a383047.quadraticField d, Y ^ 2 = X ^ 3 - 432 ∧ X ≠ 12

def H2 : Prop :=
  ∀ d : ℕ, 302 < d → Squarefree d →
    OMA.S_oeis_a383047.CountsAgree d →
      ∃ X Y : OMA.S_oeis_a383047.quadraticField d, Y ^ 2 = X ^ 3 - 432 ∧ X ≠ 12

theorem main : H1 → H2 → OMA.R_oeis_a383047_R1.H2 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 302
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_oeis_a383047_R1_H2_R1
