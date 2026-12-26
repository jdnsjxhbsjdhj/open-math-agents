import OMAReductions.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1

/-!
Split H1 interval 10726905042 ≤ x at x = 14593816521.
-/

namespace OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1_H1_R1

def H1 : Prop :=
  ∀ x : ℕ, 10726905042 ≤ x → x ≤ 14593816521 → x ≤ 18460728000 →
    ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ 28314000*(x-r) ≤ x

def H2 : Prop :=
  ∀ x : ℕ, 14593816521 < x → x ≤ 18460728000 →
    ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ 28314000*(x-r) ≤ x

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 x hlo
  by_cases hle : x ≤ 14593816521
  · exact h1 x hlo hle
  · exact h2 x (by omega)

end OMA.R_Erdos402_erdos_402_variants_equality_R1_H1_R1_H2_R1_H4_R1_H1_R1
