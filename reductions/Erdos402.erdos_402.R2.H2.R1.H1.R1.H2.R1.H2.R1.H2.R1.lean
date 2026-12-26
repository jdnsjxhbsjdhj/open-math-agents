import OMAReductions.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Split tail 1700149 < x at x = 1701149.
-/

namespace OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ x : ℕ, 1700149 < x → x ≤ 1701149 → x ≤ 4440000000000 → ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ x ≤ r + 651

def H2 : Prop :=
  ∀ x : ℕ, 1701149 < x → x ≤ 4440000000000 → ∃ r : ℕ, r.Prime ∧ r ≤ x ∧ x ≤ r + 651

theorem main : H1 → H2 → OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 x hlo
  by_cases hle : x ≤ 1701149
  · exact h1 x hlo hle
  · exact h2 x (by omega)

end OMA.R_Erdos402_erdos_402_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
