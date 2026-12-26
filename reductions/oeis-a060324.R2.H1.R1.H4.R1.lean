import OMAReductions.R_oeis_a060324_R2_H1_R1

/-!
Split H4 interval 11000 < n at n = 12000.
-/

namespace OMA.R_oeis_a060324_R2_H1_R1_H4_R1

def H1 : Prop :=
  ∀ n : ℕ, 11000 < n → n ≤ 12000 → Even n → ∃ q : ℕ, OMA.S_oeis_a060324.Good n q

def H2 : Prop :=
  ∀ n : ℕ, 12000 < n → Even n → ∃ q : ℕ, OMA.S_oeis_a060324.Good n q

theorem main : H1 → H2 → OMA.R_oeis_a060324_R2_H1_R1.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 12000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a060324_R2_H1_R1_H4_R1
