import OMAReductions.R_OeisA218656_conjecture_3_R1_H2_R1

/-!
Split H1 interval 64 < n at n = 364.
-/

namespace OMA.R_OeisA218656_conjecture_3_R1_H2_R1_H1_R1

open Classical

def H1 : Prop :=
  ∀ n : ℕ, 64 < n → n ≤ 364 → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x.Coprime (2*n+1) ∧
      Nat.Prime (x^8+(2*n+1-x)^8)

def H2 : Prop :=
  ∀ n : ℕ, 364 < n → ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ x.Coprime (2*n+1) ∧
      Nat.Prime (x^8+(2*n+1-x)^8)

theorem main : H1 → H2 → OMA.R_OeisA218656_conjecture_3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 364
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA218656_conjecture_3_R1_H2_R1_H1_R1
