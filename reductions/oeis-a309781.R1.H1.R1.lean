import OMAReductions.R_oeis_a309781_R1

/-!
Split H1 interval 3 ≤ n at n = 303.
-/

namespace OMA.R_oeis_a309781_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 303 → Squarefree (OMA.S_oeis_a309781.a n)

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → Squarefree (OMA.S_oeis_a309781.a n)

theorem main : H1 → H2 → OMA.R_oeis_a309781_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a309781_R1_H1_R1
