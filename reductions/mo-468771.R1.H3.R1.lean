import OMAReductions.R_mo_468771_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_mo_468771_R1_H3_R1

open OMA.S_mo_468771

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 36 = 35 → ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 36 = 35 → ¬ (Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2))

theorem main : H1 → H2 → OMA.R_mo_468771_R1.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_mo_468771_R1_H3_R1
