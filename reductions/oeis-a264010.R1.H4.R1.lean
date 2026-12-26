import OMAReductions.R_oeis_a264010_R1

/-!
Split H4 interval 7 < n at n = 307.
-/

namespace OMA.R_oeis_a264010_R1_H4_R1

open OMA.S_oeis_a264010

def H1 : Prop :=
  ∀ n : ℕ, 7 < n → n ≤ 307 → ∃ x y z : ℕ, PP y ∧ PP z ∧
          x * (x + 1) + y * (y + 1) / 2 + 3 * (z * (z + 1) / 2) = n

def H2 : Prop :=
  ∀ n : ℕ, 307 < n → ∃ x y z : ℕ, PP y ∧ PP z ∧
          x * (x + 1) + y * (y + 1) / 2 + 3 * (z * (z + 1) / 2) = n

theorem main : H1 → H2 → OMA.R_oeis_a264010_R1.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 307
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a264010_R1_H4_R1
