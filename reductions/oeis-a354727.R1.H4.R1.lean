import OMAReductions.R_oeis_a354727_R1

/-!
Split H4 interval 1 ≤ n at n = 301.
-/

namespace OMA.R_oeis_a354727_R1_H4_R1

open OMA.S_oeis_a354727

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → a n = n → n ∈ ({1, 2, 15, 32, 100, 115, 300, 720} : Finset ℕ)

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → a n = n → n ∈ ({1, 2, 15, 32, 100, 115, 300, 720} : Finset ℕ)

theorem main : H1 → H2 → OMA.R_oeis_a354727_R1.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a354727_R1_H4_R1
