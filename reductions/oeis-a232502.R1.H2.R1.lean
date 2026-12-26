import OMAReductions.R_oeis_a232502_R1

/-!
Split H2 interval 1 ≤ n at n = 301.
-/

namespace OMA.R_oeis_a232502_R1_H2_R1

open OMA.S_oeis_a232502

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → (a n = 1 ↔ n ∈ ({5, 6, 7, 9, 11, 14, 17, 21, 34, 43} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → (a n = 1 ↔ n ∈ ({5, 6, 7, 9, 11, 14, 17, 21, 34, 43} : Finset ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a232502_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a232502_R1_H2_R1
