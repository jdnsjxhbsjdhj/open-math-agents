import OMAReductions.R_oeis_a291150_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a291150_R1_H2_R1

open OMA.S_oeis_a291150

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (a n = 1 →
     n ∈ ({0, 1, 2, 3, 5, 7, 11, 14, 15, 21, 23, 35, 41, 43, 59, 71, 309, 435} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (a n = 1 →
     n ∈ ({0, 1, 2, 3, 5, 7, 11, 14, 15, 21, 23, 35, 41, 43, 59, 71, 309, 435} : Finset ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a291150_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a291150_R1_H2_R1
