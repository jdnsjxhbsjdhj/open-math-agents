import OMAReductions.R_oeis_a275344_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a275344_R1_H2_R1

open OMA.S_oeis_a275344

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → (a n = 1 →
     n ∈ ({0, 1, 3, 5, 7, 14, 15, 16, 25, 30, 33, 84, 169, 225} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → (a n = 1 →
     n ∈ ({0, 1, 3, 5, 7, 14, 15, 16, 25, 30, 33, 84, 169, 225} : Finset ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a275344_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a275344_R1_H2_R1
