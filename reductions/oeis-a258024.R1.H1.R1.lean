import OMAReductions.R_oeis_a258024_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a258024_R1_H1_R1

open OMA.S_oeis_a258024

def H1 : Prop :=
  ∀ n i : ℕ, n ≤ 300 → g (g^[i] (n : ℤ)) = g^[i] (n : ℤ) →
    g^[i] (n : ℤ) = 0 ∨ g^[i] (n : ℤ) = 1

def H2 : Prop :=
  ∀ n i : ℕ, 300 < n → g (g^[i] (n : ℤ)) = g^[i] (n : ℤ) →
    g^[i] (n : ℤ) = 0 ∨ g^[i] (n : ℤ) = 1

theorem main : H1 → H2 → OMA.R_oeis_a258024_R1.H1 := by
  intro h1 h2 n i
  by_cases hle : n ≤ 300
  · exact h1 n i hle
  · exact h2 n i (by omega)

end OMA.R_oeis_a258024_R1_H1_R1
