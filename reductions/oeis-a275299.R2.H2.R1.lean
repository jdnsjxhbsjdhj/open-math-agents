import OMAReductions.R_oeis_a275299_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a275299_R2_H2_R1

open OMA.S_oeis_a275299

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → 0 < a n ∧ (a n = 1 →
    n ∈ ({0, 5, 8, 20, 24, 59, 71, 79, 119, 184, 575, 743, 764, 1471, 2759} : Finset ℕ))

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → 0 < a n ∧ (a n = 1 →
    n ∈ ({0, 5, 8, 20, 24, 59, 71, 79, 119, 184, 575, 743, 764, 1471, 2759} : Finset ℕ))

theorem main : H1 → H2 → OMA.R_oeis_a275299_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a275299_R2_H2_R1
