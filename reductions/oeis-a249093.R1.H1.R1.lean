import OMAReductions.R_oeis_a249093_R1

/-!
Split H1 at r = 300.
-/

namespace OMA.R_oeis_a249093_R1_H1_R1

open OMA.S_oeis_a249093

def H1 : Prop :=
  ∀ r : ℕ, r ≤ 300 → ∃ n : ℕ, 2 ≤ n ∧ ∀ i, 0 < i → i ≤ r → kol (n + i - 1) = kol i

def H2 : Prop :=
  ∀ r : ℕ, 300 < r → ∃ n : ℕ, 2 ≤ n ∧ ∀ i, 0 < i → i ≤ r → kol (n + i - 1) = kol i

theorem main : H1 → H2 → OMA.R_oeis_a249093_R1.H1 := by
  intro h1 h2 r
  by_cases hle : r ≤ 300
  · exact h1 r hle
  · exact h2 r (by omega)

end OMA.R_oeis_a249093_R1_H1_R1
