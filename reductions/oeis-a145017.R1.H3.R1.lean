import OMAReductions.R_oeis_a145017_R1

/-!
Split H3 at a = 300.
-/

namespace OMA.R_oeis_a145017_R1_H3_R1

open OMA.S_oeis_a145017

def H1 : Prop :=
  ∀ a b N : ℕ, a ≤ 300 → 0 < a → ∃ c d : ℕ,
    N < c^2+d^2 ∧ (c^2+d^2).Prime ∧ (c^2+d^2)%4 = 1 ∧
    b*c ≤ a*d ∧ (a*d-b*c)^4 ≤ c^2+d^2

def H2 : Prop :=
  ∀ a b N : ℕ, 300 < a → 0 < a → ∃ c d : ℕ,
    N < c^2+d^2 ∧ (c^2+d^2).Prime ∧ (c^2+d^2)%4 = 1 ∧
    b*c ≤ a*d ∧ (a*d-b*c)^4 ≤ c^2+d^2

theorem main : H1 → H2 → OMA.R_oeis_a145017_R1.H3 := by
  intro h1 h2 a b N
  by_cases h : a ≤ 300
  · exact h1 a b N h
  · exact h2 a b N (Nat.lt_of_not_ge h)

end OMA.R_oeis_a145017_R1_H3_R1
