import OMAReductions.R_oeis_a069056_R3

/-!
Split H1 interval 2 < c at c = 302.
-/

namespace OMA.R_oeis_a069056_R3_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ c : ℕ, 2 < c → c ≤ 302 → Even c → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → 3 ≤ P.card →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P

def H2 : Prop :=
  ∀ c : ℕ, 302 < c → Even c → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → 3 ≤ P.card →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P

theorem main : H1 → H2 → OMA.R_oeis_a069056_R3.H1 := by
  intro h1 h2 c hlo
  by_cases hle : c ≤ 302
  · exact h1 c hlo hle
  · exact h2 c (by omega)

end OMA.R_oeis_a069056_R3_H1_R1
