import OMAReductions.R_oeis_a002385_R3

/-!
Split H1 interval 100 ≤ p at p = 400.
-/

namespace OMA.R_oeis_a002385_R3_H1_R1

open OMA.S_oeis_a002385

def H1 : Prop :=
  ∀ p : ℕ, 100 ≤ p → p ≤ 400 → (Nat.digits 10 p).length < 1500 →
    (Nat.digits 10 p).length ≤ (Nat.digits 10 p.primeCounting).length + 2 →
    ¬ (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting)

def H2 : Prop :=
  ∀ p : ℕ, 400 < p → (Nat.digits 10 p).length < 1500 →
    (Nat.digits 10 p).length ≤ (Nat.digits 10 p.primeCounting).length + 2 →
    ¬ (IsPalindromicPrime p ∧ IsPalindromicPrime p.primeCounting)

theorem main : H1 → H2 → OMA.R_oeis_a002385_R3.H1 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 400
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a002385_R3_H1_R1
