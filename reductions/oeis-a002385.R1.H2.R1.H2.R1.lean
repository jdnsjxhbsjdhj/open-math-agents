import OMAReductions.R_oeis_a002385_R1_H2_R1

/-!
Split tail 100 ≤ p at p = 400.
-/

namespace OMA.R_oeis_a002385_R1_H2_R1_H2_R1

open OMA.S_oeis_a002385

def H1 : Prop :=
  ∀ p : ℕ, 100 ≤ p → p ≤ 400 → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p).length ≠ (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p.primeCounting).length ≤ (Nat.digits 10 p).length - 2 → False

def H2 : Prop :=
  ∀ p : ℕ, 400 < p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    Odd (Nat.digits 10 p).length → Odd (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p).length ≠ (Nat.digits 10 p.primeCounting).length →
    (Nat.digits 10 p.primeCounting).length ≤ (Nat.digits 10 p).length - 2 → False

theorem main : H1 → H2 → OMA.R_oeis_a002385_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 400
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a002385_R1_H2_R1_H2_R1
