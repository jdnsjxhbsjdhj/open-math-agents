import OMAReductions.R_oeis_a000215_R1_H2_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a000215_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n p q : ℕ, n ≤ 300 → 1000 < n → n ≤ 10000 → p.Prime → q.Prime → p ≤ q →
    p * q = 2 ^ (2 ^ n) + 1 → p < 3 * 2 ^ ((2 ^ n) / 2 - n - 2)

def H2 : Prop :=
  ∀ n p q : ℕ, 300 < n → 1000 < n → n ≤ 10000 → p.Prime → q.Prime → p ≤ q →
    p * q = 2 ^ (2 ^ n) + 1 → p < 3 * 2 ^ ((2 ^ n) / 2 - n - 2)

theorem main : H1 → H2 → OMA.R_oeis_a000215_R1_H2_R1.H3 := by
  intro h1 h2 n p q
  by_cases h : n ≤ 300
  · exact h1 n p q h
  · exact h2 n p q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a000215_R1_H2_R1_H3_R1
