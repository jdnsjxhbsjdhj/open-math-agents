import OMAReductions.R_oeis_a067874_R1_H2_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a067874_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ p q k : ℕ, p ≤ 300 → p.Prime → 227 < p → q.Prime → p < q →
    5273095699 ≤ k → k % 4 = 3 → p < k.minFac →
    (∃ x : ℕ, x ^ 2 ≡ k [MOD primorial p]) → q * q * k ≠ primorial p + 1

def H2 : Prop :=
  ∀ p q k : ℕ, 300 < p → p.Prime → 227 < p → q.Prime → p < q →
    5273095699 ≤ k → k % 4 = 3 → p < k.minFac →
    (∃ x : ℕ, x ^ 2 ≡ k [MOD primorial p]) → q * q * k ≠ primorial p + 1

theorem main : H1 → H2 → OMA.R_oeis_a067874_R1_H2_R1.H3 := by
  intro h1 h2 p q k
  by_cases h : p ≤ 300
  · exact h1 p q k h
  · exact h2 p q k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a067874_R1_H2_R1_H3_R1
