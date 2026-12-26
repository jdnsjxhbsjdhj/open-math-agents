import OMAReductions.R_oeis_a333512_R1_H1_R1_H3_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a333512_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n b d : ℕ, n ≤ 300 → n.Prime → 10 ≤ b → 11 ≤ d → Odd d → (b + 3)^(d - 1) ≤ n → n < b^d →
    ¬ ∀ i < 4, (Nat.digits (b + i) n).reverse = Nat.digits (b + i) n

def H2 : Prop :=
  ∀ n b d : ℕ, 300 < n → n.Prime → 10 ≤ b → 11 ≤ d → Odd d → (b + 3)^(d - 1) ≤ n → n < b^d →
    ¬ ∀ i < 4, (Nat.digits (b + i) n).reverse = Nat.digits (b + i) n

theorem main : H1 → H2 → OMA.R_oeis_a333512_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 n b d
  by_cases h : n ≤ 300
  · exact h1 n b d h
  · exact h2 n b d (Nat.lt_of_not_ge h)

end OMA.R_oeis_a333512_R1_H1_R1_H3_R1_H2_R1
