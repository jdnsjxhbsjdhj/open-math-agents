import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H3_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ p q e : ℕ, p ≤ 300 → p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → p ≤ q → Odd e →
    ((1 + p ^ e) / (p + 1)).factorization q =
      (1 + p ^ Nat.gcd e (q - 1)).factorization q +
        (if q ∣ 1 + p ^ Nat.gcd e (q - 1) then e.factorization q else 0)

def H2 : Prop :=
  ∀ p q e : ℕ, 300 < p → p.Prime → p ≠ 2 → q.Prime → q ≠ 2 → p ≤ q → Odd e →
    ((1 + p ^ e) / (p + 1)).factorization q =
      (1 + p ^ Nat.gcd e (q - 1)).factorization q +
        (if q ∣ 1 + p ^ Nat.gcd e (q - 1) then e.factorization q else 0)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H3_R1.H1 := by
  intro h1 h2 p q e
  by_cases h : p ≤ 300
  · exact h1 p q e h
  · exact h2 p q e (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H1_R1_H3_R1_H1_R1
