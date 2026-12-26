import OMAReductions.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a380494

def H1 : Prop :=
  ∀ p q i : ℕ, p ≤ 300 → 19 < p → p.Prime → q.Prime → p < q → q ≤ 113 →
    (∀ r, p < r → r < q → ¬ Nat.Prime r) →
    (Nat.digits 10 (a (i+1))).sum + 1 = q →
    (∀ j < i, (Nat.digits 10 (a (j+1))).sum + 1 ≠ q) →
    ∃ j < i, (Nat.digits 10 (a (j+1))).sum + 1 = p

def H2 : Prop :=
  ∀ p q i : ℕ, 300 < p → 19 < p → p.Prime → q.Prime → p < q → q ≤ 113 →
    (∀ r, p < r → r < q → ¬ Nat.Prime r) →
    (Nat.digits 10 (a (i+1))).sum + 1 = q →
    (∀ j < i, (Nat.digits 10 (a (j+1))).sum + 1 ≠ q) →
    ∃ j < i, (Nat.digits 10 (a (j+1))).sum + 1 = p

theorem main : H1 → H2 → OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 p q i
  by_cases h : p ≤ 300
  · exact h1 p q i h
  · exact h2 p q i (Nat.lt_of_not_ge h)

end OMA.R_oeis_a380494_R1_H2_R1_H1_R1_H2_R1_H2_R1
