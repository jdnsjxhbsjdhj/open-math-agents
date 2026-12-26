import OMAReductions.R_oeis_a082449_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a082449_R1_H2_R1_H2_R1

open OMA.S_oeis_a082449

def H1 : Prop :=
  ∀ n p : ℕ, n ≤ 300 → p.Prime → treeDepth p = n →
    (∀ q : ℕ, q.Prime → treeDepth q = n → p ≤ q) → n ≤ iterSteps p

def H2 : Prop :=
  ∀ n p : ℕ, 300 < n → p.Prime → treeDepth p = n →
    (∀ q : ℕ, q.Prime → treeDepth q = n → p ≤ q) → n ≤ iterSteps p

theorem main : H1 → H2 → OMA.R_oeis_a082449_R1_H2_R1.H2 := by
  intro h1 h2 n p
  by_cases hle : n ≤ 300
  · exact h1 n p hle
  · exact h2 n p (by omega)

end OMA.R_oeis_a082449_R1_H2_R1_H2_R1
