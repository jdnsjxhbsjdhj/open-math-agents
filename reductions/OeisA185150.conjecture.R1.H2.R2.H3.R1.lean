import OMAReductions.R_OeisA185150_conjecture_R1_H2_R2

/-!
Split H3 at n = 300.
-/

namespace OMA.R_OeisA185150_conjecture_R1_H2_R2_H3_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 10 ^ 9 + 100 < n →
    20 * (∑ p ∈ n.primesLE.filter (fun p => (n+1)^2 ≤ p^3),
      (Nat.primeCounting ((n^2 + 2*n) / p) - Nat.primeCounting (n^2 / p))) ≤
        21 * (n / n.log2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 10 ^ 9 + 100 < n →
    20 * (∑ p ∈ n.primesLE.filter (fun p => (n+1)^2 ≤ p^3),
      (Nat.primeCounting ((n^2 + 2*n) / p) - Nat.primeCounting (n^2 / p))) ≤
        21 * (n / n.log2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)

theorem main : H1 → H2 → OMA.R_OeisA185150_conjecture_R1_H2_R2.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA185150_conjecture_R1_H2_R2_H3_R1
