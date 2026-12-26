import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R1

/-!
Split tail 3 ≤ K at K = 303.
-/

namespace OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ K : ℕ, 3 ≤ K → K ≤ 303 → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

/-- `K = 1`: the largest gap below `x` dominates every product of two consecutive gaps. -/

def H2 : Prop :=
  ∀ K : ℕ, 303 < K → ∃ X : ℕ, ∀ x : ℕ, X ≤ x →
    ∃ m : ℕ, m < x ∧ ∀ n : ℕ, n < x →
      K * (primeGap n * primeGap (n - 1)) ≤ (primeGap m) ^ 2

/-- `K = 1`: the largest gap below `x` dominates every product of two consecutive gaps. -/

theorem main : H1 → H2 → OMA.R_Erdos1137_erdos_1137_R1_H2_R1.H2 := by
  intro h1 h2 K hlo
  by_cases hle : K ≤ 303
  · exact h1 K hlo hle
  · exact h2 K (by omega)

end OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1
