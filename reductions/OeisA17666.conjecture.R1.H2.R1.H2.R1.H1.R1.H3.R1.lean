import OMAReductions.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1

/-!
Split H3 at m = 300.
-/

namespace OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma BigOperators

def H1 : Prop :=
  ∀ m k : ℕ, m ≤ 300 → Odd m → Odd k → 5 ≤ k → 54 ≤ m.primeFactors.card →
    σ 1 (m ^ 2) ≠ k * m ^ 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in

def H2 : Prop :=
  ∀ m k : ℕ, 300 < m → Odd m → Odd k → 5 ≤ k → 54 ≤ m.primeFactors.card →
    σ 1 (m ^ 2) ≠ k * m ^ 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro h1 h2 m k
  by_cases hle : m ≤ 300
  · exact h1 m k hle
  · exact h2 m k (by omega)

end OMA.R_OeisA17666_conjecture_R1_H2_R1_H2_R1_H1_R1_H3_R1
