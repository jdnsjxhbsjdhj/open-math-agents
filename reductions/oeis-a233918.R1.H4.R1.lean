import OMAReductions.R_oeis_a233918_R1

/-!
Split H4 interval 8 < n at n = 308.
-/

namespace OMA.R_oeis_a233918_R1_H4_R1

open ArithmeticFunction
open OMA.S_oeis_a233918

def H1 : Prop :=
  ∀ n : ℕ, 8 < n → n ≤ 308 → ∃ k, 0 < k ∧ k < n ∧ Even (sigma 1 k + Nat.totient (n - k)) ∧
            ((sigma 1 k + Nat.totient (n - k)) / 2).Prime

def H2 : Prop :=
  ∀ n : ℕ, 308 < n → ∃ k, 0 < k ∧ k < n ∧ Even (sigma 1 k + Nat.totient (n - k)) ∧
            ((sigma 1 k + Nat.totient (n - k)) / 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a233918_R1.H4 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 308
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a233918_R1_H4_R1
