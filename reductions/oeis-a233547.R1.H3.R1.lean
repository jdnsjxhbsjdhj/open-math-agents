import OMAReductions.R_oeis_a233547_R1

/-!
Split H3 interval 5 < n at n = 305.
-/

namespace OMA.R_oeis_a233547_R1_H3_R1

open ArithmeticFunction
open OMA.S_oeis_a233547

def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 305 → n ≠ 35 → ∃ k, 0 < k ∧ k < n ∧
            (Nat.totient k * Nat.totient (n - k) - 1).Prime ∧
            (2 * (Nat.totient k * Nat.totient (n - k) - 1) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 305 < n → n ≠ 35 → ∃ k, 0 < k ∧ k < n ∧
            (Nat.totient k * Nat.totient (n - k) - 1).Prime ∧
            (2 * (Nat.totient k * Nat.totient (n - k) - 1) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a233547_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 305
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a233547_R1_H3_R1
