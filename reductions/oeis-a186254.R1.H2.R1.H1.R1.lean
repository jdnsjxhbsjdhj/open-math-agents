import OMAReductions.R_oeis_a186254_R1_H2_R1

/-!
Split H1 interval 2 < n at n = 302.
-/

namespace OMA.R_oeis_a186254_R1_H2_R1_H1_R1

open OMA.S_oeis_a186254
open OMA.S_oeis_a186254

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 302 → u 2 n = 0 → u 2 (n - 1) ≠ 0 →
    Nat.gcd (u 2 (n - 1)) (2 * n - 1) ≠ 1 → (2 * n + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → u 2 n = 0 → u 2 (n - 1) ≠ 0 →
    Nat.gcd (u 2 (n - 1)) (2 * n - 1) ≠ 1 → (2 * n + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a186254_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a186254_R1_H2_R1_H1_R1
