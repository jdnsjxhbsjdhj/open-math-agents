import OMAReductions.R_oeis_a241604_R1

/-!
Split H1 interval 2 < n at n = 302.
-/

namespace OMA.R_oeis_a241604_R1_H1_R1

open OMA.S_oeis_a241604

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 302 → pr n % 24 = 1 → (pr n % 5 = 1 ∨ pr n % 5 = 4) →
    ∃ k : ℕ, 2 * Nat.fib k < pr n ∧ ¬ IsSquare ((Nat.fib k : ℕ) : ZMod (pr n))

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → pr n % 24 = 1 → (pr n % 5 = 1 ∨ pr n % 5 = 4) →
    ∃ k : ℕ, 2 * Nat.fib k < pr n ∧ ¬ IsSquare ((Nat.fib k : ℕ) : ZMod (pr n))

theorem main : H1 → H2 → OMA.R_oeis_a241604_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a241604_R1_H1_R1
