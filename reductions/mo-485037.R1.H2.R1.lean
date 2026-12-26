import OMAReductions.R_mo_485037_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_mo_485037_R1_H2_R1

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 300 → 2 < m → m < n →
    ¬ ((m % 6 = 3 ∧ n % 3 ≠ 0) ∨ (n % 6 = 3 ∧ m % 3 ≠ 0)) →
    OMA.S_mo_485037.IsPerfectPower (Nat.fib m * Nat.fib n) →
    Nat.fib m * Nat.fib n = 2 ^ 4

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → 2 < m → m < n →
    ¬ ((m % 6 = 3 ∧ n % 3 ≠ 0) ∨ (n % 6 = 3 ∧ m % 3 ≠ 0)) →
    OMA.S_mo_485037.IsPerfectPower (Nat.fib m * Nat.fib n) →
    Nat.fib m * Nat.fib n = 2 ^ 4

theorem main : H1 → H2 → OMA.R_mo_485037_R1.H2 := by
  intro h1 h2 m n
  by_cases hle : m ≤ 300
  · exact h1 m n hle
  · exact h2 m n (by omega)

end OMA.R_mo_485037_R1_H2_R1
