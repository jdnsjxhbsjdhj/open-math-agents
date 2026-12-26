import OMAReductions.R_mo_273933_R1_H2_R1

/-!
Split tail 36 ≤ n at n = 336.
-/

namespace OMA.R_mo_273933_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 36 ≤ n → n ≤ 336 → ∀ p : ℕ, Nat.Prime p → Odd p → p ∣ Nat.fib n →
    ¬ (n.properDivisors.lcm Nat.fib) * (p * p) ∣ Nat.fib n

def H2 : Prop :=
  ∀ n : ℕ, 336 < n → ∀ p : ℕ, Nat.Prime p → Odd p → p ∣ Nat.fib n →
    ¬ (n.properDivisors.lcm Nat.fib) * (p * p) ∣ Nat.fib n

theorem main : H1 → H2 → OMA.R_mo_273933_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 336
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_273933_R1_H2_R1_H2_R1
