import OMAReductions.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → q.Prime → (q % 5 = 1 ∨ q % 5 = 4) →
    Nat.fib (q - 1) + Nat.fib (q + 1) ≡ 1 [MOD q ^ 2] → ¬ 5 ^ (q - 1) ≡ 1 [MOD q ^ 2]

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q.Prime → (q % 5 = 1 ∨ q % 5 = 4) →
    Nat.fib (q - 1) + Nat.fib (q + 1) ≡ 1 [MOD q ^ 2] → ¬ 5 ^ (q - 1) ≡ 1 [MOD q ^ 2]

theorem main : H1 → H2 → OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_wp_agrawal_s_conjecture_R1_H3_R3_H1_R1_H2_R1_H1_R1
