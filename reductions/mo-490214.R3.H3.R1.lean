import OMAReductions.R_mo_490214_R3

/-!
Split H3 at m = 300.
-/

namespace OMA.R_mo_490214_R3_H3_R1

open Polynomial
open OMA.S_mo_490214 (faulhaber expectedGcd)

def H1 : Prop :=
  ∀ m n : ℕ, m ≤ 300 → 1 < m → 1 < n → m ≠ n → m % 2 = 1 → n % 2 = 1 →
    Associated (gcd (faulhaber m) (faulhaber n)) (faulhaber 3)

def H2 : Prop :=
  ∀ m n : ℕ, 300 < m → 1 < m → 1 < n → m ≠ n → m % 2 = 1 → n % 2 = 1 →
    Associated (gcd (faulhaber m) (faulhaber n)) (faulhaber 3)

theorem main : H1 → H2 → OMA.R_mo_490214_R3.H3 := by
  intro h1 h2 m n
  by_cases hle : m ≤ 300
  · exact h1 m n hle
  · exact h2 m n (by omega)

end OMA.R_mo_490214_R3_H3_R1
