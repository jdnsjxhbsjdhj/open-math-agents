import OMAReductions.R_oeis_a002893_R1_H2_R2

/-!
Split H1 interval 1 < n at n = 301.
-/

namespace OMA.R_oeis_a002893_R1_H2_R2_H1_R1

open Polynomial
open Finset Polynomial
open OMA.S_oeis_a002893

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → Odd n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ r : ℕ, n ≠ 2 ^ r + 1) → Irreducible (g n)

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → Odd n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ r : ℕ, n ≠ 2 ^ r + 1) → Irreducible (g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1_H2_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a002893_R1_H2_R2_H1_R1
