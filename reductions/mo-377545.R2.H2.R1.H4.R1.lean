import OMAReductions.R_mo_377545_R2_H2_R1

/-!
Split H4 at n = 300.
-/

namespace OMA.R_mo_377545_R2_H2_R1_H4_R1

open OMA.S_mo_377545
open scoped unitInterval

def H1 : Prop :=
  ∀ n m : ℕ, n ≤ 300 → 2 ≤ n → n < m → 2*n - 1 ≤ m → ∃ x : Sphere n,
    ∀ p : ℕ, p.Prime → 3 < p → Nat.card (HomotopyGroup.Pi m (Sphere n) x) ≠ p

def H2 : Prop :=
  ∀ n m : ℕ, 300 < n → 2 ≤ n → n < m → 2*n - 1 ≤ m → ∃ x : Sphere n,
    ∀ p : ℕ, p.Prime → 3 < p → Nat.card (HomotopyGroup.Pi m (Sphere n) x) ≠ p

theorem main : H1 → H2 → OMA.R_mo_377545_R2_H2_R1.H4 := by
  intro h1 h2 n m
  by_cases hle : n ≤ 300
  · exact h1 n m hle
  · exact h2 n m (by omega)

end OMA.R_mo_377545_R2_H2_R1_H4_R1
