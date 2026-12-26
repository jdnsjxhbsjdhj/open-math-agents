import OMAReductions.R_mo_377545_R2_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_377545_R2_H2_R1_H2_R1

open OMA.S_mo_377545
open scoped unitInterval

def H1 : Prop :=
  ∀ n s : ℕ, n ≤ 300 → 0 < s → s + 2 ≤ n →
    ∃ (x : Sphere n) (y : Sphere (n + 1)),
      Nat.card (HomotopyGroup.Pi (n + s) (Sphere n) x) =
        Nat.card (HomotopyGroup.Pi ((n + 1) + s) (Sphere (n + 1)) y)

def H2 : Prop :=
  ∀ n s : ℕ, 300 < n → 0 < s → s + 2 ≤ n →
    ∃ (x : Sphere n) (y : Sphere (n + 1)),
      Nat.card (HomotopyGroup.Pi (n + s) (Sphere n) x) =
        Nat.card (HomotopyGroup.Pi ((n + 1) + s) (Sphere (n + 1)) y)

theorem main : H1 → H2 → OMA.R_mo_377545_R2_H2_R1.H2 := by
  intro h1 h2 n s
  by_cases hle : n ≤ 300
  · exact h1 n s hle
  · exact h2 n s (by omega)

end OMA.R_mo_377545_R2_H2_R1_H2_R1
