import OMAReductions.R_mo_377545_R2_H2_R1

/-!
Split H3 interval 0 < s at s = 300.
-/

namespace OMA.R_mo_377545_R2_H2_R1_H3_R1

open OMA.S_mo_377545
open scoped unitInterval

def H1 : Prop :=
  ∀ s : ℕ, 0 < s → s ≤ 300 → ∃ x : Sphere (s + 2), ∀ p : ℕ, p.Prime → 3 < p →
    Nat.card (HomotopyGroup.Pi (2*s + 2) (Sphere (s + 2)) x) ≠ p

def H2 : Prop :=
  ∀ s : ℕ, 300 < s → ∃ x : Sphere (s + 2), ∀ p : ℕ, p.Prime → 3 < p →
    Nat.card (HomotopyGroup.Pi (2*s + 2) (Sphere (s + 2)) x) ≠ p

theorem main : H1 → H2 → OMA.R_mo_377545_R2_H2_R1.H3 := by
  intro h1 h2 s hlo
  by_cases hle : s ≤ 300
  · exact h1 s hlo hle
  · exact h2 s (by omega)

end OMA.R_mo_377545_R2_H2_R1_H3_R1
