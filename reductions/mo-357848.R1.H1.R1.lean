import OMAReductions.R_mo_357848_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_mo_357848_R1_H1_R1

open OMA.S_mo_357848 (Rep)

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 5 ≤ p → p % 3 = 2 → Rep 1 1 (6 * p) → Rep 1 6 p ∨ Rep 2 3 p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 5 ≤ p → p % 3 = 2 → Rep 1 1 (6 * p) → Rep 1 6 p ∨ Rep 2 3 p

theorem main : H1 → H2 → OMA.R_mo_357848_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_mo_357848_R1_H1_R1
