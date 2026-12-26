import OMAReductions.R_mo_509519_R2

/-!
Split H2 at i = 300.
-/

namespace OMA.R_mo_509519_R2_H2_R1

open OMA.S_mo_509519 (gap IsRecord)

def H1 : Prop :=
  ∀ i : ℕ, i ≤ 300 → 1000 < Nat.nth Nat.Prime i → IsRecord i → gap (i + 1) ≤ gap i

def H2 : Prop :=
  ∀ i : ℕ, 300 < i → 1000 < Nat.nth Nat.Prime i → IsRecord i → gap (i + 1) ≤ gap i

theorem main : H1 → H2 → OMA.R_mo_509519_R2.H2 := by
  intro h1 h2 i
  by_cases hle : i ≤ 300
  · exact h1 i hle
  · exact h2 i (by omega)

end OMA.R_mo_509519_R2_H2_R1
