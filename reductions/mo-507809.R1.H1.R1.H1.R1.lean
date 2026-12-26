import OMAReductions.R_mo_507809_R1_H1_R1

/-!
Split H1 at u = 300.
-/

namespace OMA.R_mo_507809_R1_H1_R1_H1_R1

open OMA.S_mo_507809

def H1 : Prop :=
  ∀ u : ℕ, u ≤ 300 → (∃ p > 0,
      (fun v : ℕ => if v % 3 = 0 then 4 * (v / 3) else 2 * (v / 3) + v % 3 / 2)^[p] u = u) →
    u = 0 ∨ u = 18 ∨ u = 21 ∨ u = 24 ∨ u = 28 ∨ u = 32 ∨ ∃ j, 2 * u + 1 ∈ layer j

def H2 : Prop :=
  ∀ u : ℕ, 300 < u → (∃ p > 0,
      (fun v : ℕ => if v % 3 = 0 then 4 * (v / 3) else 2 * (v / 3) + v % 3 / 2)^[p] u = u) →
    u = 0 ∨ u = 18 ∨ u = 21 ∨ u = 24 ∨ u = 28 ∨ u = 32 ∨ ∃ j, 2 * u + 1 ∈ layer j

theorem main : H1 → H2 → OMA.R_mo_507809_R1_H1_R1.H1 := by
  intro h1 h2 u
  by_cases hle : u ≤ 300
  · exact h1 u hle
  · exact h2 u (by omega)

end OMA.R_mo_507809_R1_H1_R1_H1_R1
