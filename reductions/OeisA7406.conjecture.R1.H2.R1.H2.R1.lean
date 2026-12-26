import OMAReductions.R_OeisA7406_conjecture_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_OeisA7406_conjecture_R1_H2_R1_H2_R1

open Finset
open Finset
open scoped Fin.CommRing

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → p.Prime → 31 < p → 0 < q → q < p → ¬ p^3 ∣ OeisA7406.a q

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p.Prime → 31 < p → 0 < q → q < p → ¬ p^3 ∣ OeisA7406.a q

theorem main : H1 → H2 → OMA.R_OeisA7406_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_OeisA7406_conjecture_R1_H2_R1_H2_R1
