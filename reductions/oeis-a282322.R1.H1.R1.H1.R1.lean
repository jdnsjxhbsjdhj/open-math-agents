import OMAReductions.R_oeis_a282322_R1_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a282322_R1_H1_R1_H1_R1

open OMA.S_oeis_a282322
open OMA.S_oeis_a282322

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → (p-2).Prime → p % 30 = 13 →
    p^2 ∣ x (p^2-2)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → (p-2).Prime → p % 30 = 13 →
    p^2 ∣ x (p^2-2)

theorem main : H1 → H2 → OMA.R_oeis_a282322_R1_H1_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a282322_R1_H1_R1_H1_R1
