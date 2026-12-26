import OMAReductions.R_oeis_a025064_R1_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a025064_R1_H1_R1_H1_R1

open OMA.S_oeis_a025064

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 1848 < 2 * p - 1 → (2 * p - 1).Prime →
    Representable (2 * p - 1)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 1848 < 2 * p - 1 → (2 * p - 1).Prime →
    Representable (2 * p - 1)

theorem main : H1 → H2 → OMA.R_oeis_a025064_R1_H1_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a025064_R1_H1_R1_H1_R1
