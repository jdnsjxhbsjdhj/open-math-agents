import OMAReductions.R_oeis_a129912_R1_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a129912_R1_H1_R1_H1_R1

open OMA.S_oeis_a129912
open OMA.S_oeis_a129912

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 256 < p → p % 6 = 1 →
    (∀ t ∈ [2,6,12,30], ¬ (p - t).Prime) →
    ∃ t, InA129912 t ∧ (((p : ℤ) - t).natAbs = 1 ∨
      ∃ q : ℕ, q.Prime ∧ q < p ∧ ((p : ℤ) - t).natAbs = q)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 256 < p → p % 6 = 1 →
    (∀ t ∈ [2,6,12,30], ¬ (p - t).Prime) →
    ∃ t, InA129912 t ∧ (((p : ℤ) - t).natAbs = 1 ∨
      ∃ q : ℕ, q.Prime ∧ q < p ∧ ((p : ℤ) - t).natAbs = q)

theorem main : H1 → H2 → OMA.R_oeis_a129912_R1_H1_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a129912_R1_H1_R1_H1_R1
