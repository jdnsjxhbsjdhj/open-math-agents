import OMAReductions.R_oeis_a087713_R1_H1_R1_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1

open OMA.S_oeis_a087713

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → p.Prime → q.Prime → 5 ≤ q → q ∣ p + 1 →
    ∃ r s : ℕ, r.Prime ∧ q ≤ r ∧ s.Prime ∧ s ≤ p ∧ (s + 1 = 2 * r ∨ s = 2 * r + 1)

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → p.Prime → q.Prime → 5 ≤ q → q ∣ p + 1 →
    ∃ r s : ℕ, r.Prime ∧ q ≤ r ∧ s.Prime ∧ s ≤ p ∧ (s + 1 = 2 * r ∨ s = 2 * r + 1)

theorem main : H1 → H2 → OMA.R_oeis_a087713_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_oeis_a087713_R1_H1_R1_H1_R1_H1_R1
