import OMAReductions.R_oeis_a120292_R2

/-!
Split H1 at q = 300.
-/

namespace OMA.R_oeis_a120292_R2_H1_R1

open OMA.S_oeis_a120292 Matrix

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → q.Prime → Odd q →
    ∃ p : ℕ, p.Prime ∧ q ∣ p + 1 ∧ (p + 1) ^ 2 ≤ 8 * q ^ 3

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q.Prime → Odd q →
    ∃ p : ℕ, p.Prime ∧ q ∣ p + 1 ∧ (p + 1) ^ 2 ≤ 8 * q ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a120292_R2.H1 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_oeis_a120292_R2_H1_R1
