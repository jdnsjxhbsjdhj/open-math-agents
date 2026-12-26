import OMAReductions.R_oeis_a092938_R1_H2_R2

/-!
Split H1 at q = 300.
-/

namespace OMA.R_oeis_a092938_R1_H2_R2_H1_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → q.Prime → q % 6 = 5 → ¬ (2 * q - 3).Prime →
    ∃ p < q, p.Prime ∧ q < (2 * q - p).minFac ^ 2

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q.Prime → q % 6 = 5 → ¬ (2 * q - 3).Prime →
    ∃ p < q, p.Prime ∧ q < (2 * q - p).minFac ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a092938_R1_H2_R2.H1 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_oeis_a092938_R1_H2_R2_H1_R1
