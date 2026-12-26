import OMAReductions.R_oeis_a092938_R1_H2_R1_H2_R1

/-!
Split H2 at q = 300.
-/

namespace OMA.R_oeis_a092938_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, q ≤ 300 → q.Prime → 2000000000000000000 < q → q % 6 = 5 →
    (∀ p : ℕ, p.Prime → p ≤ 9781 → ¬ (2 * q - p).Prime) →
    ∃ a b : ℕ, a < b ∧ q = 3 * (a + b) + 5 ∧
      (6 * a + 5).Prime ∧ (6 * b + 5).Prime

def H2 : Prop :=
  ∀ q : ℕ, 300 < q → q.Prime → 2000000000000000000 < q → q % 6 = 5 →
    (∀ p : ℕ, p.Prime → p ≤ 9781 → ¬ (2 * q - p).Prime) →
    ∃ a b : ℕ, a < b ∧ q = 3 * (a + b) + 5 ∧
      (6 * a + 5).Prime ∧ (6 * b + 5).Prime

theorem main : H1 → H2 → OMA.R_oeis_a092938_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 q
  by_cases hle : q ≤ 300
  · exact h1 q hle
  · exact h2 q (by omega)

end OMA.R_oeis_a092938_R1_H2_R1_H2_R1_H2_R1
