import OMAReductions.R_oeis_a263977_R1_H2_R1

/-!
Split H2 at d = 300.
-/

namespace OMA.R_oeis_a263977_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d q : ℕ, d ≤ 300 → 300 < d → Even d → q.Prime →
    (∃ p : ℕ, p.Prime ∧ ((d * q) ^ 2 + p ^ 2).Prime) →
    ∃ p : ℕ, p.Prime ∧ (d ^ 2 + p ^ 2).Prime

def H2 : Prop :=
  ∀ d q : ℕ, 300 < d → 300 < d → Even d → q.Prime →
    (∃ p : ℕ, p.Prime ∧ ((d * q) ^ 2 + p ^ 2).Prime) →
    ∃ p : ℕ, p.Prime ∧ (d ^ 2 + p ^ 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a263977_R1_H2_R1.H2 := by
  intro h1 h2 d q
  by_cases hle : d ≤ 300
  · exact h1 d q hle
  · exact h2 d q (by omega)

end OMA.R_oeis_a263977_R1_H2_R1_H2_R1
