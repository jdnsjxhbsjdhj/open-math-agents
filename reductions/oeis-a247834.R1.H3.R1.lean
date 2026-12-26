import OMAReductions.R_oeis_a247834_R1

/-!
Split H3 at m = 300.
-/

namespace OMA.R_oeis_a247834_R1_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → OMA.S_oeis_a247834.occurs m → ∃ p q r : ℕ,
    p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ m = p * q * r

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → OMA.S_oeis_a247834.occurs m → ∃ p q r : ℕ,
    p.Prime ∧ q.Prime ∧ r.Prime ∧ p ≤ q ∧ q ≤ r ∧ m = p * q * r

theorem main : H1 → H2 → OMA.R_oeis_a247834_R1.H3 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a247834_R1_H3_R1
