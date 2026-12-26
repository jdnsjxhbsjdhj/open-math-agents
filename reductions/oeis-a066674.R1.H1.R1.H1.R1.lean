import OMAReductions.R_oeis_a066674_R1_H1_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_oeis_a066674_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 3073 ≤ p → p % 12 = 1 →
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 3073 ≤ p → p % 12 = 1 →
    ∃ q : ℕ, q.Prime ∧ q % p = 1 ∧ q < p ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a066674_R1_H1_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a066674_R1_H1_R1_H1_R1
