import OMAReductions.R_oeis_a251865_R1

/-!
Split H3 at m = 300.
-/

namespace OMA.R_oeis_a251865_R1_H3_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → ¬ IsSquare m → m % 8 ≠ 3 → m % 8 ≠ 5 →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ orderOf (m : ZMod (p ^ 2)) = p * (p - 1)

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ¬ IsSquare m → m % 8 ≠ 3 → m % 8 ≠ 5 →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ orderOf (m : ZMod (p ^ 2)) = p * (p - 1)

theorem main : H1 → H2 → OMA.R_oeis_a251865_R1.H3 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a251865_R1_H3_R1
