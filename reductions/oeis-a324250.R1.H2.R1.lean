import OMAReductions.R_oeis_a324250_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a324250_R1_H2_R1

open OMA.S_oeis_a324250

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → IsMarkoff m → 2 < m → ¬ Even m → ∀ p q : ℕ × ℕ,
    (0 < p.1 ∧ p.1 < p.2 ∧ p.2 < m ∧ F (m : ℤ) (p.1 : ℤ) (p.2 : ℤ) = -(m : ℤ) ^ 2) →
    (0 < q.1 ∧ q.1 < q.2 ∧ q.2 < m ∧ F (m : ℤ) (q.1 : ℤ) (q.2 : ℤ) = -(m : ℤ) ^ 2) →
    p = q

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → IsMarkoff m → 2 < m → ¬ Even m → ∀ p q : ℕ × ℕ,
    (0 < p.1 ∧ p.1 < p.2 ∧ p.2 < m ∧ F (m : ℤ) (p.1 : ℤ) (p.2 : ℤ) = -(m : ℤ) ^ 2) →
    (0 < q.1 ∧ q.1 < q.2 ∧ q.2 < m ∧ F (m : ℤ) (q.1 : ℤ) (q.2 : ℤ) = -(m : ℤ) ^ 2) →
    p = q

theorem main : H1 → H2 → OMA.R_oeis_a324250_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a324250_R1_H2_R1
