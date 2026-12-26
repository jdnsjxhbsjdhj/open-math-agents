import OMAReductions.R_oeis_a151800_R1

/-!
Split H1 interval 5 ≤ p at p = 305.
-/

namespace OMA.R_oeis_a151800_R1_H1_R1

open OMA.S_oeis_a151800

def H1 : Prop :=
  ∀ p : ℕ, 5 ≤ p → p ≤ 305 → p.Prime →
    (∀ q : ℕ, 5 ≤ q → q < p → q.Prime → a q - q < a p - p) →
    ((a p - p : ℕ) : ℝ) < (p : ℝ) ^ ((p : ℝ) ^ ((1 : ℝ) / p)) - p

def H2 : Prop :=
  ∀ p : ℕ, 305 < p → p.Prime →
    (∀ q : ℕ, 5 ≤ q → q < p → q.Prime → a q - q < a p - p) →
    ((a p - p : ℕ) : ℝ) < (p : ℝ) ^ ((p : ℝ) ^ ((1 : ℝ) / p)) - p

theorem main : H1 → H2 → OMA.R_oeis_a151800_R1.H1 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 305
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a151800_R1_H1_R1
