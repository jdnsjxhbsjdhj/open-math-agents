import OMAReductions.R_oeis_a236966_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_oeis_a236966_R1_H1_R1

def H1 : Prop :=
  ∀ q r : ℕ, q ≤ 300 → q.Prime → r.Prime → q = 2*r+1 → 7 < q →
    q % 7 ≠ 1 → q % 7 ≠ 2 → q % 7 ≠ 4 →
    ∃ p : ℕ, p.Prime ∧ 2 * p < q ∧ ¬ IsSquare ((2^p-1 : ℕ) : ZMod q)

def H2 : Prop :=
  ∀ q r : ℕ, 300 < q → q.Prime → r.Prime → q = 2*r+1 → 7 < q →
    q % 7 ≠ 1 → q % 7 ≠ 2 → q % 7 ≠ 4 →
    ∃ p : ℕ, p.Prime ∧ 2 * p < q ∧ ¬ IsSquare ((2^p-1 : ℕ) : ZMod q)

theorem main : H1 → H2 → OMA.R_oeis_a236966_R1.H1 := by
  intro h1 h2 q r
  by_cases hle : q ≤ 300
  · exact h1 q r hle
  · exact h2 q r (by omega)

end OMA.R_oeis_a236966_R1_H1_R1
