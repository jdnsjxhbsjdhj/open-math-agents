import OMAReductions.R_oeis_a236306_R1

/-!
Split H1 at q = 300.
-/

namespace OMA.R_oeis_a236306_R1_H1_R1

def H1 : Prop :=
  ∀ q r : ℕ, q ≤ 300 → q.Prime → r.Prime → q = 2*r+1 → 7 < q → q % 8 = 7 → (q % 5 = 1 ∨ q % 5 = 4) →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ((p : ℕ) : ZMod q) ≠ -1 ∧ ¬ IsSquare ((p : ℕ) : ZMod q) ∧
      ((Nat.factorial p : ℕ) : ZMod q) ≠ -1 ∧ ¬ IsSquare ((Nat.factorial p : ℕ) : ZMod q)

def H2 : Prop :=
  ∀ q r : ℕ, 300 < q → q.Prime → r.Prime → q = 2*r+1 → 7 < q → q % 8 = 7 → (q % 5 = 1 ∨ q % 5 = 4) →
    ∃ p : ℕ, p.Prime ∧ p < q ∧ ((p : ℕ) : ZMod q) ≠ -1 ∧ ¬ IsSquare ((p : ℕ) : ZMod q) ∧
      ((Nat.factorial p : ℕ) : ZMod q) ≠ -1 ∧ ¬ IsSquare ((Nat.factorial p : ℕ) : ZMod q)

theorem main : H1 → H2 → OMA.R_oeis_a236306_R1.H1 := by
  intro h1 h2 q r
  by_cases hle : q ≤ 300
  · exact h1 q r hle
  · exact h2 q r (by omega)

end OMA.R_oeis_a236306_R1_H1_R1
