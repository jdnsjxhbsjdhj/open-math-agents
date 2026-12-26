import OMAReductions.R_oeis_a047363_R1_H1_R1

/-!
Split H1 interval 0 < m at m = 300.
-/

namespace OMA.R_oeis_a047363_R1_H1_R1_H1_R1

open Finset ArithmeticFunction Filter

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → (∀ k : ℕ, 6*m ≠ k^3) → m % 7 = 0 →
    Tendsto (fun X : ℕ => ((range (X+1)).filter fun p =>
      p.Prime ∧ 6*m+1 < p^2 ∧ p < (p^3-6*m).minFac ∧ p < (p^3+6*m).minFac).card)
      atTop atTop

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → (∀ k : ℕ, 6*m ≠ k^3) → m % 7 = 0 →
    Tendsto (fun X : ℕ => ((range (X+1)).filter fun p =>
      p.Prime ∧ 6*m+1 < p^2 ∧ p < (p^3-6*m).minFac ∧ p < (p^3+6*m).minFac).card)
      atTop atTop

theorem main : H1 → H2 → OMA.R_oeis_a047363_R1_H1_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a047363_R1_H1_R1_H1_R1
