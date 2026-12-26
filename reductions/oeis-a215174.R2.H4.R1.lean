import OMAReductions.R_oeis_a215174_R2

/-!
Split H4 at m = 300.
-/

namespace OMA.R_oeis_a215174_R2_H4_R1

open Finset OMA.S_oeis_a215174

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → 9 ≤ m.primeFactors.card →
    (¬ 4 ∣ m) → (∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1) →
    IsA214723 m → m % 10 ≠ 0 →
    ∃ t : ℕ, t < m ∧ t.primeFactors.card = m.primeFactors.card ∧ IsA214723 t ∧ t % 10 = 0

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → 9 ≤ m.primeFactors.card →
    (¬ 4 ∣ m) → (∀ p ∈ m.primeFactors, p = 2 ∨ p % 4 = 1) →
    IsA214723 m → m % 10 ≠ 0 →
    ∃ t : ℕ, t < m ∧ t.primeFactors.card = m.primeFactors.card ∧ IsA214723 t ∧ t % 10 = 0

theorem main : H1 → H2 → OMA.R_oeis_a215174_R2.H4 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a215174_R2_H4_R1
