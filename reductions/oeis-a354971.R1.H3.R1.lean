import OMAReductions.R_oeis_a354971_R1

/-!
Split H3 interval 4 ≤ q at q = 304.
-/

namespace OMA.R_oeis_a354971_R1_H3_R1

open OMA.S_oeis_a354971

def H1 : Prop :=
  ∀ q : ℕ, 4 ≤ q → q ≤ 304 → ∀ t : ℕ, 1 ≤ t → t < 1 + ((2*q)^3+1)*(2*(2*q)^2+2) →
    (2*q)^2 ≤ a t → (∀ i : ℕ, 1 ≤ i → i < t → a i < (2*q)^2) →
    ∀ m : ℕ, (q-1)^2 < m → m ≤ q^2 → ∃ j : ℕ, j ≤ t ∧ a j = m

def H2 : Prop :=
  ∀ q : ℕ, 304 < q → ∀ t : ℕ, 1 ≤ t → t < 1 + ((2*q)^3+1)*(2*(2*q)^2+2) →
    (2*q)^2 ≤ a t → (∀ i : ℕ, 1 ≤ i → i < t → a i < (2*q)^2) →
    ∀ m : ℕ, (q-1)^2 < m → m ≤ q^2 → ∃ j : ℕ, j ≤ t ∧ a j = m

theorem main : H1 → H2 → OMA.R_oeis_a354971_R1.H3 := by
  intro h1 h2 q hlo
  by_cases hle : q ≤ 304
  · exact h1 q hlo hle
  · exact h2 q (by omega)

end OMA.R_oeis_a354971_R1_H3_R1
