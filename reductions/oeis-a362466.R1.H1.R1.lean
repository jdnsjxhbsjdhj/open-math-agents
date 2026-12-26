import OMAReductions.R_oeis_a362466_R1

/-!
Split H1 interval 1 ≤ m at m = 301.
-/

namespace OMA.R_oeis_a362466_R1_H1_R1

open OMA.S_oeis_a362466

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 301 → ∃ k : ℕ, k ≤ 4 ∧ HasSignedPrimeSum (2 * m) k

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → ∃ k : ℕ, k ≤ 4 ∧ HasSignedPrimeSum (2 * m) k

theorem main : H1 → H2 → OMA.R_oeis_a362466_R1.H1 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 301
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a362466_R1_H1_R1
