import OMAReductions.R_oeis_a303433_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_oeis_a303433_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → m % 32 ∈ ({7, 15, 27, 31} : Finset ℕ) →
    (∀ r : ℕ, m ≤ OMA.S_oeis_a303433.collatz^[r] m) →
    ∀ p : ℕ, 0 < p → OMA.S_oeis_a303433.collatz^[p] m ≠ m

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → m % 32 ∈ ({7, 15, 27, 31} : Finset ℕ) →
    (∀ r : ℕ, m ≤ OMA.S_oeis_a303433.collatz^[r] m) →
    ∀ p : ℕ, 0 < p → OMA.S_oeis_a303433.collatz^[p] m ≠ m

theorem main : H1 → H2 → OMA.R_oeis_a303433_R1.H2 := by
  intro h1 h2 m
  by_cases hle : m ≤ 300
  · exact h1 m hle
  · exact h2 m (by omega)

end OMA.R_oeis_a303433_R1_H2_R1
