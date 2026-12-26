import OMAReductions.R_oeis_a087318_R1

namespace OMA.R_oeis_a087318_R1_H2_R1

open OMA.S_oeis_a087318

/-- Resolves exponent `k = 1` (`primeSignature (n + 1) ≠ primeSignature n`) across all 13 open values `n`. -/
def H1 : Prop :=
  ∀ n ∈ ({12, 20, 24, 28, 40, 48, 50, 52, 54, 55, 56, 60, 68} : Finset ℕ),
    primeSignature (n + 1) ≠ primeSignature n

/-- Higher-exponent open problem `2 ≤ k` across the 13 values. -/
def H2 : Prop :=
  ∀ n ∈ ({12, 20, 24, 28, 40, 48, 50, 52, 54, 55, 56, 60, 68} : Finset ℕ),
    ∀ k : ℕ, 2 ≤ k → primeSignature (n ^ k + 1) ≠ primeSignature n

theorem main : H1 → H2 → OMA.R_oeis_a087318_R1.H2 := by
  intro h1 h2 n hn k hk
  rcases (by omega : k = 1 ∨ 2 ≤ k) with rfl | hk2
  · simpa only [pow_one] using h1 n hn
  · exact h2 n hn k hk2

end OMA.R_oeis_a087318_R1_H2_R1
