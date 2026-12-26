import OMAReductions.R_mse_2751881_R1
import Mathlib

/-!
# MSE 2751881, step `mse-2751881.R1.H2`: split at `|n| = 10000`

Credit: @bigdegenenergy

* `H1`: the finite window `-10000 ≤ n ≤ 10000` (closed by explicit four-cube witnesses);
* `H2`: `|n| > 10000` (the open core).
-/

namespace OMA.R_mse_2751881_R1_H2_R1

/-- The finite window. -/
def H1 : Prop :=
  ∀ n : ℤ, (n % 9 = 4 ∨ n % 9 = 5) → ¬ (∃ (h : ℤ) (m : ℕ), n = 4*h^3 + 54*h*m ∧
      ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m)) →
      -10000 ≤ n → n ≤ 10000 → ∃ a b c d : ℤ, n = a^3 + b^3 + c^3 + d^3

/-- The remaining range. -/
def H2 : Prop :=
  ∀ n : ℤ, (n % 9 = 4 ∨ n % 9 = 5) → ¬ (∃ (h : ℤ) (m : ℕ), n = 4*h^3 + 54*h*m ∧
      ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m)) →
      (n < -10000 ∨ 10000 < n) → ∃ a b c d : ℤ, n = a^3 + b^3 + c^3 + d^3

theorem main : H1 → H2 → OMA.R_mse_2751881_R1.H2 := by
  intro h1 h2 n hn hne
  by_cases h : -10000 ≤ n ∧ n ≤ 10000
  · exact h1 n hn hne h.1 h.2
  · exact h2 n hn hne (by omega)

end OMA.R_mse_2751881_R1_H2_R1
