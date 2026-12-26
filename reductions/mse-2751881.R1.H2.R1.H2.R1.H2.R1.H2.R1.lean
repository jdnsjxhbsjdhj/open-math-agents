import OMAReductions.R_mse_2751881_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
MSE 2751881, step `mse-2751881.R1.H2.R1.H2.R1.H2.R1.H2`: reduce to positive `n`.

-- Credit: @bigdegenenergy

The map `n ↦ -n` swaps the classes `4` and `5` mod `9`, preserves the removed slice
`4*h^3 + 54*h*m` (take `h ↦ -h`), and preserves sums of four cubes (negate every base).
So the negative half of the leaf follows from the positive half.

* `H1`: positive `n > 10^7` with `n ≡ 4 (mod 9)` outside the slice;
* `H2`: positive `n > 10^7` with `n ≡ 5 (mod 9)` outside the slice.
-/

namespace OMA.R_mse_2751881_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Positive `n ≡ 4 (mod 9)`. -/
def H1 : Prop :=
  ∀ n : ℤ, n % 9 = 4 → ¬ (∃ (h : ℤ) (m : ℕ), n = 4*h^3 + 54*h*m ∧
      ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m)) →
      10000000 < n → ∃ a b c d : ℤ, n = a^3 + b^3 + c^3 + d^3

/-- Positive `n ≡ 5 (mod 9)`. -/
def H2 : Prop :=
  ∀ n : ℤ, n % 9 = 5 → ¬ (∃ (h : ℤ) (m : ℕ), n = 4*h^3 + 54*h*m ∧
      ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m)) →
      10000000 < n → ∃ a b c d : ℤ, n = a^3 + b^3 + c^3 + d^3

theorem main : H1 → H2 → OMA.R_mse_2751881_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hn hne hout
  rcases hout with hneg | hpos
  · have hs : ¬ (∃ (h : ℤ) (m : ℕ), -n = 4*h^3 + 54*h*m ∧
        ∀ q ∈ m.primeFactors, q % 4 = 3 → Even (padicValNat q m)) := by
      rintro ⟨h, m, hm, hq⟩
      exact hne ⟨-h, m, by linear_combination -hm, hq⟩
    have key : ∃ a b c d : ℤ, -n = a^3 + b^3 + c^3 + d^3 := by
      rcases hn with h4 | h5
      · exact h2 (-n) (by omega) hs (by omega)
      · exact h1 (-n) (by omega) hs (by omega)
    obtain ⟨a, b, c, d, habcd⟩ := key
    exact ⟨-a, -b, -c, -d, by linear_combination -habcd⟩
  · rcases hn with h4 | h5
    · exact h1 n h4 hne hpos
    · exact h2 n h5 hne hpos

end OMA.R_mse_2751881_R1_H2_R1_H2_R1_H2_R1_H2_R1
