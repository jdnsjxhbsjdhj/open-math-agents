import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Splits `OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1.H1`
into four balanced verified Chebyshev theta ranges:
- `H1`: two-sided bound on `Chebyshev.theta 52428800` (segments 0..24),
- `H2`: cells `n < 116075` and two-sided bound on `Chebyshev.theta 104857600` (segments 25..49),
- `H3`: cells `116075 ≤ n < 689515` and two-sided bound on `Chebyshev.theta 178257920` (segments 50..84),
- `H4`: cells `689515 ≤ n < 1250000` (segments 85..119).
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1

open Real Chebyshev

/-- Certified two-sided bound on `Chebyshev.theta 52428800`. -/
def H1 : Prop :=
  (524215756647822605 : ℝ) / 10000000000 ≤ theta 52428800 ∧
  theta 52428800 ≤ (524218706888943275 : ℝ) / 10000000000

/-- Certified cells `n < 116075` and two-sided bound on `Chebyshev.theta 104857600` from `52428800`. -/
def H2 : Prop :=
  ((524215756647822605 : ℝ) / 10000000000 ≤ theta 52428800 ∧
   theta 52428800 ≤ (524218706888943275 : ℝ) / 10000000000) →
  ((1048486895342037883 : ℝ) / 10000000000 ≤ theta 104857600 ∧
   theta 104857600 ≤ (1048490576355745809 : ℝ) / 10000000000) ∧
  ∀ n : ℕ, n < 116075 →
    let a : ℝ := 90000000 + 128 * n
    let b := a + 128
    b - a / log b ^ 3 ≤ theta a ∧ theta b ≤ a + a / log b ^ 3

/-- Certified cells `116075 ≤ n < 689515` and two-sided bound on `Chebyshev.theta 178257920` from `104857600`. -/
def H3 : Prop :=
  ((1048486895342037883 : ℝ) / 10000000000 ≤ theta 104857600 ∧
   theta 104857600 ≤ (1048490576355745809 : ℝ) / 10000000000) →
  ((1782518664431869459 : ℝ) / 10000000000 ≤ theta 178257920 ∧
   theta 178257920 ≤ (1782523408892586471 : ℝ) / 10000000000) ∧
  ∀ n : ℕ, 116075 ≤ n → n < 689515 →
    let a : ℝ := 90000000 + 128 * n
    let b := a + 128
    b - a / log b ^ 3 ≤ theta a ∧ theta b ≤ a + a / log b ^ 3

/-- Certified cells `689515 ≤ n < 1250000` from `178257920`. -/
def H4 : Prop :=
  ((1782518664431869459 : ℝ) / 10000000000 ≤ theta 178257920 ∧
   theta 178257920 ≤ (1782523408892586471 : ℝ) / 10000000000) →
  ∀ n : ℕ, 689515 ≤ n → n < 1250000 →
    let a : ℝ := 90000000 + 128 * n
    let b := a + 128
    b - a / log b ^ 3 ≤ theta a ∧ theta b ≤ a + a / log b ^ 3

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 h3 h4 n hn
  have h2' := h2 h1
  by_cases hlt1 : n < 116075
  · exact h2'.2 n hlt1
  · have h3' := h3 h2'.1
    by_cases hlt2 : n < 689515
    · exact h3'.2 n (Nat.le_of_not_lt hlt1) hlt2
    · exact h4 h3'.1 n (Nat.le_of_not_lt hlt2) hn

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R1_H1_R1_H1_R1_H1_R1
