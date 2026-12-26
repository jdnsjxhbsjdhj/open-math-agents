import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
Refinement of the higher-moment dyadic decay window H3 (m >= 3) into three regimes:

- H1 (elementary multi-bucket CRT and quadratic-uniqueness sieve, all m >= 3):
  2^((3 * m - 1) * k) <= floor x, improving the polynomial CRT cutoff from
  quadratic exponent m^2 + m down to linear exponent 3 * m - 1.
- H2 (sextuple-sieve and multi-bucket CRT strip, all m >= 3):
  2^((3 * m - 2) * k) <= floor x < 2^((3 * m - 1) * k), which lies strictly inside
  the unconditional GHH sextuple-count and multi-bucket CRT range for every m >= 3.
- H3 (narrowed open higher-moment window, all m >= 3):
  floor x < 2^((3 * m - 2) * k) below the fifth-root gap threshold.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1

open Filter Finset Classical
open scoped Topology BigOperators

/-- Unconditional multi-bucket CRT and quadratic-uniqueness bound for m >= 3. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    2 ^ ((3 * m - 1) * k) ≤ ⌊x⌋₊ →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

/-- Unconditional sextuple-sieve strip between 2^((3*m-2)*k) and 2^((3*m-1)*k). -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    2 ^ ((3 * m - 2) * k) ≤ ⌊x⌋₊ →
    ⌊x⌋₊ < 2 ^ ((3 * m - 1) * k) →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

/-- Remaining open higher-moment dyadic decay window for m >= 3 above x^(1/(3*m-2)). -/
def H3 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    ⌊x⌋₊ < 2 ^ ((3 * m - 2) * k) →
    (2 ^ k / 2 - 1) ^ 5 < (2 * ⌊x⌋₊ + 5) * (Nat.log 2 (2 * ⌊x⌋₊ + 5) + 1) ^ 6 →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

theorem main : H1 → H2 → H3 → OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 m hm
  obtain ⟨C1, hC1, hev1⟩ := h1 m hm
  obtain ⟨C2, hC2, hev2⟩ := h2 m hm
  obtain ⟨C3, hC3, hev3⟩ := h3 m hm
  refine ⟨max C1 (max C2 C3), le_trans hC1 (le_max_left _ _), ?_⟩
  filter_upwards [hev1, hev2, hev3, eventually_ge_atTop (0 : ℝ)] with x hx1 hx2 hx3 hx0 k _hlow hfifth
  dsimp only
  by_cases hA : 2 ^ ((3 * m - 1) * k) ≤ ⌊x⌋₊
  · exact (hx1 k hA).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0)
  · have hAlt : ⌊x⌋₊ < 2 ^ ((3 * m - 1) * k) := Nat.lt_of_not_le hA
    by_cases hB : 2 ^ ((3 * m - 2) * k) ≤ ⌊x⌋₊
    · exact (hx2 k hB hAlt).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_left C2 C3) (le_max_right _ _)) hx0)
    · have hBlt : ⌊x⌋₊ < 2 ^ ((3 * m - 2) * k) := Nat.lt_of_not_le hB
      exact (hx3 k hBlt hfifth).trans
        (mul_le_mul_of_nonneg_right (le_trans (le_max_right C2 C3) (le_max_right _ _)) hx0)

end OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
