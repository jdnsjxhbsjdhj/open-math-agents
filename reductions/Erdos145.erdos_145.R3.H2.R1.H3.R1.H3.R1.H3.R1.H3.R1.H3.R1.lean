import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
Sharp sextuple-sieve and multi-bucket CRT refinement of the open higher-moment
dyadic decay window H3 (m >= 3):

- H1 (sharp sextuple-sieve and multi-bucket CRT regime, all m >= 3):
  pushes the unconditional cutoff from exponent 3 * m - 2 down to the sharp
  limits of the lattice-rank sextuple sieve and r-tuple CRT:
  * m = 3: exponent 19 / 3 (up to (k + 1)^45 in floor x ^ 3),
  * m = 4: exact exponent 28 / 3 (2^(28 * k) <= floor x ^ 3),
  * m >= 5: exponent 3 * m - 3 (up to (k + 1)^21 in floor x).
- H2 (sharpened open higher-moment window, all m >= 3):
  strictly below these thresholds and below the fifth-root gap threshold.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

open Filter Finset Classical
open scoped Topology BigOperators

/-- Unconditional sharp sextuple-sieve and multi-bucket CRT strip for all m >= 3. -/
def H1 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    (m = 3 → 2 ^ (19 * k) * (k + 1) ^ 45 ≤ ⌊x⌋₊ ^ 3) →
    (m = 4 → 2 ^ (28 * k) ≤ ⌊x⌋₊ ^ 3) →
    (5 ≤ m → 2 ^ ((3 * m - 3) * k) * (k + 1) ^ 21 ≤ ⌊x⌋₊) →
    ⌊x⌋₊ < 2 ^ ((3 * m - 2) * k) →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

/-- Remaining open higher-moment dyadic decay window strictly below the sharp sextuple/CRT limits. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    (m = 3 → ⌊x⌋₊ ^ 3 < 2 ^ (19 * k) * (k + 1) ^ 45) →
    (m = 4 → ⌊x⌋₊ ^ 3 < 2 ^ (28 * k)) →
    (5 ≤ m → ⌊x⌋₊ < 2 ^ ((3 * m - 3) * k) * (k + 1) ^ 21) →
    ⌊x⌋₊ < 2 ^ ((3 * m - 2) * k) →
    (2 ^ k / 2 - 1) ^ 5 < (2 * ⌊x⌋₊ + 5) * (Nat.log 2 (2 * ⌊x⌋₊ + 5) + 1) ^ 6 →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 m hm
  obtain ⟨C1, hC1, hev1⟩ := h1 m hm
  obtain ⟨C2, hC2, hev2⟩ := h2 m hm
  refine ⟨max C1 C2, le_trans hC1 (le_max_left _ _), ?_⟩
  filter_upwards [hev1, hev2, eventually_ge_atTop (0 : ℝ)] with x hx1 hx2 hx0 k hhi hfifth
  dsimp only
  by_cases hm3 : m = 3
  · by_cases hcut : 2 ^ (19 * k) * (k + 1) ^ 45 ≤ ⌊x⌋₊ ^ 3
    · exact (hx1 k (fun _ => hcut) (fun hm4 => by omega) (fun hm5 => by omega) hhi).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0)
    · exact (hx2 k (fun _ => Nat.lt_of_not_le hcut) (fun hm4 => by omega) (fun hm5 => by omega)
        hhi hfifth).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)
  · by_cases hm4 : m = 4
    · by_cases hcut : 2 ^ (28 * k) ≤ ⌊x⌋₊ ^ 3
      · exact (hx1 k (fun h => by omega) (fun _ => hcut) (fun hm5 => by omega) hhi).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0)
      · exact (hx2 k (fun h => by omega) (fun _ => Nat.lt_of_not_le hcut) (fun hm5 => by omega)
          hhi hfifth).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)
    · have hm5 : 5 ≤ m := by omega
      by_cases hcut : 2 ^ ((3 * m - 3) * k) * (k + 1) ^ 21 ≤ ⌊x⌋₊
      · exact (hx1 k (fun h => by omega) (fun h => by omega) (fun _ => hcut) hhi).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0)
      · exact (hx2 k (fun h => by omega) (fun h => by omega) (fun _ => Nat.lt_of_not_le hcut)
          hhi hfifth).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)

end OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
