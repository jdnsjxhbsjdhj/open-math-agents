import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1
import Mathlib

/-!
Refinement of the intermediate dyadic window for smoothly-covered non-squarefree
intervals by carving off the unconditional fourth-root and fifth-root emptiness regimes:

- H1 (fourth-root regime): 2^72 * (2 * floor x + 5) <= (2^k / 2 - 1)^4, where
  smoothBad is unconditionally empty by Filaseta's elementary second-difference method.
- H2 (fifth-root regime): (2 * floor x + 5) * (log2 (2 * floor x + 5) + 1)^6 <= (2^k / 2 - 1)^5
  below the fourth-root cutoff, where smoothBad is unconditionally empty by the
  Filaseta-Trifonov fifth-root squarefree gap theorem.
- H3 (sub-fifth-root window): the remaining open analytic regime below x^(1/5) * (log x)^(6/5).
-/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1

open Filter Finset Classical
open scoped Topology BigOperators

/-- Unconditional fourth-root emptiness of smoothly-covered non-squarefree intervals. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    ⌊x⌋₊ < 2 ^ (10 * m ^ 2 * k ^ 2) →
    (2 ^ k / 2 - 1) ^ 3 < 256 * (2 * ⌊x⌋₊ + 5) →
    2 ^ 72 * (2 * ⌊x⌋₊ + 5) ≤ (2 ^ k / 2 - 1) ^ 4 →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    smoothBad = ∅

/-- Unconditional fifth-root emptiness of smoothly-covered non-squarefree intervals. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    ⌊x⌋₊ < 2 ^ (10 * m ^ 2 * k ^ 2) →
    (2 ^ k / 2 - 1) ^ 4 < 2 ^ 72 * (2 * ⌊x⌋₊ + 5) →
    (2 * ⌊x⌋₊ + 5) * (Nat.log 2 (2 * ⌊x⌋₊ + 5) + 1) ^ 6 ≤ (2 ^ k / 2 - 1) ^ 5 →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    smoothBad = ∅

/-- Remaining open dyadic decay window strictly below the fifth-root gap threshold. -/
def H3 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    ⌊x⌋₊ < 2 ^ (10 * m ^ 2 * k ^ 2) →
    (2 ^ k / 2 - 1) ^ 5 < (2 * ⌊x⌋₊ + 5) * (Nat.log 2 (2 * ⌊x⌋₊ + 5) + 1) ^ 6 →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

theorem main : H1 → H2 → H3 → OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1.H3 := by
  intro h1 h2 h3 m hm
  have hev1 := h1 m hm
  have hev2 := h2 m hm
  obtain ⟨C, hC, hev3⟩ := h3 m hm
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev1, hev2, hev3, eventually_ge_atTop (0 : ℝ)] with x hx1 hx2 hx3 hx0 k hlow hcube
  dsimp only
  by_cases hfourth : 2 ^ 72 * (2 * ⌊x⌋₊ + 5) ≤ (2 ^ k / 2 - 1) ^ 4
  · have hempty := hx1 k hlow hcube hfourth
    dsimp only at hempty
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
    exact mul_nonneg hC hx0
  · have hlt4 : (2 ^ k / 2 - 1) ^ 4 < 2 ^ 72 * (2 * ⌊x⌋₊ + 5) := Nat.lt_of_not_le hfourth
    by_cases hfifth :
        (2 * ⌊x⌋₊ + 5) * (Nat.log 2 (2 * ⌊x⌋₊ + 5) + 1) ^ 6 ≤ (2 ^ k / 2 - 1) ^ 5
    · have hempty := hx2 k hlow hlt4 hfifth
      dsimp only at hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg hC hx0
    · have hlt5 :
          (2 ^ k / 2 - 1) ^ 5 < (2 * ⌊x⌋₊ + 5) * (Nat.log 2 (2 * ⌊x⌋₊ + 5) + 1) ^ 6 :=
        Nat.lt_of_not_le hfifth
      exact hx3 k hlow hlt5

end OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1
