import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1
import Mathlib

/-!
Scale decomposition of the uniform dyadic decay hypothesis H3 for smoothly-covered
non-squarefree intervals into three regimes of the dyadic scale k:

- H1 (small and sub-exponential scales): 2^(10 * m^2 * k^2) <= floor x, handled
  unconditionally by an elementary prime-square covering and CRT sieve.
- H2 (large scales): 2^k / 2 - 1 >= 64 and (2^k / 2 - 1)^3 >= 256 * (2 * floor x + 5),
  where smoothBad is unconditionally empty by an elementary cube-root squarefree gap bound.
- H3 (intermediate window): the remaining open analytic regime
  exp(c * sqrt(log x) / m) < 2^k < C * x^(1/3).
-/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1

open Filter Finset Classical
open scoped Topology BigOperators

/-- Unconditional sub-exponential dyadic sieve bound for smoothly-covered intervals. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    2 ^ (10 * m ^ 2 * k ^ 2) ≤ ⌊x⌋₊ →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

/-- Unconditional cube-root emptiness of smoothly-covered non-squarefree intervals. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    64 ≤ 2 ^ k / 2 - 1 →
    256 * (2 * ⌊x⌋₊ + 5) ≤ (2 ^ k / 2 - 1) ^ 3 →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    smoothBad = ∅

/-- Intermediate dyadic decay window between the elementary CRT sieve and cube-root gap cutoffs. -/
def H3 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    ⌊x⌋₊ < 2 ^ (10 * m ^ 2 * k ^ 2) →
    (2 ^ k / 2 - 1) ^ 3 < 256 * (2 * ⌊x⌋₊ + 5) →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

theorem main : H1 → H2 → H3 → OMA.R_Erdos145_erdos_145_R3_H2_R1.H3 := by
  intro h1 h2 h3 m hm
  obtain ⟨C1, hC1, hev1⟩ := h1 m hm
  have hev2 := h2 m hm
  obtain ⟨C3, hC3, hev3⟩ := h3 m hm
  refine ⟨max C1 C3, le_trans hC1 (le_max_left _ _), ?_⟩
  filter_upwards [hev1, hev2, hev3,
    eventually_ge_atTop ((2 : ℝ) ^ (10 * m ^ 2 * 8 ^ 2)),
    eventually_ge_atTop (0 : ℝ)] with x hx1 hx2 hx3 hxbig hx0 k
  dsimp only
  by_cases hlow : 2 ^ (10 * m ^ 2 * k ^ 2) ≤ ⌊x⌋₊
  · exact (hx1 k hlow).trans (mul_le_mul_of_nonneg_right (le_max_left C1 C3) hx0)
  · have hlt : ⌊x⌋₊ < 2 ^ (10 * m ^ 2 * k ^ 2) := Nat.lt_of_not_le hlow
    by_cases hmid : (2 ^ k / 2 - 1) ^ 3 < 256 * (2 * ⌊x⌋₊ + 5)
    · exact (hx3 k hlt hmid).trans (mul_le_mul_of_nonneg_right (le_max_right C1 C3) hx0)
    · have hhigh : 256 * (2 * ⌊x⌋₊ + 5) ≤ (2 ^ k / 2 - 1) ^ 3 := Nat.le_of_not_lt hmid
      have hxfloor : 2 ^ (10 * m ^ 2 * 8 ^ 2) ≤ ⌊x⌋₊ := by
        apply (Nat.le_floor_iff hx0).2
        exact_mod_cast hxbig
      have hk_exp : 10 * m ^ 2 * 8 ^ 2 < 10 * m ^ 2 * k ^ 2 :=
        (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hxfloor hlt)
      have hm2pos : 0 < 10 * m ^ 2 := by positivity
      have hk2 : 8 ^ 2 < k ^ 2 := Nat.lt_of_mul_lt_mul_left hk_exp
      have hk8 : 8 < k := by nlinarith
      have hpow : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk8
      have h64 : 64 ≤ 2 ^ k / 2 - 1 := by omega
      have hempty := hx2 k h64 hhigh
      dsimp only at hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact mul_nonneg (le_trans hC1 (le_max_left _ _)) hx0

end OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1
