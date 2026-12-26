import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
Refinement of the sub-fifth-root dyadic decay window H3 for smoothly-covered
non-squarefree intervals into three regimes:

- H1 (polynomial-scale CRT sieve, all m >= 2): 2^((m^2 + m) * k) <= floor x,
  handled unconditionally by an elementary m-tuple double-counting CRT sieve
  and Chebyshev prime bounds.
- H2 (quadratic weight strip, m = 2): floor x < 2^(6 * k) below the fifth-root
  cutoff, which lies inside the unconditional Hooley / GHH range r = 2 < 8/3.
- H3 (open higher-moment window, m >= 3): floor x < 2^((m^2 + m) * k) below
  the fifth-root cutoff, corresponding to fourth and higher squarefree-gap moments.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1

open Filter Finset Classical
open scoped Topology BigOperators

/-- Unconditional polynomial-scale dyadic CRT sieve bound for smoothly-covered intervals. -/
def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    2 ^ ((m ^ 2 + m) * k) ≤ ⌊x⌋₊ →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

/-- Unconditional quadratic-weight strip m = 2 between x^(1/6) and the fifth-root cutoff. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    ⌊x⌋₊ < 2 ^ (6 * k) →
    (2 ^ k / 2 - 1) ^ 5 < (2 * ⌊x⌋₊ + 5) * (Nat.log 2 (2 * ⌊x⌋₊ + 5) + 1) ^ 6 →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ 2 * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ 2) ^ k * (smoothBad.card : ℝ) ≤ C * x

/-- Remaining open dyadic decay window for m >= 3 above the polynomial CRT sieve cutoff. -/
def H3 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ,
    ⌊x⌋₊ < 2 ^ ((m ^ 2 + m) * k) →
    (2 ^ k / 2 - 1) ^ 5 < (2 * ⌊x⌋₊ + 5) * (Nat.log 2 (2 * ⌊x⌋₊ + 5) + 1) ^ 6 →
    let smoothBad := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
      ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ C * x

theorem main : H1 → H2 → H3 → OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1.H3 := by
  intro h1 h2 h3 m hm
  obtain ⟨C1, hC1, hev1⟩ := h1 m hm
  by_cases hm2 : m = 2
  · subst hm2
    obtain ⟨C2, hC2, hev2⟩ := h2
    refine ⟨max C1 C2, le_trans hC1 (le_max_left _ _), ?_⟩
    filter_upwards [hev1, hev2, eventually_ge_atTop (0 : ℝ)] with x hx1 hx2 hx0 k _hlow hfifth
    dsimp only
    by_cases hpoly : 2 ^ ((2 ^ 2 + 2) * k) ≤ ⌊x⌋₊
    · exact (hx1 k hpoly).trans (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hx0)
    · have hlt : ⌊x⌋₊ < 2 ^ (6 * k) := by
        have h := Nat.lt_of_not_le hpoly
        simpa only [show (2 ^ 2 + 2 : ℕ) = 6 by decide] using h
      have h2 := (hx2 k hlt hfifth).trans (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hx0)
      refine (le_of_eq ?_).trans h2
      apply congrArg (fun n : ℕ => ((2 : ℝ) ^ 2) ^ k * (n : ℝ))
      apply congrArg Finset.card
      ext v
      simp only [Finset.mem_filter]
  · have hm3 : 3 ≤ m := by omega
    obtain ⟨C3, hC3, hev3⟩ := h3 m hm3
    refine ⟨max C1 C3, le_trans hC1 (le_max_left _ _), ?_⟩
    filter_upwards [hev1, hev3, eventually_ge_atTop (0 : ℝ)] with x hx1 hx3 hx0 k _hlow hfifth
    dsimp only
    by_cases hpoly : 2 ^ ((m ^ 2 + m) * k) ≤ ⌊x⌋₊
    · exact (hx1 k hpoly).trans (mul_le_mul_of_nonneg_right (le_max_left C1 C3) hx0)
    · have hlt : ⌊x⌋₊ < 2 ^ ((m ^ 2 + m) * k) := Nat.lt_of_not_le hpoly
      exact (hx3 k hlt hfifth).trans (mul_le_mul_of_nonneg_right (le_max_right C1 C3) hx0)

end OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1
