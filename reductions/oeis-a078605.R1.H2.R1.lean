import OMAReductions.R_oeis_a078605_R1
import Mathlib

/-!
# A two-step criterion for the amplitude of a cubic self-avoiding walk
Credit: @Zihanbubu. Source: https://oeis.org/A078605 and the mean
square displacement prediction in Slade's survey cited by the statement.

Use the residual logarithm after removing the proposed power law.
The local two-step errors may be summable even when first differences
have an alternating component that is not absolutely summable.
Summing two-step differences telescopes to a pair of neighboring
logarithms. One-step ratio control then separates the pair.
The ratio condition also rules out vanishing denominators eventually.
-/

namespace OMA.R_oeis_a078605_R1_H2_R1
open Filter Finset OMA.S_oeis_a078605
open scoped Topology

def H1 : Prop :=
  ∀ f : ℕ → ℝ,
    Summable (fun n => f (n+2) - f n) →
    Tendsto (fun n => f (n+1) - f n) atTop (𝓝 0) →
    ∃ L : ℝ, Tendsto f atTop (𝓝 L)

def H2 : Prop :=
  ∀ ν : ℝ, Tendsto (fun n : ℕ =>
    Real.log ((totalSquaredDisplacement n : ℝ) / ((walks n).card : ℝ)) /
      (2 * Real.log (n : ℝ))) atTop (𝓝 ν) →
  let Y := fun n : ℕ => (totalSquaredDisplacement n : ℝ) /
    ((walks n).card * Real.rpow (n : ℝ) (2 * ν))
  Summable (fun n => Real.log (Y (n+2)) - Real.log (Y n))

def H3 : Prop :=
  ∀ ν : ℝ, Tendsto (fun n : ℕ =>
    Real.log ((totalSquaredDisplacement n : ℝ) / ((walks n).card : ℝ)) /
      (2 * Real.log (n : ℝ))) atTop (𝓝 ν) →
  let Y := fun n : ℕ => (totalSquaredDisplacement n : ℝ) /
    ((walks n).card * Real.rpow (n : ℝ) (2 * ν))
  Tendsto (fun n => Y (n+1) / Y n) atTop (𝓝 1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a078605_R1.H2 := by
  intro criterion localErr ratio ν slope
  let Y := fun n : ℕ => (totalSquaredDisplacement n : ℝ) /
    ((walks n).card * Real.rpow (n : ℝ) (2 * ν))
  have h : Tendsto (fun n => Y (n+1) / Y n) atTop (𝓝 1) := ratio ν slope
  have pos : ∀ᶠ n in atTop, 0 < Y (n+1) ∧ 0 < Y n := by
    filter_upwards [h.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hn
    change 0 < Y (n+1) / Y n at hn
    have nonneg (m : ℕ) : 0 ≤ Y m := by
      exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    constructor
    · apply lt_of_le_of_ne (nonneg _)
      intro bad
      rw [← bad, zero_div] at hn
      exact lt_irrefl _ hn
    · apply lt_of_le_of_ne (nonneg _)
      intro bad
      rw [← bad, div_zero] at hn
      exact lt_irrefl _ hn
  have step : Tendsto (fun n => Real.log (Y (n+1)) - Real.log (Y n)) atTop (𝓝 0) := by
    have hl := h.log (by norm_num)
    rw [Real.log_one] at hl
    apply Tendsto.congr' _ hl
    filter_upwards [pos] with n hn
    exact Real.log_div hn.1.ne' hn.2.ne'
  obtain ⟨L,hL⟩ := criterion (fun n => Real.log (Y n)) (localErr ν slope) step
  refine ⟨Real.exp L, Real.exp_pos _, ?_⟩
  apply Tendsto.congr' _ hL.rexp
  filter_upwards [pos] with n hn
  exact Real.exp_log hn.2

end OMA.R_oeis_a078605_R1_H2_R1
