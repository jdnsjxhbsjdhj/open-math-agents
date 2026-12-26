import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Split the long-run count at the scale where (2^n)^k reaches x. Below it
the count of starts is a density question for runs of non-squarefree numbers.
Above it the bound needs no run at all, which is a maximal-gap statement. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset Filter
open scoped Topology

/-- Distribution range: runs with (2^n)^k at most x. -/
def H1 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  ∀ n : ℕ, 4 ≤ n → ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, K ≤ k →
    ((2:ℝ)^n)^k ≤ x → ((2:ℝ)^n)^k * ((bad x k).card : ℝ) ≤ C*x

/-- Maximal-gap range: no run of that length starts below 2x+5 when x is below (2^n)^k. -/
def H2 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  ∀ n : ℕ, 4 ≤ n → ∃ K : ℕ, ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, K ≤ k →
    x < ((2:ℝ)^n)^k → (bad x k).card = 0

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro dist gap n hn
  obtain ⟨K1, C, hC, hb1⟩ := dist n hn
  obtain ⟨K2, hb2⟩ := gap n hn
  refine ⟨max K1 K2, C, hC, ?_⟩
  filter_upwards [hb1, hb2, eventually_ge_atTop (0:ℝ)] with x h1 h2 x0
  intro k hk
  by_cases h : ((2:ℝ)^n)^k ≤ x
  · exact h1 k (le_trans (le_max_left _ _) hk) h
  · have e := h2 k (le_trans (le_max_right _ _) hk) (lt_of_not_ge h)
    rw [e, Nat.cast_zero, mul_zero]
    exact mul_nonneg hC.le x0

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1
