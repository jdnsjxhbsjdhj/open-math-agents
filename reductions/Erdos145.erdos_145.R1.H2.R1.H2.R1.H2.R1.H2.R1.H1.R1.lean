import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Distribution range for runs of non-squarefree numbers, split at the scale
((2^n)^k)^4 = x. With h = 2^k, the short-run range h^(4n) <= x is the classical
range: there the run count follows from tuple asymptotics for squarefree numbers
(Mirsky type, error x^(2/3+eps)) applied to the first O(n log h) positions of
the run. The middle range h^n <= x < h^(4n) is the open core: it asks for gap
moments of order beyond 11/3. -/
-- Credit: @bigdegenenergy

namespace OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
open Finset Filter
open scoped Topology

/-- Short-run range: ((2^n)^k)^4 at most x. -/
def H1 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  ∀ n : ℕ, 4 ≤ n → ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, K ≤ k →
    (((2:ℝ)^n)^k)^4 ≤ x → ((2:ℝ)^n)^k * ((bad x k).card : ℝ) ≤ C*x

/-- Middle range: (2^n)^k at most x, but x below ((2^n)^k)^4 (open core). -/
def H2 : Prop :=
  let bad (x : ℝ) (k : ℕ) := (range (2 * ⌊x⌋₊ + 5)).filter fun v =>
    ∀ j ∈ Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j)
  ∀ n : ℕ, 4 ≤ n → ∃ K : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, ∀ k : ℕ, K ≤ k →
    ((2:ℝ)^n)^k ≤ x → x < (((2:ℝ)^n)^k)^4 → ((2:ℝ)^n)^k * ((bad x k).card : ℝ) ≤ C*x

theorem main : H1 → H2 → OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro small mid n hn
  obtain ⟨K1, C1, hC1, hb1⟩ := small n hn
  obtain ⟨K2, C2, hC2, hb2⟩ := mid n hn
  refine ⟨max K1 K2, max C1 C2, lt_max_of_lt_left hC1, ?_⟩
  filter_upwards [hb1, hb2, eventually_ge_atTop (0:ℝ)] with x h1 h2 x0
  intro k hk hkx
  by_cases h : (((2:ℝ)^n)^k)^4 ≤ x
  · exact le_trans (h1 k (le_trans (le_max_left _ _) hk) h)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) x0)
  · exact le_trans (h2 k (le_trans (le_max_right _ _) hk) hkx (lt_of_not_ge h))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) x0)

end OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
