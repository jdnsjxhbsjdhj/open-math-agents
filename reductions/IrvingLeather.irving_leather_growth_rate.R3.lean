import FormalConjectures.Paper.IrvingLeatherStableMatchings

/-!
# Cauchy Convergence and Vanishing-Gap Decomposition for Irving–Leather Growth Rate (`R3`)

Reduces `IrvingLeather.irving_leather_growth_rate` via completeness of `ℝ`:
- `H1`: Cauchy convergence of `n ↦ (maxStableMatchings (n + 1)) ^ (1 / (n + 1))`.
- `H2`: Vanishing difference between the `maxStableMatchings` growth sequence and the
  `irvingLeatherCount` growth sequence as the index tends to `∞`.
-/

namespace OMA.R_IrvingLeather_irving_leather_growth_rate_R3

open Filter Topology IrvingLeather

/-- Cauchy convergence of the normalized maximum stable-matching growth sequence. -/
def H1 : Prop :=
  CauchySeq (fun n : ℕ ↦
    Real.rpow (maxStableMatchings (n + 1) : ℝ) (1 / ((n : ℝ) + 1)))

/-- The difference between the two growth-rate sequences tends to `0`. -/
def H2 : Prop :=
  Tendsto (fun k : ℕ ↦
    Real.rpow (irvingLeatherCount k : ℝ) (1 / (2 : ℝ) ^ k) -
    Real.rpow (maxStableMatchings (k + 1) : ℝ) (1 / ((k : ℝ) + 1))) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @IrvingLeather.irving_leather_growth_rate := by
  intro h1 h2
  rcases cauchySeq_tendsto_of_complete h1 with ⟨c, hc⟩
  refine ⟨c, hc, ?_⟩
  have hsum := h2.add hc
  rw [zero_add] at hsum
  refine hsum.congr (fun k => ?_)
  ring

end OMA.R_IrvingLeather_irving_leather_growth_rate_R3
