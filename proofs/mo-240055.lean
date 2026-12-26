import OMAStatements.S_mo_240055
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_240055.main := by
  intro σ ε c C f hε hc hC hσ h1 h2
  have ha : 0 < 1 / 2 - ε - σ := by linarith
  have hb : 0 < 1 - σ - σ := by linarith
  have ht : ∀ p : ℝ, 0 < p → Tendsto (fun y : ℝ => y ^ p) (𝓝[>] 0) (𝓝 0) := by
    intro p hp
    have h := (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto
    rw [Real.zero_rpow hp.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun y : ℝ => C * y ^ (1 / 2 - ε - σ) + c * y ^ (1 - σ - σ))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((ht _ ha).const_mul C).add ((ht _ hb).const_mul c)
  have hev : ∀ᶠ y : ℝ in 𝓝[>] 0,
      (1 : ℝ) ≤ C * y ^ (1 / 2 - ε - σ) + c * y ^ (1 - σ - σ) := by
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
    have h := (h1 y hy.1 hy.2).trans (h2 y hy.1 hy.2)
    have hp : 0 < y ^ σ := Real.rpow_pos_of_pos hy.1 σ
    rw [Real.rpow_sub hy.1 (1 / 2 - ε) σ, Real.rpow_sub hy.1 (1 - σ) σ,
      ← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ hp]
    linarith
  have := ge_of_tendsto hlim hev
  linarith
