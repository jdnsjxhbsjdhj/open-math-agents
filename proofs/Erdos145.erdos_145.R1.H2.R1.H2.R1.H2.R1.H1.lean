import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The trivial count of starting points: at most 2 floor x + 5, below 7x. -/

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x hx k
  beta_reduce
  have hc := Finset.card_filter_le (Finset.range (2 * ⌊x⌋₊ + 5))
    (fun v => ∀ j ∈ Finset.Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j))
  rw [Finset.card_range] at hc
  have hf : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hc' : (((Finset.range (2 * ⌊x⌋₊ + 5)).filter
      (fun v => ∀ j ∈ Finset.Ioo 0 (2^k/2 : ℕ), ¬ Squarefree (v+j))).card : ℝ)
      ≤ 2 * (⌊x⌋₊ : ℝ) + 5 := by exact_mod_cast hc
  linarith
