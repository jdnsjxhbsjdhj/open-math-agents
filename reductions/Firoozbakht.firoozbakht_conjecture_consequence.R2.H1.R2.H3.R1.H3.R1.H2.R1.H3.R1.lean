import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1
import Mathlib

-- Reduction Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R2.H3.R1.H3.R1.H2.R1.H3.R1
-- Credit: @bigdegenenergy

/-!
Sub-reduction of the Backlund-Turing lower bound
`OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1.H3`.

We split the horizontal segment `[1/2, 2]` at `σ = 1`.

* `H1` is the critical-strip part: the integral of `log ‖ζ(σ + i T)‖` over `[1/2, 1]`
  is at least `-(5/2 + (3/4) log T)` for `T ≥ 1000` (the Backlund-Jensen part).
* `H2` is the absolutely convergent part: the integral over `[1, 2]` is at least `-3/2`.
  This follows from `‖ζ(s)‖ ≥ 1 / ζ(σ) ≥ (σ - 1) / σ` for `σ > 1` (Moebius series),
  because the integral of `log ((σ - 1) / σ)` over `[1, 2]` is `-2 log 2 > -3/2`.

The main theorem needs no integrability hypothesis: if `log ‖ζ(· + i T)‖` is not
interval integrable on `[1/2, 2]`, then the interval integral is `0`, and the bound is
trivial because `4 + (3/4) log T > 0`.
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1

open Complex Real Set MeasureTheory

/-- Critical-strip part of the Backlund-Turing lower bound, on `[1/2, 1]`. -/
def H1 : Prop :=
  ∀ T : ℝ, 1000 ≤ T →
    -(5 / 2 + (3 / 4 : ℝ) * Real.log T) ≤
      ∫ σ in (1 / 2 : ℝ)..1, Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖

/-- Absolutely convergent part of the Backlund-Turing lower bound, on `[1, 2]`. -/
def H2 : Prop :=
  ∀ T : ℝ, 1000 ≤ T →
    -(3 / 2 : ℝ) ≤
      ∫ σ in (1 : ℝ)..2, Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖

theorem main : H1 → H2 →
    OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 T hT
  have hlog : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  set f : ℝ → ℝ := fun σ => Real.log ‖riemannZeta ((σ : ℂ) + (T : ℂ) * Complex.I)‖ with hf
  change -(4 + (3 / 4 : ℝ) * Real.log T) ≤ ∫ σ in (1 / 2 : ℝ)..2, f σ
  by_cases hint : IntervalIntegrable f volume (1 / 2 : ℝ) 2
  · have hA : IntervalIntegrable f volume (1 / 2 : ℝ) 1 := by
      apply hint.mono_set
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc le_rfl (by norm_num)
    have hB : IntervalIntegrable f volume (1 : ℝ) 2 := by
      apply hint.mono_set
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by norm_num) le_rfl
    rw [← intervalIntegral.integral_add_adjacent_intervals hA hB]
    have e1 := h1 T hT
    have e2 := h2 T hT
    change -(5 / 2 + (3 / 4 : ℝ) * Real.log T) ≤ ∫ σ in (1 / 2 : ℝ)..1, f σ at e1
    change -(3 / 2 : ℝ) ≤ ∫ σ in (1 : ℝ)..2, f σ at e2
    linarith
  · rw [intervalIntegral.integral_undef hint]
    linarith

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R2_H3_R1_H3_R1_H2_R1_H3_R1
