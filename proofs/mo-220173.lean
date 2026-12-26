import OMAStatements.S_mo_220173

/-!
Source: https://mathoverflow.net/questions/220173
Credit: @Kay0k1

For the complex pair of pants x+y=1, the largest two normalized logarithmic weights differ by at most log(2)/s. This gives one-sided tropical convergence in the torus chart, without a global almost toric degeneration.
-/

open OMA.S_mo_220173

theorem OMA.solution : type_of% @OMA.S_mo_220173.main := by
  intro x y s h hx hy hs
  have bound : ∀ u v w : ℂ, u ≠ 0 → v ≠ 0 → w ≠ 0 → ‖u‖ ≤ ‖v‖ + ‖w‖ →
      Real.log ‖u‖ / s ≤ max (Real.log ‖v‖ / s) (Real.log ‖w‖ / s) + Real.log 2 / s := by
    intro u v w hu hv hw H
    have aux : ∀ z : ℂ, z ≠ 0 → ‖u‖ ≤ ‖z‖ * 2 →
        Real.log ‖u‖ / s ≤ Real.log ‖z‖ / s + Real.log 2 / s := by
      intro z hz hz'
      have l := Real.log_le_log (norm_pos_iff.mpr hu) hz'
      rw [Real.log_mul (norm_ne_zero_iff.mpr hz) (by norm_num)] at l
      rw [← add_div]
      exact div_le_div_of_nonneg_right l hs.le
    rcases le_total ‖v‖ ‖w‖ with hvw | hwv
    · exact (aux w hw (by linarith)).trans (add_le_add_left (le_max_right _ _) _)
    · exact (aux v hv (by linarith)).trans (add_le_add_left (le_max_left _ _) _)
  have A := bound x y 1 hx hy one_ne_zero (by
    rw [add_comm]; simpa [show 1 - y = x by linear_combination -h] using norm_sub_le (1 : ℂ) y)
  have B := bound y x 1 hy hx one_ne_zero (by
    rw [add_comm]; simpa [show 1 - x = y by linear_combination -h] using norm_sub_le (1 : ℂ) x)
  have C := bound 1 x y one_ne_zero hx hy (by simpa [h] using norm_add_le x y)
  simpa using And.intro A (And.intro B C)
