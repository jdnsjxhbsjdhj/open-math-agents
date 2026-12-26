import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R2
import Mathlib

-- Credit: @mattdax
-- Source: the Lander, Parkin, and Selfridge conjecture as stated in

/-! Proof of step H1 (case k ≤ 4) of the reduction of the Lander–Parkin–Selfridge conjecture.
Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R2.H1 := by
  intro k n m x y hk hn hm hx hy hxy hs
  by_contra h
  push_neg at h
  have hn3 : n ≤ 3 := by omega
  have hm3 : m ≤ 3 := by omega
  interval_cases n <;> interval_cases m <;> interval_cases k <;> (try omega) <;>
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, add_zero] at hs
  · exact hxy 0 0 (Nat.pow_left_injective (by norm_num) hs)
  · exact hxy 0 0 (Nat.pow_left_injective (by norm_num) hs)
  · exact fermatLastTheoremFour (y 0) (y 1) (x 0) (hy 0).ne' (hy 1).ne' (hx 0).ne' hs.symm
  · exact fermatLastTheoremFour (x 0) (x 1) (y 0) (hx 0).ne' (hx 1).ne' (hy 0).ne' hs
