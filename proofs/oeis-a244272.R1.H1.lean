import OMAReductions.R_oeis_a244272_R1
import Mathlib
open Real

open Asymptotics Filter

theorem OMA.solution : OMA.R_oeis_a244272_R1.H1 := by
  intro h
  exact tendsto_natCast_atTop_iff.mp
    (h.symm.tendsto_atTop
      ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (div_pos (exp_pos _) (log_pos one_lt_two))))
