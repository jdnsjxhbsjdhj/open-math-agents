import OMAReductions.R_Erdos642_erdos_642_R2
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos642_erdos_642_R2.H1 := by
  unfold OMA.R_Erdos642_erdos_642_R2.H1
  rintro ⟨C, hC⟩
  refine IsBigO.of_bound (C : ℝ) (Eventually.of_forall fun n => ?_)
  exact_mod_cast hC n
