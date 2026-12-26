import OMAReductions.R_Erdos1029_erdos_1029_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H2_R2.H1 := by
  intro f ε K S h s k m hk hm
  refine le_trans (b := Real.exp (∑ j ∈ Finset.Ico k m, ε j) * f m) ?_ ?_
  · induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hl := (h m (hk.trans hm)).2.2
      rw [Finset.sum_Ico_succ_top hm, Real.exp_add, mul_assoc]
      exact ih.trans (by gcongr)
  · have hf := (h m (hk.trans hm)).1
    gcongr
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hk)
      fun j hj _ => (h j (Finset.mem_Ico.mp hj).1).2.1).trans (s m (hk.trans hm))
