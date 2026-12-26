import OMAReductions.R_Erdos323_erdos_323_parts_i_R2_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_i_R2_H2_R1_H2_R1.H1 := by
  intro k B s
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ ≤ ∑ _v : Fin k → Fin B, (1 : ℕ) := by
      refine sum_le_sum fun v _ => ?_
      rw [sum_ite_eq]
      split <;> simp
    _ = B^k := by simp [Fintype.card_fun]
