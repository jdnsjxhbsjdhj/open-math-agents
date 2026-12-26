import OMAReductions.R_Erdos954_erdos_954_variants_upper_R2_H2_R1

open Erdos954

theorem OMA.solution : OMA.R_Erdos954_erdos_954_variants_upper_R2_H2_R1.H1 := by
  intro k i hi
  have step (n : ℕ) (h : i ≤ n + 1) : rosenAux (n + 1) i = rosenAux n i := by
    rw [rosenAux]
    exact if_neg (by omega : i ≠ n + 2)
  unfold rosen
  by_cases h : i ≤ k
  · induction k, h using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (step n (by omega)).trans (ih (by omega))
  · have he : i = k + 1 := by omega
    exact (step k hi).symm.trans (by rw [he])
