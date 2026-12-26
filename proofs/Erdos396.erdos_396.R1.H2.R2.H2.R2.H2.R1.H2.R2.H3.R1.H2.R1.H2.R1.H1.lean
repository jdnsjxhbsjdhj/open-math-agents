import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1
open Finset

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R2.H3.R1.H2.R1.H2.R1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro p n hp
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega) (Nat.lt_add_one _)]
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_Icc, mem_Ico] at hj ⊢
  rw [show 2 * n - n = n by omega]
  omega
