import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1_H1_R1

/-!
Proof of `Arxiv.2501.03234.conjecture_4_2.R1.H2.R1.H1.R1.H1`:
the domain `p ≤ 300` and `100000 ≤ p` is empty.
-/

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R1_H1_R1.H1 := by
  intro p hle _ hge
  omega
