import OMAReductions.R_arxiv_2603_00007_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_arxiv_2603_00007_R1_H1_R1_H1_R1.H2 := by
  intro d hd300 hd
  rcases hd with rfl | rfl <;> omega
