import OMAReductions.R_arxiv_2511_19744_R1_H1_R2_H1_R1

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H1_R2_H1_R1.H1 := by
  intro n hpos hle hdvd
  have h := Nat.le_of_dvd hpos hdvd
  omega
