import OMAReductions.R_oeis_a346298_R1

theorem OMA.solution : OMA.R_oeis_a346298_R1.H1 := by
  intro a ha i j heq
  rcases lt_trichotomy i j with hij | hij | hji
  · exact False.elim ((ha j).1.1 i hij heq)
  · exact hij
  · exact False.elim ((ha i).1.1 j hji heq.symm)
