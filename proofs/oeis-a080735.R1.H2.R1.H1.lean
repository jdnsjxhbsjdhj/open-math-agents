import OMAReductions.R_oeis_a080735_R1_H2_R1

-- Step oeis-a080735.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a080735.R1.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ x y : ℕ, 2 ≤ x → 2 ≤ y → x.Coprime y → {i : ℕ | (a x y i).Prime}.Infinite

theorem OMA.solution : OMA.R_oeis_a080735_R1_H2_R1.H1 :=
  OMA.R_oeis_a080735_R1_H2_R1.clock
