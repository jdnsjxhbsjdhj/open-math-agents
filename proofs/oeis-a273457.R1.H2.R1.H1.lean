import OMAReductions.R_oeis_a273457_R1_H2_R1

/-!
Proof of `oeis-a273457.R1.H2.R1.H1`.
Immediate from `m ≤ 300 ≤ 15702604`.
-/

namespace OMA.P_oeis_a273457_R1_H2_R1_H1

theorem solve : OMA.R_oeis_a273457_R1_H2_R1.H1 := by
  intro m h1 _
  omega

end OMA.P_oeis_a273457_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a273457_R1_H2_R1.H1 :=
  OMA.P_oeis_a273457_R1_H2_R1_H1.solve
