import OMAReductions.R_oeis_a364654_R1_H2_R1_H1_R1

/-!
Prove `OMA.R_oeis_a364654_R1_H2_R1_H1_R1.H1` vacuously:
`29 ∣ t` and `49 ∣ t` with `Nat.Coprime 29 49` give `1421 ∣ t`.
Since `25 < t`, `1421 ≤ t`, contradicting `t ≤ 325`.
-/

theorem OMA.solution : OMA.R_oeis_a364654_R1_H2_R1_H1_R1.H1 := by
  intro t hlo hhi h29 _ h49 _ _
  have h1421 : 1421 ∣ t :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (show Nat.Coprime 29 49 by norm_num) h29 h49
  exact absurd (Nat.le_of_dvd (by omega) h1421) (by omega)
