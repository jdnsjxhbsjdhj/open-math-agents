import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-
Credit: @Energetix39

If 24 ≤ padicValNat 2 n then n is nonzero and divisible by 2 ^ 24, so n > 300: this bounded case is empty.
-/

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n hle _ h24
  have hn : n ≠ 0 := by
    rintro rfl
    simp at h24
  have hd : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
  have h1 : 2 ^ 24 ∣ n := (pow_dvd_pow 2 h24).trans hd
  have h2 : 2 ^ 24 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h1
  norm_num at h2
  exact absurd h2 (by omega)
