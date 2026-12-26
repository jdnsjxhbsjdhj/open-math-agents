import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1
/- References:
lettucrisp, seed_dvd, fac_one and single_dvd (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.lean
lettucrisp, two_pow_add_one_dvd (2026), https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H2.R3.H4.R1.H2.R1.H2.R1.lean
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hsq _ _ _ ha4 _ _ hres _ _ _ _ _ _ _ h11
  have ha : 0 < padicValNat 2 n := by omega
  have hseed := seed_dvd ha4 (by decide : 11 % 2 = 1) h11
  have hpow := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H2_R1_H2_R1.two_pow_add_one_dvd hn ha
  rw [Nat.add_comm 1] at hseed
  have h397 : 397 ∣ n :=
    (by decide : 397 ∣ 2 ^ (2 * 11) + 1).trans (hseed.trans hpow)
  have hm := mem_pf hn.2.ne' (by norm_num : Nat.Prime 397) h397
  have hf := single_dvd hn hm
  rw [fac_one hn.2.ne' hsq hm (by decide) (by decide), pow_one] at hf
  have h199 : 199 ∣ n := odd_dvd (by decide)
    ((by decide : 199 ∣ 1 + 397).trans hf)
  have hm199 := mem_pf hn.2.ne' (by norm_num : Nat.Prime 199) h199
  exact ((hres 199 hm199 (by decide) (by decide) (by decide) (by decide)).2
    (by decide)).elim
