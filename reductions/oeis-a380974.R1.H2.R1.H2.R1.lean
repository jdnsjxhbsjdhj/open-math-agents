import OMAReductions.R_oeis_a380974_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a380974.R1.H2.R1 at m = 10001. -/

namespace OMA.R_oeis_a380974_R1_H2_R1_H2_R1

open OMA.S_oeis_a380974

private lemma scan_1002_1211 :
    ∀ m ∈ Finset.Icc 1002 1211, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_1212_1421 :
    ∀ m ∈ Finset.Icc 1212 1421, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_1422_1631 :
    ∀ m ∈ Finset.Icc 1422 1631, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_1632_1841 :
    ∀ m ∈ Finset.Icc 1632 1841, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_1842_2051 :
    ∀ m ∈ Finset.Icc 1842 2051, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_2052_2261 :
    ∀ m ∈ Finset.Icc 2052 2261, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_2262_2471 :
    ∀ m ∈ Finset.Icc 2262 2471, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_2472_2681 :
    ∀ m ∈ Finset.Icc 2472 2681, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_2682_2891 :
    ∀ m ∈ Finset.Icc 2682 2891, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_2892_3101 :
    ∀ m ∈ Finset.Icc 2892 3101, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_3102_3311 :
    ∀ m ∈ Finset.Icc 3102 3311, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_3312_3521 :
    ∀ m ∈ Finset.Icc 3312 3521, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_3522_3731 :
    ∀ m ∈ Finset.Icc 3522 3731, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_3732_3941 :
    ∀ m ∈ Finset.Icc 3732 3941, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_3942_4151 :
    ∀ m ∈ Finset.Icc 3942 4151, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_4152_4361 :
    ∀ m ∈ Finset.Icc 4152 4361, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_4362_4571 :
    ∀ m ∈ Finset.Icc 4362 4571, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_4572_4781 :
    ∀ m ∈ Finset.Icc 4572 4781, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_4782_4991 :
    ∀ m ∈ Finset.Icc 4782 4991, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_4992_5201 :
    ∀ m ∈ Finset.Icc 4992 5201, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_5202_5411 :
    ∀ m ∈ Finset.Icc 5202 5411, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_5412_5621 :
    ∀ m ∈ Finset.Icc 5412 5621, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_5622_5831 :
    ∀ m ∈ Finset.Icc 5622 5831, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_5832_6041 :
    ∀ m ∈ Finset.Icc 5832 6041, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_6042_6251 :
    ∀ m ∈ Finset.Icc 6042 6251, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_6252_6461 :
    ∀ m ∈ Finset.Icc 6252 6461, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_6462_6671 :
    ∀ m ∈ Finset.Icc 6462 6671, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_6672_6881 :
    ∀ m ∈ Finset.Icc 6672 6881, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_6882_7091 :
    ∀ m ∈ Finset.Icc 6882 7091, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_7092_7301 :
    ∀ m ∈ Finset.Icc 7092 7301, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_7302_7511 :
    ∀ m ∈ Finset.Icc 7302 7511, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_7512_7721 :
    ∀ m ∈ Finset.Icc 7512 7721, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_7722_7931 :
    ∀ m ∈ Finset.Icc 7722 7931, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_7932_8141 :
    ∀ m ∈ Finset.Icc 7932 8141, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_8142_8351 :
    ∀ m ∈ Finset.Icc 8142 8351, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_8352_8561 :
    ∀ m ∈ Finset.Icc 8352 8561, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_8562_8771 :
    ∀ m ∈ Finset.Icc 8562 8771, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_8772_8981 :
    ∀ m ∈ Finset.Icc 8772 8981, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_8982_9191 :
    ∀ m ∈ Finset.Icc 8982 9191, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_9192_9401 :
    ∀ m ∈ Finset.Icc 9192 9401, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_9402_9611 :
    ∀ m ∈ Finset.Icc 9402 9611, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_9612_9821 :
    ∀ m ∈ Finset.Icc 9612 9821, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

private lemma scan_9822_10001 :
    ∀ m ∈ Finset.Icc 9822 10001, (Nat.digits 10 (m * (m - 1))).toFinset.card = 2 →
      m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by decide +kernel

def H1 : Prop := ∀ m : ℕ, 1001 < m → m ≤ 10001 → P m → ∃ k : ℕ, let t := 10 ^ (3 + k); m = (t + 2) / 6 ∨ m = (t + 2) / 3 ∨ m = (2 * t + 1) / 3 ∨ m = t ∨ m = t + 1

def H2 : Prop := ∀ m : ℕ, 10001 < m → P m → ∃ k : ℕ, let t := 10 ^ (3 + k); m = (t + 2) / 6 ∨ m = (t + 2) / 3 ∨ m = (2 * t + 1) / 3 ∨ m = t ∨ m = t + 1

theorem H1_holds : H1 := by
  intro m hlo hhi hp
  have hcases : m = 1667 ∨ m = 3334 ∨ m = 6667 ∨ m = 10000 ∨ m = 10001 := by
    by_cases h0 : m ≤ 1211
    · exact scan_1002_1211 m (Finset.mem_Icc.mpr ⟨by omega, h0⟩) hp
    ·
      by_cases h1 : m ≤ 1421
      · exact scan_1212_1421 m (Finset.mem_Icc.mpr ⟨by omega, h1⟩) hp
      ·
        by_cases h2 : m ≤ 1631
        · exact scan_1422_1631 m (Finset.mem_Icc.mpr ⟨by omega, h2⟩) hp
        ·
          by_cases h3 : m ≤ 1841
          · exact scan_1632_1841 m (Finset.mem_Icc.mpr ⟨by omega, h3⟩) hp
          ·
            by_cases h4 : m ≤ 2051
            · exact scan_1842_2051 m (Finset.mem_Icc.mpr ⟨by omega, h4⟩) hp
            ·
              by_cases h5 : m ≤ 2261
              · exact scan_2052_2261 m (Finset.mem_Icc.mpr ⟨by omega, h5⟩) hp
              ·
                by_cases h6 : m ≤ 2471
                · exact scan_2262_2471 m (Finset.mem_Icc.mpr ⟨by omega, h6⟩) hp
                ·
                  by_cases h7 : m ≤ 2681
                  · exact scan_2472_2681 m (Finset.mem_Icc.mpr ⟨by omega, h7⟩) hp
                  ·
                    by_cases h8 : m ≤ 2891
                    · exact scan_2682_2891 m (Finset.mem_Icc.mpr ⟨by omega, h8⟩) hp
                    ·
                      by_cases h9 : m ≤ 3101
                      · exact scan_2892_3101 m (Finset.mem_Icc.mpr ⟨by omega, h9⟩) hp
                      ·
                        by_cases h10 : m ≤ 3311
                        · exact scan_3102_3311 m (Finset.mem_Icc.mpr ⟨by omega, h10⟩) hp
                        ·
                          by_cases h11 : m ≤ 3521
                          · exact scan_3312_3521 m (Finset.mem_Icc.mpr ⟨by omega, h11⟩) hp
                          ·
                            by_cases h12 : m ≤ 3731
                            · exact scan_3522_3731 m (Finset.mem_Icc.mpr ⟨by omega, h12⟩) hp
                            ·
                              by_cases h13 : m ≤ 3941
                              · exact scan_3732_3941 m (Finset.mem_Icc.mpr ⟨by omega, h13⟩) hp
                              ·
                                by_cases h14 : m ≤ 4151
                                · exact scan_3942_4151 m (Finset.mem_Icc.mpr ⟨by omega, h14⟩) hp
                                ·
                                  by_cases h15 : m ≤ 4361
                                  · exact scan_4152_4361 m (Finset.mem_Icc.mpr ⟨by omega, h15⟩) hp
                                  ·
                                    by_cases h16 : m ≤ 4571
                                    · exact scan_4362_4571 m (Finset.mem_Icc.mpr ⟨by omega, h16⟩) hp
                                    ·
                                      by_cases h17 : m ≤ 4781
                                      · exact scan_4572_4781 m (Finset.mem_Icc.mpr ⟨by omega, h17⟩) hp
                                      ·
                                        by_cases h18 : m ≤ 4991
                                        · exact scan_4782_4991 m (Finset.mem_Icc.mpr ⟨by omega, h18⟩) hp
                                        ·
                                          by_cases h19 : m ≤ 5201
                                          · exact scan_4992_5201 m (Finset.mem_Icc.mpr ⟨by omega, h19⟩) hp
                                          ·
                                            by_cases h20 : m ≤ 5411
                                            · exact scan_5202_5411 m (Finset.mem_Icc.mpr ⟨by omega, h20⟩) hp
                                            ·
                                              by_cases h21 : m ≤ 5621
                                              · exact scan_5412_5621 m (Finset.mem_Icc.mpr ⟨by omega, h21⟩) hp
                                              ·
                                                by_cases h22 : m ≤ 5831
                                                · exact scan_5622_5831 m (Finset.mem_Icc.mpr ⟨by omega, h22⟩) hp
                                                ·
                                                  by_cases h23 : m ≤ 6041
                                                  · exact scan_5832_6041 m (Finset.mem_Icc.mpr ⟨by omega, h23⟩) hp
                                                  ·
                                                    by_cases h24 : m ≤ 6251
                                                    · exact scan_6042_6251 m (Finset.mem_Icc.mpr ⟨by omega, h24⟩) hp
                                                    ·
                                                      by_cases h25 : m ≤ 6461
                                                      · exact scan_6252_6461 m (Finset.mem_Icc.mpr ⟨by omega, h25⟩) hp
                                                      ·
                                                        by_cases h26 : m ≤ 6671
                                                        · exact scan_6462_6671 m (Finset.mem_Icc.mpr ⟨by omega, h26⟩) hp
                                                        ·
                                                          by_cases h27 : m ≤ 6881
                                                          · exact scan_6672_6881 m (Finset.mem_Icc.mpr ⟨by omega, h27⟩) hp
                                                          ·
                                                            by_cases h28 : m ≤ 7091
                                                            · exact scan_6882_7091 m (Finset.mem_Icc.mpr ⟨by omega, h28⟩) hp
                                                            ·
                                                              by_cases h29 : m ≤ 7301
                                                              · exact scan_7092_7301 m (Finset.mem_Icc.mpr ⟨by omega, h29⟩) hp
                                                              ·
                                                                by_cases h30 : m ≤ 7511
                                                                · exact scan_7302_7511 m (Finset.mem_Icc.mpr ⟨by omega, h30⟩) hp
                                                                ·
                                                                  by_cases h31 : m ≤ 7721
                                                                  · exact scan_7512_7721 m (Finset.mem_Icc.mpr ⟨by omega, h31⟩) hp
                                                                  ·
                                                                    by_cases h32 : m ≤ 7931
                                                                    · exact scan_7722_7931 m (Finset.mem_Icc.mpr ⟨by omega, h32⟩) hp
                                                                    ·
                                                                      by_cases h33 : m ≤ 8141
                                                                      · exact scan_7932_8141 m (Finset.mem_Icc.mpr ⟨by omega, h33⟩) hp
                                                                      ·
                                                                        by_cases h34 : m ≤ 8351
                                                                        · exact scan_8142_8351 m (Finset.mem_Icc.mpr ⟨by omega, h34⟩) hp
                                                                        ·
                                                                          by_cases h35 : m ≤ 8561
                                                                          · exact scan_8352_8561 m (Finset.mem_Icc.mpr ⟨by omega, h35⟩) hp
                                                                          ·
                                                                            by_cases h36 : m ≤ 8771
                                                                            · exact scan_8562_8771 m (Finset.mem_Icc.mpr ⟨by omega, h36⟩) hp
                                                                            ·
                                                                              by_cases h37 : m ≤ 8981
                                                                              · exact scan_8772_8981 m (Finset.mem_Icc.mpr ⟨by omega, h37⟩) hp
                                                                              ·
                                                                                by_cases h38 : m ≤ 9191
                                                                                · exact scan_8982_9191 m (Finset.mem_Icc.mpr ⟨by omega, h38⟩) hp
                                                                                ·
                                                                                  by_cases h39 : m ≤ 9401
                                                                                  · exact scan_9192_9401 m (Finset.mem_Icc.mpr ⟨by omega, h39⟩) hp
                                                                                  ·
                                                                                    by_cases h40 : m ≤ 9611
                                                                                    · exact scan_9402_9611 m (Finset.mem_Icc.mpr ⟨by omega, h40⟩) hp
                                                                                    ·
                                                                                      by_cases h41 : m ≤ 9821
                                                                                      · exact scan_9612_9821 m (Finset.mem_Icc.mpr ⟨by omega, h41⟩) hp
                                                                                      ·
                                                                                        exact scan_9822_10001 m (Finset.mem_Icc.mpr ⟨by omega, hhi⟩) hp
  refine ⟨1, ?_⟩
  simpa using hcases

theorem main : H1 → H2 → OMA.R_oeis_a380974_R1_H2_R1.H2 := by
  intro h1 h2 m hm hp
  by_cases hle : m ≤ 10001
  · exact h1 m hm hle hp
  · exact h2 m (by omega) hp

end OMA.R_oeis_a380974_R1_H2_R1_H2_R1
