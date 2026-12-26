import OMAReductions.R_oeis_a099143_R1_H2_R1_H3_R1_H1_R1

-- Step oeis-a099143.R1.H2.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a099143.R1.H2.R1.H3.R1.H1.R1
-- Credit: @justinehler

open OMA.S_oeis_a099143 (kempner)

private lemma eq_169_of_non_sqfree_pair {k : ℕ}
    (hk1 : 1 ≤ k) (hk301 : k ≤ 301) (hodd : Odd k) (h3 : ¬ 3 ∣ k)
    (hns1 : ¬ Squarefree k) (hns2 : ¬ Squarefree (k + 6)) :
    k = 169 := by
  have ⟨p, hp, hpp⟩ : ∃ p : ℕ, p.Prime ∧ p * p ∣ k := by
    rw [Nat.squarefree_iff_prime_squarefree] at hns1
    push_neg at hns1
    exact hns1
  have hple : p ≤ 17 := by
    have : p * p ≤ k := Nat.le_of_dvd (by omega) hpp
    nlinarith
  have hp2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ k := dvd_trans ⟨2, rfl⟩ hpp
    obtain ⟨m, hm⟩ := hodd
    omega
  have hp3 : p ≠ 3 := by
    rintro rfl
    exact h3 (dvd_trans ⟨3, rfl⟩ hpp)
  have hpcases : p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
    have := hp.two_le
    interval_cases p
    · exact (hp2 rfl).elim
    · exact (hp3 rfl).elim
    · norm_num at hp
    · left; rfl
    · norm_num at hp
    · right; left; rfl
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · right; right; left; rfl
    · norm_num at hp
    · right; right; right; left; rfl
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · right; right; right; right; rfl
  have hsq55 : Squarefree 55 := by
    change Squarefree (5 * 11)
    exact Nat.squarefree_mul_iff.mpr
      ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 11).squarefree⟩
  have hsq295 : Squarefree 295 := by
    change Squarefree (5 * 59)
    exact Nat.squarefree_mul_iff.mpr
      ⟨by norm_num, (by norm_num : Nat.Prime 5).squarefree, (by norm_num : Nat.Prime 59).squarefree⟩
  obtain ⟨q, hq⟩ := hpp
  obtain ⟨m, hm⟩ := hodd
  rcases hpcases with rfl | rfl | rfl | rfl | rfl
  · have hqcases : q = 1 ∨ q = 5 ∨ q = 7 ∨ q = 11 := by omega
    rcases hqcases with rfl | rfl | rfl | rfl
    · exact (hns2 (by norm_num [hq]; exact (by norm_num : Nat.Prime 31).squarefree)).elim
    · exact (hns2 (by norm_num [hq]; exact (by norm_num : Nat.Prime 131).squarefree)).elim
    · exact (hns2 (by norm_num [hq]; exact (by norm_num : Nat.Prime 181).squarefree)).elim
    · exact (hns2 (by norm_num [hq]; exact (by norm_num : Nat.Prime 281).squarefree)).elim
  · have hqcases : q = 1 ∨ q = 5 := by omega
    rcases hqcases with rfl | rfl
    · exact (hns2 (by norm_num [hq]; exact hsq55)).elim
    · exact (hns2 (by norm_num [hq]; exact (by norm_num : Nat.Prime 251).squarefree)).elim
  · have : q = 1 := by omega
    exact (hns2 (by subst this; norm_num [hq]; exact (by norm_num : Nat.Prime 127).squarefree)).elim
  · have : q = 1 := by omega
    subst this; omega
  · have : q = 1 := by omega
    exact (hns2 (by subst this; norm_num [hq]; exact hsq295)).elim

theorem OMA.solution : OMA.R_oeis_a099143_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro k hk1 hk301 hodd _ _ hns1 hns2 h3 heq _ _
  have hk : k = 169 := eq_169_of_non_sqfree_pair hk1 hk301 hodd h3 hns1 hns2
  subst hk
  have hle : kempner 175 ≤ 10 :=
    Nat.sInf_le (show 1 ≤ 10 ∧ 175 ∣ Nat.factorial 10 by norm_num [Nat.factorial])
  have hge : 13 ≤ kempner 169 := by
    have hne : ({m : ℕ | 1 ≤ m ∧ 169 ∣ m.factorial} : Set ℕ).Nonempty :=
      ⟨169, by norm_num, Nat.dvd_factorial (by norm_num) le_rfl⟩
    change 13 ≤ sInf {m : ℕ | 1 ≤ m ∧ 169 ∣ m.factorial}
    apply le_csInf hne
    intro m hm
    have h13 : 13 ∣ m.factorial := dvd_trans (by norm_num : 13 ∣ 169) hm.2
    exact (by norm_num : Nat.Prime 13).dvd_factorial.mp h13
  change kempner 169 = kempner 175 at heq
  omega
