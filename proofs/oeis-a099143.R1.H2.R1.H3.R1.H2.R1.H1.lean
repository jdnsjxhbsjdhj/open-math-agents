import OMAReductions.R_oeis_a099143_R1_H2_R1_H3_R1_H2_R1

-- Step oeis-a099143.R1.H2.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a099143.R1.H2.R1.H3.R1.H2.R1
-- Credit: @justinehler

open OMA.S_oeis_a099143 (kempner)

private lemma not_dvd_nine_of_non_sqfree_pair {k : ℕ}
    (hk301 : k ≤ 301) (hodd : Odd k) (h9 : 9 ∣ k) (hns2 : ¬ Squarefree (k + 6)) :
    False := by
  have ⟨r, hr, hrr⟩ : ∃ r : ℕ, r.Prime ∧ r * r ∣ k + 6 := by
    rw [Nat.squarefree_iff_prime_squarefree] at hns2
    push_neg at hns2
    exact hns2
  have hrle : r ≤ 17 := by
    have : r * r ≤ k + 6 := Nat.le_of_dvd (by omega) hrr
    nlinarith
  have hr2 : r ≠ 2 := by
    rintro rfl
    have : 2 ∣ k + 6 := dvd_trans ⟨2, rfl⟩ hrr
    obtain ⟨m, hm⟩ := hodd
    omega
  have hr3 : r ≠ 3 := by
    rintro rfl
    have : 9 ∣ k + 6 := hrr
    omega
  have hr_cases : r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 13 ∨ r = 17 := by
    have := hr.two_le
    interval_cases r
    · exact (hr2 rfl).elim
    · exact (hr3 rfl).elim
    · norm_num at hr
    · left; rfl
    · norm_num at hr
    · right; left; rfl
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · right; right; left; rfl
    · norm_num at hr
    · right; right; right; left; rfl
    · norm_num at hr
    · norm_num at hr
    · norm_num at hr
    · right; right; right; right; rfl
  obtain ⟨m, hm⟩ := hodd
  rcases hr_cases with rfl | rfl | rfl | rfl | rfl <;> omega

private lemma eq_75_or_147_of_non_sqfree_pair {k : ℕ}
    (hk1 : 1 ≤ k) (hk301 : k ≤ 301) (hodd : Odd k) (h3 : 3 ∣ k)
    (hns1 : ¬ Squarefree k) (hns2 : ¬ Squarefree (k + 6)) :
    k = 75 ∨ k = 147 := by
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
  have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
    have := hp.two_le
    interval_cases p
    · exact (hp2 rfl).elim
    · left; rfl
    · norm_num at hp
    · right; left; rfl
    · norm_num at hp
    · right; right; left; rfl
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · right; right; right; left; rfl
    · norm_num at hp
    · right; right; right; right; left; rfl
    · norm_num at hp
    · norm_num at hp
    · norm_num at hp
    · right; right; right; right; right; rfl
  obtain ⟨m, hm⟩ := hodd
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (not_dvd_nine_of_non_sqfree_pair hk301 ⟨m, hm⟩ hpp hns2).elim
  · have hcases : k = 75 ∨ k = 225 := by omega
    rcases hcases with rfl | rfl
    · left; rfl
    · exact (not_dvd_nine_of_non_sqfree_pair hk301 ⟨m, hm⟩ (by norm_num) hns2).elim
  · right; omega
  · omega
  · omega
  · omega

theorem OMA.solution : OMA.R_oeis_a099143_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro k hk1 hk301 hodd _ _ hns1 hns2 h3 heq _ _
  have hk : k = 75 ∨ k = 147 :=
    eq_75_or_147_of_non_sqfree_pair hk1 hk301 hodd h3 hns1 hns2
  rcases hk with rfl | rfl
  · have hle : kempner 81 ≤ 9 :=
      Nat.sInf_le (show 1 ≤ 9 ∧ 81 ∣ Nat.factorial 9 by norm_num [Nat.factorial])
    have hge : 10 ≤ kempner 75 := by
      have hne : ({m : ℕ | 1 ≤ m ∧ 75 ∣ m.factorial} : Set ℕ).Nonempty :=
        ⟨75, by norm_num, Nat.dvd_factorial (by norm_num) le_rfl⟩
      change 10 ≤ sInf {m : ℕ | 1 ≤ m ∧ 75 ∣ m.factorial}
      apply le_csInf hne
      intro m hm
      by_contra hlt
      push_neg at hlt
      have hm2 : 75 ∣ m.factorial := hm.2
      interval_cases m <;> norm_num [Nat.factorial] at hm2
    change kempner 75 = kempner 81 at heq
    omega
  · have hle : kempner 147 ≤ 14 :=
      Nat.sInf_le (show 1 ≤ 14 ∧ 147 ∣ Nat.factorial 14 by norm_num [Nat.factorial])
    have hge : 17 ≤ kempner 153 := by
      have hne : ({m : ℕ | 1 ≤ m ∧ 153 ∣ m.factorial} : Set ℕ).Nonempty :=
        ⟨153, by norm_num, Nat.dvd_factorial (by norm_num) le_rfl⟩
      change 17 ≤ sInf {m : ℕ | 1 ≤ m ∧ 153 ∣ m.factorial}
      apply le_csInf hne
      intro m hm
      have h17 : 17 ∣ m.factorial := dvd_trans (by norm_num : 17 ∣ 153) hm.2
      exact (by norm_num : Nat.Prime 17).dvd_factorial.mp h17
    change kempner 147 = kempner 153 at heq
    omega
