import OMAReductions.R_oeis_a400414_R1_H2_R1

open Function
noncomputable section
-- Credit: @stoyanov-x
-- Source: https://oeis.org/A400414
abbrev adv := OMA.S_oeis_a400414.advance

private lemma adv_eq (p b q : ℕ)
    (hb : (if Odd (Nat.count Nat.Prime p + 1) then 2*p else p/2) = b)
    (hq : q.Prime) (hbq : b < q)
    (hmin : ∀ r : ℕ, r.Prime → b < r → q ≤ r) : adv p = q := by
  unfold adv OMA.S_oeis_a400414.advance
  dsimp only
  rw [hb]
  apply le_antisymm
  · exact Nat.sInf_le ⟨hq, hbq⟩
  · have h := Nat.sInf_mem (show {r : ℕ | r.Prime ∧ b < r}.Nonempty from ⟨q, hq, hbq⟩)
    exact hmin _ h.1 h.2

private lemma adv_2 : adv 2 = 5 := by
  apply adv_eq 2 4 5 (by decide) (by norm_num) (by decide)
  intro r hr hb
  by_contra hn
  have hu : r ≤ 4 := by omega
  interval_cases r <;> norm_num at *

private lemma adv_3 : adv 3 = 2 := by
  apply adv_eq 3 1 2 (by decide) (by norm_num) (by decide)
  intro r hr hb
  omega

private lemma adv_5 : adv 5 = 11 := by
  apply adv_eq 5 10 11 (by decide) (by norm_num) (by decide)
  intro r hr hb
  omega

private lemma adv_7 : adv 7 = 5 := by
  apply adv_eq 7 3 5 (by decide) (by norm_num) (by decide)
  intro r hr hb
  by_contra hn
  have hu : r ≤ 4 := by omega
  interval_cases r <;> norm_num at *

private lemma adv_13 : adv 13 = 7 := by
  apply adv_eq 13 6 7 (by decide) (by norm_num) (by decide)
  intro r hr hb
  omega

private lemma reaches (p : ℕ) (hp : p.Prime) (hle : p ≤ 13) :
    ∃ k : ℕ, adv^[k] p = 11 := by
  interval_cases p
  all_goals try {norm_num at hp}
  · exact ⟨2, by simp [Function.iterate_succ_apply, adv_2, adv_5]⟩
  · exact ⟨3, by simp [Function.iterate_succ_apply, adv_3, adv_2, adv_5]⟩
  · exact ⟨1, by simp [adv_5]⟩
  · exact ⟨2, by simp [Function.iterate_succ_apply, adv_7, adv_5]⟩
  · exact ⟨0, rfl⟩
  · exact ⟨3, by simp [Function.iterate_succ_apply, adv_13, adv_7, adv_5]⟩

theorem OMA.solution : OMA.R_oeis_a400414_R1_H2_R1.H1 := reaches
