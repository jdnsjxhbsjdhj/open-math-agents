import OMAStatements.S_mo_421931

open OMA.S_mo_421931

theorem OMA.solution : type_of% @OMA.S_mo_421931.main := by
  intro p q r s h1 h2 h3 a b ha hb hx hy
  rcases mul_eq_zero.mp h1 with hp | hr
  · subst hp
    have hqr : q * r = 1 := by linarith
    have hs : s = 0 := by
      rcases mul_eq_zero.mp h2 with hq | hs
      · subst hq; simp at hqr
      · exact hs
    subst hs
    right
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hqr with ⟨hq, hr⟩ | ⟨hq, hr⟩
    · subst hq; subst hr; simp
    · subst hq; subst hr
      simp at hx
      linarith
  · subst hr
    have hps : p * s = 1 := by linarith
    have hq : q = 0 := by
      rcases mul_eq_zero.mp h2 with hq | hs
      · exact hq
      · subst hs; simp at hps
    subst hq
    left
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hps with ⟨hp, hs⟩ | ⟨hp, hs⟩
    · subst hp; subst hs; simp
    · subst hp; subst hs
      simp at hx
      linarith
