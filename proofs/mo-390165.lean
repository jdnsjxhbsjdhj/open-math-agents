import OMAStatements.S_mo_390165

open OMA.S_mo_390165

theorem OMA.solution : type_of% @OMA.S_mo_390165.main := by
  intro p _ G A _ _ _ _ _ hg hc norm
  have hp : IsPGroup p G := IsPGroup.of_card (n := 1) (by simp [Nat.card_eq_fintype_card, hg])
  have fix : MulAction.fixedPoints G A = {1} := by
    ext x
    constructor
    · intro hx
      have he : ∀ g : G, g • x = x := hx
      have hpow : x ^ p = 1 := by simpa [he, hg] using norm x
      obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (x := x)
        (hc.of_dvd_right (orderOf_dvd_natCard x))
      rw [hpow, one_pow] at hm
      exact hm.symm
    · rintro (rfl : x = 1)
      exact fun g => smul_one g
  simpa [fix] using hp.card_modEq_card_fixedPoints A
