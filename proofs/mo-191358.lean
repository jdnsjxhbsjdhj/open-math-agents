import OMAStatements.S_mo_191358

theorem OMA.solution : type_of% @OMA.S_mo_191358.main := by
  classical
  have hcard (n g : ℕ) (hn : 1 ≤ n) :
      Nat.card (Fin (2 * g) → ZMod n) = n ^ (2 * g) := by
    letI : NeZero n := ⟨by omega⟩
    simp [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  have hdiv (n g : ℕ) (T : Type) [AddCommGroup T] [Finite T]
      (hn : 1 ≤ n) (ι : (Fin (2 * g) → ZMod n) →+ T)
      (hi : Function.Injective ι) : n ^ (2 * g) ∣ Nat.card T := by
    rw [← hcard n g hn, Nat.card_congr (AddMonoidHom.ofInjective hi).toEquiv]
    exact AddSubgroup.card_addSubgroup_dvd_card ι.range
  refine ⟨hcard, ?_, ?_⟩
  · intro n g T _ _ hn ι hi
    have hd := hdiv n g T hn ι hi
    exact ⟨hd, Nat.le_of_dvd Nat.card_pos hd⟩
  · intro n g B hn hg hb
    have he : 2 * g ≠ 0 := by omega
    refine ⟨(Nat.le_self_pow he n).trans hb, ?_⟩
    intro m hm hex
    have hmpos : 1 ≤ m := by
      by_contra! hz
      have hmz : m = 0 := by omega
      simp [hmz, zero_pow he] at hm
    obtain ⟨T, hT, hfin, hbound, ι, hi⟩ := hex
    letI := hT
    letI := hfin
    exact (not_lt_of_ge ((Nat.le_of_dvd Nat.card_pos (hdiv m g T hmpos ι hi)).trans hbound)) hm
