import OMAReductions.R_Erdos700_erdos_700_parts_iii_R2_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos700_erdos_700_parts_iii_R2_H2_R1.H1 := by
  intro n p a hn hp hd
  have hk := Nat.le_of_dvd hn hd
  have hpos : 0 < p ^ a := pow_pos hp.pos _
  nth_rewrite 2 [← Nat.factorization_pow_self (n := a) hp]
  apply le_antisymm
  · have hb := Nat.lt_pow_of_log_lt hp.one_lt (Nat.lt_succ_self (Nat.log p n))
    have hdisj : Disjoint
        {i ∈ Ico 1 (Nat.log p n + 1) | p ^ i ≤ p ^ a % p ^ i + (n - p ^ a) % p ^ i}
        {i ∈ Ico 1 (Nat.log p n + 1) | p ^ i ∣ p ^ a} := by
      simp +contextual [Finset.disjoint_right, Nat.dvd_iff_mod_eq_zero,
        Nat.mod_lt _ (pow_pos hp.pos _)]
    rw [Nat.factorization_choose hp hk (Nat.lt_succ_self _),
      Nat.factorization_eq_card_pow_dvd_of_lt hp hpos (hk.trans_lt hb),
      Nat.factorization_eq_card_pow_dvd_of_lt hp hn hb,
      ← card_union_of_disjoint hdisj, filter_union_right]
    apply card_le_card
    intro i hi
    obtain ⟨hi, hc⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨hi, ?_⟩
    rcases hc with hc | hd'
    · by_cases h : i ≤ a
      · exact dvd_trans (pow_dvd_pow p h) hd
      have hlt := Nat.pow_lt_pow_right hp.one_lt (show a < i by omega)
      rw [Nat.mod_eq_of_lt hlt] at hc
      have hdiv : p ^ a ∣ (n - p ^ a) % p ^ i := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (pow_dvd_pow p (by omega))]
        exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hd (dvd_refl _))
      have he : p ^ i = p ^ a + (n - p ^ a) % p ^ i := by
        by_contra hne
        have hl := Nat.le_of_dvd (show 0 < p ^ i - (n - p ^ a) % p ^ i from
          Nat.sub_pos_of_lt (Nat.mod_lt _ (pow_pos hp.pos _)))
          (Nat.dvd_sub (pow_dvd_pow p (show a ≤ i by omega)) hdiv)
        omega
      rw [Nat.dvd_iff_mod_eq_zero, ← Nat.add_sub_of_le hk, Nat.add_mod,
        Nat.mod_eq_of_lt hlt, ← he, Nat.mod_self]
    · exact dvd_trans hd' hd
  · exact Nat.factorization_le_factorization_choose_add hk hpos.ne'
