import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R2.H3 := by
  intro B k hB
  induction k using Nat.recOnPrimePow with
  | zero => intro hk; omega
  | one =>
    intro _
    refine ⟨1, 1, rfl, by simp, fun q hq hd => (hq.not_dvd_one hd).elim, ?_⟩
    intro q hq hd
    exact hq.not_dvd_one ((dvd_pow_self q (by omega : B ≠ 0)).trans hd)
  | prime_pow_mul k p n hp hpk _ ih =>
    intro hk
    obtain ⟨a, b, rfl, hc, ha, hb⟩ := ih (Nat.pos_of_mul_pos_left hk)
    obtain ⟨hpa, hpb⟩ := Nat.coprime_mul_iff_right.mp (hp.coprime_iff_not_dvd.mpr hpk)
    by_cases hn : B ≤ n
    · refine ⟨p ^ n * a, b, (mul_assoc _ _ _).symm,
        Nat.coprime_mul_iff_left.mpr ⟨hpb.pow_left n, hc⟩, ?_, hb⟩
      intro q hq hd
      rcases hq.dvd_mul.mp hd with h | h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ hn) _
      · exact dvd_mul_of_dvd_right (ha q hq h) _
    · refine ⟨a, p ^ n * b, mul_left_comm _ _ _,
        Nat.coprime_mul_iff_right.mpr ⟨hpa.symm.pow_right n, hc⟩, ha, ?_⟩
      intro q hq hd
      by_cases he : q = p
      · subst q
        exact hn ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
          ((hpb.pow_left B).dvd_of_dvd_mul_right hd))
      · have hqp := hq.coprime_iff_not_dvd.mpr (mt (Nat.prime_dvd_prime_iff_eq hq hp).mp he)
        exact hb q hq (((hqp.pow_left B).pow_right n).dvd_of_dvd_mul_left hd)
