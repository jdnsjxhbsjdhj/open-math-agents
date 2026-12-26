import OMAReductions.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1_H2_R1_H1_R1.H2 := by
  intro n d hd h
  have hn := (Nat.factorial_pos n).ne'
  apply (Nat.factorization_le_iff_dvd hd hn).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hpd : p ∣ d
    · obtain ⟨hle, hmul⟩ := h p hp hpd
      by_cases htwo : 2 ≤ d.factorization p
      · exact hmul htwo
      · have hpos := hp.factorization_pos_of_dvd hn (Nat.dvd_factorial hp.pos hle)
        omega
    · exact (Nat.factorization_eq_zero_of_not_dvd hpd).le.trans (Nat.zero_le _)
  · exact (Nat.factorization_eq_zero_of_not_prime d hp).le.trans (Nat.zero_le _)
