import OMAReductions.R_Erdos141_erdos_141_R1_H2_R3

theorem OMA.solution : OMA.R_Erdos141_erdos_141_R1_H2_R3.H1 := by
  intro B S
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, 1, Nat.zero_lt_one, by simp, ?_⟩
    intro q hq hd
    exact (hq.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | @insert t S _ ih =>
    obtain ⟨a, M, hM, cover, factors⟩ := ih
    obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (B + M + t + 1)
    have cop : p.Coprime M := prime.coprime_iff_not_dvd.mpr fun hd => by
      have := Nat.le_of_dvd hM hd
      omega
    obtain ⟨b, hb, ha⟩ := Nat.chineseRemainder cop (p - t) a
    have fresh : p ∣ b + t := by
      apply ((hb.add_right t).dvd_iff (dvd_refl p)).mpr
      rw [Nat.sub_add_cancel (by omega : t ≤ p)]
    have keep (q s : ℕ) (hd : q ∣ M) (hs : q ∣ a + s) : q ∣ b + s :=
      (((ha.of_dvd hd).add_right s).dvd_iff (dvd_refl q)).mpr hs
    refine ⟨b, p * M, Nat.mul_pos prime.pos hM, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact ⟨p, prime, by omega, dvd_mul_right p M, fresh⟩
      · obtain ⟨q, hq, large, hd, hqs⟩ := cover s hs
        exact ⟨q, hq, large, dvd_mul_of_dvd_right hd p, keep q s hd hqs⟩
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with h | h
      · have eq := (prime.eq_one_or_self_of_dvd q h).resolve_left hq.ne_one
        subst q
        exact ⟨by omega, t, Finset.mem_insert_self _ _, fresh⟩
      · obtain ⟨large, s, hs, hqs⟩ := factors q hq h
        exact ⟨large, s, Finset.mem_insert_of_mem hs, keep q s h hqs⟩
