import OMAReductions.R_Erdos141_erdos_141_R1_H2_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R2.H1 := by
  intro L S hS
  suffices aux : ∀ n : ℕ, ∃ a M : ℕ, 0 < M ∧
      (∀ s ∈ S, Nat.Coprime (a + s) M) ∧
      ∀ t < n, t ∉ S → ∃ q : ℕ, 1 < q ∧ q ∣ M ∧ q ∣ a + t from
    by simpa only [Nat.lt_succ_iff] using aux (L + 1)
  intro n
  induction n with
  | zero => exact ⟨0, 1, by decide, fun _ _ => Nat.coprime_one_right _, fun t ht => by omega⟩
  | succ n ih =>
    obtain ⟨a, M, hM, hc, cover⟩ := ih
    by_cases hn : n ∈ S
    · refine ⟨a, M, hM, hc, fun t ht hout => cover t ?_ hout⟩
      have : t ≠ n := fun e => hout (e.symm ▸ hn)
      omega
    -- A fresh prime separates the new offset from every retained offset.
    obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (L + M + n + 1)
    have cop : Nat.Coprime M p := by
      apply Nat.Coprime.symm
      exact prime.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd hM h
        omega)
    obtain ⟨b, hb, hbp⟩ := Nat.chineseRemainder cop a (p - n)
    have hit : p ∣ b + n := by
      apply ((hbp.add_right n).dvd_iff (dvd_refl p)).mpr
      rw [Nat.sub_add_cancel (by omega : n ≤ p)]
    refine ⟨b, M * p, Nat.mul_pos hM prime.pos, ?_, ?_⟩
    · intro s hs
      apply Nat.coprime_mul_iff_right.mpr
      constructor
      · rw [Nat.coprime_iff_gcd_eq_one, (hb.add_right s).gcd_eq]
        exact (hc s hs).gcd_eq_one
      · apply Nat.Coprime.symm
        apply prime.coprime_iff_not_dvd.mpr
        intro hd
        have he := Nat.ModEq.add_left_cancel' b
          ((Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hit).symm)
        have := hS s hs
        exact hn (he.eq_of_lt_of_lt (by omega) (by omega) ▸ hs)
    · intro t ht hout
      by_cases he : t = n
      · subst t
        exact ⟨p, prime.one_lt, dvd_mul_left _ _, hit⟩
      obtain ⟨q, hq, hdiv, hhit⟩ := cover t (by omega) hout
      exact ⟨q, hq, dvd_mul_of_dvd_left hdiv p, ((hb.add_right t).dvd_iff hdiv).mpr hhit⟩
