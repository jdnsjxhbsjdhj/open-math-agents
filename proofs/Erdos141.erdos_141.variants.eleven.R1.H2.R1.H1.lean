import OMAReductions.R_Erdos141_erdos_141_variants_eleven_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_eleven_R1_H2_R1.H1 := by
  suffices h : ∀ N : ℕ, ∃ a b : ℕ, 0 < a ∧ 2310 ∣ a ∧
      (∀ i : ℕ, i < 11 → Nat.Coprime a (b + i * 2310)) ∧
      (∀ t : ℕ, t < N → ¬ 2310 ∣ t → 1 < Nat.gcd a (b + t)) from h 23100
  intro N
  induction N with
  | zero =>
    refine ⟨2310, 1, by decide, dvd_rfl, ?_, fun t ht => by omega⟩
    intro i _
    rw [Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right _
  | succ n ih =>
    obtain ⟨a, b, ha, hd, hc, hg⟩ := ih
    by_cases hn : 2310 ∣ n
    · refine ⟨a, b, ha, hd, hc, ?_⟩
      intro t ht hnt
      exact hg t (by have : t ≠ n := fun e => hnt (e.symm ▸ hn); omega) hnt
    -- Preserve all old residues while making the new offset divisible by p.
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (a + n + 23101)
    have co : Nat.Coprime a p :=
      (hprime.coprime_iff_not_dvd.mpr (fun d => by
        have := Nat.le_of_dvd ha d
        omega)).symm
    obtain ⟨c, hca, hcp⟩ := Nat.chineseRemainder co b (p - n)
    have dn : p ∣ c + n := by
      apply Nat.modEq_zero_iff_dvd.mp
      have e := hcp.add_right n
      rw [Nat.sub_add_cancel (show n ≤ p by omega)] at e
      exact e.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
    refine ⟨a * p, c, Nat.mul_pos ha hprime.pos, dvd_mul_of_dvd_left hd _, ?_, ?_⟩
    · intro i hi
      rw [Nat.coprime_mul_iff_left]
      constructor
      · rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, (hca.add_right _).gcd_eq]
        exact (hc i hi).symm.gcd_eq_one
      · apply hprime.coprime_iff_not_dvd.mpr
        intro d
        have e := (Nat.modEq_zero_iff_dvd.mpr dn).trans
          (Nat.modEq_zero_iff_dvd.mpr d).symm
        have eq := (Nat.ModEq.add_left_cancel' c e).eq_of_lt_of_lt (by omega) (by omega)
        exact hn ⟨i, eq.trans (Nat.mul_comm _ _)⟩
    intro t ht hnt
    have pos := Nat.mul_pos ha hprime.pos
    have gp := Nat.gcd_pos_of_pos_left (c + t) pos
    by_cases e : t = n
    · subst t
      exact lt_of_lt_of_le hprime.one_lt (Nat.le_of_dvd gp
        (Nat.dvd_gcd (dvd_mul_left _ _) dn))
    have old := hg t (by omega) hnt
    rw [Nat.gcd_comm, ← (hca.add_right t).gcd_eq, Nat.gcd_comm] at old
    exact lt_of_lt_of_le old (Nat.le_of_dvd gp (Nat.dvd_gcd
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)))
