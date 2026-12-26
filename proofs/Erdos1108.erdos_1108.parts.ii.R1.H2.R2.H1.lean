import OMAReductions.R_Erdos1108_erdos_1108_parts_ii_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1108_erdos_1108_parts_ii_R1_H2_R2.H1 := by
  intro a ha hpow
  obtain ⟨b, y, _, hy, heq, hsf⟩ := Nat.sq_mul_squarefree_of_pos ha
  -- Each prime of b must also occur in y, since it occurs at least twice in a.
  have hby : b ∣ y := by
    rw [← Nat.prod_primeFactors_of_squarefree hsf, Nat.prod_primeFactors_dvd_iff hy.ne']
    intro p hp
    have hprime := (Nat.mem_primeFactors.mp hp).1
    have hba : b ∣ a := heq ▸ dvd_mul_left b (y ^ 2)
    have hs : p ^ 2 ∣ y ^ 2 * b := by
      rw [heq]
      exact hpow p (Nat.primeFactors_mono hba ha.ne' hp)
    have hd := hsf.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_left (k := 1) hprime.prime hs
    rw [pow_one] at hd
    exact Nat.mem_primeFactors.mpr ⟨hprime, hprime.dvd_of_dvd_pow hd, hy.ne'⟩
  obtain ⟨x, rfl⟩ := hby
  exact ⟨x, b, hsf, heq.symm.trans (by ring)⟩
