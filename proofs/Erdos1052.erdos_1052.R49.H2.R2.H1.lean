import OMAReductions.R_Erdos1052_erdos_1052_R49_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R49_H2_R2.H1 := by
  intro n hn
  have divides {a b : ℕ} (ha : a ∈ Erdos1052.properUnitaryDivisors n)
      (hb : b ∈ Erdos1052.properUnitaryDivisors n)
      (he : a.primeFactors = b.primeFactors) : a ∣ b := by
    have da := (Finset.mem_filter.mp ha).2.1
    obtain ⟨db, cop⟩ := (Finset.mem_filter.mp hb).2
    have hq : n / b ≠ 0 := by
      intro h
      have := Nat.mul_div_cancel' db
      rw [h, Nat.mul_zero] at this
      exact hn.ne' this.symm
    have hc : a.Coprime (n / b) := by
      apply (Nat.disjoint_primeFactors (Nat.pos_of_dvd_of_pos da hn |>.ne') hq).mp
      rw [he]
      exact cop.disjoint_primeFactors
    apply hc.dvd_of_dvd_mul_right
    rwa [Nat.mul_div_cancel' db]
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn Nat.primeFactors
  · intro d hd
    exact Finset.mem_powerset.mpr
      (Nat.primeFactors_mono (Finset.mem_filter.mp hd).2.1 hn.ne')
  · intro a ha b hb he
    exact Nat.dvd_antisymm (divides ha hb he) (divides hb ha he.symm)
