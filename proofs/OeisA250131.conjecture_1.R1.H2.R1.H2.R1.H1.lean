import OMAReductions.R_OeisA250131_conjecture_1_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA250131_conjecture_1_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmin ⟨p, q, hp, hq, hpq, hpd, hqd⟩
  exfalso
  have hbn_ne : OeisA250131.b n ≠ 0 := by
    intro h0
    rw [h0] at hmin
    norm_num at hmin
  have hple : 1009 ≤ p := le_trans hmin (Nat.minFac_le_of_dvd hp.two_le hpd)
  have hqle : 1009 ≤ q := le_trans hmin (Nat.minFac_le_of_dvd hq.two_le hqd)
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hpqd : p * q ∣ OeisA250131.b n := hcop.mul_dvd_of_dvd_of_dvd hpd hqd
  have hpq_le : p * q ≤ OeisA250131.b n := Nat.le_of_dvd (Nat.pos_of_ne_zero hbn_ne) hpqd
  have hbn_eq : OeisA250131.b n = OeisA250131.a (n - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rfl
  have hbn_le : OeisA250131.b n ≤ (n - 2) / 2 + 1 := by
    rw [hbn_eq]
    exact OMA.R_OeisA250131_conjecture_1_R1_H2_R1.a_bound (by omega)
  have hprod : 1009 * 1010 ≤ p * q := by
    rcases lt_or_gt_of_ne hpq with h | h <;> nlinarith
  omega
