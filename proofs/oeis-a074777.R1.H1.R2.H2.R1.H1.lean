import OMAReductions.R_oeis_a074777_R1_H1_R2_H2_R1

private lemma spaced {p q r : ℕ} (hp : 2 ≤ p) (hlt : p < q) (hr : 5 ≤ r)
    (hdp : 2*r ∣ p-1) (hdq : 2*r ∣ q-1) : 462 ≤ 2 * (p*q) := by
  have hmin := Nat.le_of_dvd (by omega : 0 < p-1) hdp
  have hgap := Nat.le_of_dvd (by omega : 0 < q-1-(p-1)) (Nat.dvd_sub hdq hdp)
  exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega : 11 ≤ p) (by omega : 21 ≤ q))

theorem OMA.solution : OMA.R_oeis_a074777_R1_H1_R2_H2_R1.H1 := by
  intro n hn hmax heq p hp q hq hne r hr hr5 ⟨hdp, hdq⟩
  obtain ⟨hp2, hp⟩ := Finset.mem_erase.mp hp
  obtain ⟨hq2, hq⟩ := Finset.mem_erase.mp hq
  obtain ⟨pp, dp, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨pq, dq, _⟩ := Nat.mem_primeFactors.mp hq
  have hpq : p ≠ q := by rintro rfl; exact hne rfl
  have op := pp.odd_of_ne_two hp2
  have oq := pq.odd_of_ne_two hq2
  have d2 : 2 ∣ n := ⟨_, heq.symm⟩
  have dpq := ((Nat.coprime_primes pp pq).mpr hpq).mul_dvd_of_dvd_of_dvd dp dq
  have bound := Nat.le_of_dvd hn ((op.mul oq).coprime_two_left.mul_dvd_of_dvd_of_dvd d2 dpq)
  have cop := (hr.odd_of_ne_two (by omega)).coprime_two_left
  rw [Nat.odd_iff] at op oq
  have ep : 2 ∣ p-1 := by omega
  have eq : 2 ∣ q-1 := by omega
  have mp := cop.mul_dvd_of_dvd_of_dvd ep (hdp.trans (Nat.ordCompl_dvd _ _))
  have mq := cop.mul_dvd_of_dvd_of_dvd eq (hdq.trans (Nat.ordCompl_dvd _ _))
  have hlarge : 462 ≤ 2 * (p*q) := by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact spaced pp.two_le h hr5 mp mq
    · rw [Nat.mul_comm p q]
      exact spaced pq.two_le h hr5 mq mp
  omega
