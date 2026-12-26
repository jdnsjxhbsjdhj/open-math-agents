import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @derek1403
-- The largest prime m of u divides the right side, but no shift 1 + p with p a prime of u:
-- 1 + p = m would make an odd number even, and 1 + p >= 2m is too big. So m divides A, hence
-- the odd part of A. All primes of u lie in [1, m], so there are at most m of them.

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2
  intro A u e Q hA _ _ hu heq
  rcases Nat.eq_zero_or_pos u.primeFactors.card with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  have hne : u.primeFactors.Nonempty := Finset.card_pos.mp hpos
  have hmmem : u.primeFactors.max' hne ∈ u.primeFactors := Finset.max'_mem _ _
  set m := u.primeFactors.max' hne with hm
  have hmp : m.Prime := Nat.prime_of_mem_primeFactors hmmem
  have hmu : m ∣ u := Nat.dvd_of_mem_primeFactors hmmem
  have hodd : ∀ x, x ∣ u → ¬ 2 ∣ x := fun x hx h2 =>
    (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr (h2.trans hx))
  have hdvdL : m ∣ A * ∏ p ∈ u.primeFactors, (1 + p) := by
    rw [heq]; exact Dvd.dvd.mul_left hmu _
  have hnot : ¬ m ∣ ∏ p ∈ u.primeFactors, (1 + p) := by
    intro h
    obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finset_prod_iff hmp.prime _).mp h
    have hpm : p ≤ m := Finset.le_max' _ p hp
    have hpo := hodd p (Nat.dvd_of_mem_primeFactors hp)
    have hmo := hodd m hmu
    have hm2 := hmp.two_le
    obtain ⟨k, hk⟩ := hdp
    rcases k with _ | _ | k
    · omega
    · omega
    · nlinarith
  have hmA : m ∣ A := (hmp.prime.dvd_or_dvd hdvdL).resolve_right hnot
  have hmO : m ∣ ordCompl[2] A := Nat.dvd_ordCompl_of_dvd_not_dvd hmA (hodd m hmu)
  have hO : m ≤ ordCompl[2] A := Nat.le_of_dvd (Nat.ordCompl_pos 2 hA.ne') hmO
  have hcard : u.primeFactors.card ≤ m := by
    calc u.primeFactors.card ≤ (Finset.Icc 1 m).card :=
          Finset.card_le_card (fun x hx => Finset.mem_Icc.mpr
            ⟨(Nat.prime_of_mem_primeFactors hx).one_lt.le, Finset.le_max' _ x hx⟩)
      _ = m := by simp
  omega
