import OMAReductions.R_Erdos1052_erdos_1052_R14_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R14_H1_R1_H2_R1.H1 := by
  intro n hn V E p r q hp hr
  obtain ⟨_, hq, fp, fq, dp⟩ := hp
  obtain ⟨_, _, fr, _, dr⟩ := hr
  have hn0 := hn.1.ne'
  have mem (a : ℕ) (ha : n.factorization a = 1) : a ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, ha]
    decide
  have pq := (Nat.mem_primeFactors.mp hq).1
  have co : q.Coprime 2 := by
    by_cases h : 2 ∣ n
    · have ht := Nat.prime_two.factorization_pos_of_dvd hn0 h
      have odd : Odd (2 ^ n.factorization 2 + 1) :=
        (even_two.pow_of_ne_zero ht.ne').add_one
      have hd : 2 ^ n.factorization 2 + 1 ∣ 2 * n := by
        rw [← hn.2, add_comm]
        exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h, hn0⟩)
      have dc := Nat.dvd_ordCompl_of_dvd_not_dvd
        (odd.coprime_two_right.dvd_of_dvd_mul_left hd)
        (Nat.prime_two.coprime_iff_not_dvd.mp odd.coprime_two_left)
      exact Nat.Coprime.of_dvd_left
        ((Nat.mem_primeFactors.mp hq).2.1.trans (Nat.div_dvd_of_dvd dc))
        (Nat.coprime_ordCompl Nat.prime_two hn0).symm
    · exact Nat.Coprime.of_dvd_left (Nat.mem_primeFactors.mp (mem q fq)).2.1
        (Nat.prime_two.coprime_iff_not_dvd.mpr h).symm
  by_contra hpr
  have hs : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact mem _ fp
    · exact mem _ fr
  have hd := Finset.prod_dvd_prod_of_subset _ _ (fun a => 1 + a ^ n.factorization a) hs
  rw [hn.2, Finset.prod_pair hpr, fp, fr, pow_one, pow_one, add_comm 1 p, add_comm 1 r] at hd
  have bad := Nat.pow_succ_factorization_not_dvd hn0 pq
  rw [fq, pow_succ, pow_one] at bad
  exact bad ((co.mul_left co).dvd_of_dvd_mul_left ((mul_dvd_mul dp dr).trans hd))
