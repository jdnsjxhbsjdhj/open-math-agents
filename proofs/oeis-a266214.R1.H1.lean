import OMAReductions.R_oeis_a266214_R1

-- Proof of oeis-a266214.R1.H1: 2-adic part of the von Staudt-Clausen theorem for B_{2n}.
-- Credit: @eitan654

private lemma den_sum_dvd_prod_den {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (∑ i ∈ s, f i).den ∣ ∏ i ∈ s, (f i).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact dvd_trans (Rat.add_den_dvd _ _) (Nat.mul_dvd_mul_left _ ih)

private lemma two_adic_of_eq_sub_half {b q : ℚ} (hq_odd : ¬ (2 ∣ q.den))
    (hb : b = q - 1 / 2) :
    ¬ (2 ∣ b.num.natAbs) ∧ 2 ∣ b.den ∧ ¬ (4 ∣ b.den) := by
  have hb_den_ne : b.den ≠ 0 := b.den_nz
  have hq_den_ne : q.den ≠ 0 := q.den_nz
  have hq_eq : (b.num : ℚ) / (b.den : ℚ) = (q.num : ℚ) / (q.den : ℚ) - 1 / 2 := by
    rw [Rat.num_div_den, Rat.num_div_den, hb]
  have hq_cross : (b.num : ℚ) * (2 * (q.den : ℚ)) =
      (b.den : ℚ) * (2 * (q.num : ℚ) - (q.den : ℚ)) := by
    have h1 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_den_ne
    have h2 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_den_ne
    field_simp [h1, h2] at hq_eq
    linarith
  have hz_cross : b.num * (2 * (q.den : ℤ)) = (b.den : ℤ) * (2 * q.num - (q.den : ℤ)) := by
    exact_mod_cast hq_cross
  have hnat : b.num.natAbs * (2 * q.den) = b.den * (2 * q.num - (q.den : ℤ)).natAbs := by
    have h := congrArg Int.natAbs hz_cross
    have h2 : Int.natAbs (2 : ℤ) = 2 := rfl
    simp only [Int.natAbs_mul, Int.natAbs_natCast, h2] at h
    exact h
  have hodd_rhs : ¬ (2 ∣ (2 * q.num - (q.den : ℤ)).natAbs) := by
    intro h2
    have h2z : (2 : ℤ) ∣ 2 * q.num - (q.den : ℤ) := Int.ofNat_dvd_left.mpr h2
    have h2q : (2 : ℤ) ∣ (q.den : ℤ) := by
      have : (2 : ℤ) ∣ 2 * q.num - (2 * q.num - (q.den : ℤ)) :=
        dvd_sub (dvd_mul_right 2 q.num) h2z
      simpa using this
    exact hq_odd (Int.ofNat_dvd.mp h2q)
  have hden2 : 2 ∣ b.den := by
    have h2prod : 2 ∣ b.den * (2 * q.num - (q.den : ℤ)).natAbs := by
      rw [← hnat]
      exact ⟨b.num.natAbs * q.den, by ring⟩
    exact (Nat.prime_two.dvd_mul.mp h2prod).resolve_right hodd_rhs
  have hnum_odd : ¬ (2 ∣ b.num.natAbs) := by
    intro h2num
    have hdvd : 2 ∣ Nat.gcd b.num.natAbs b.den := Nat.dvd_gcd h2num hden2
    rw [b.reduced] at hdvd
    omega
  have hden4 : ¬ (4 ∣ b.den) := by
    rintro ⟨d, hd⟩
    have hmul : b.num.natAbs * q.den = 2 * d * (2 * q.num - (q.den : ℤ)).natAbs := by
      rw [hd] at hnat
      linarith
    have h2prod : 2 ∣ b.num.natAbs * q.den :=
      ⟨d * (2 * q.num - (q.den : ℤ)).natAbs, by linarith⟩
    rcases Nat.prime_two.dvd_mul.mp h2prod with h | h
    · exact hnum_odd h
    · exact hq_odd h
  exact ⟨hnum_odd, hden2, hden4⟩

theorem OMA.solution : OMA.R_oeis_a266214_R1.H1 := by
  intro n hn
  obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen n
  let S := (Finset.range (2 * n + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * n)
  have h2mem : 2 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, Nat.prime_two, by simp⟩
  have hsplit : (∑ p ∈ S, (1 : ℚ) / p) = (1 : ℚ) / 2 + ∑ p ∈ S.erase 2, (1 : ℚ) / p := by
    rw [← Finset.add_sum_erase S (fun p : ℕ => (1 : ℚ) / p) h2mem]
    simp
  have hsum_eq : bernoulli (2 * n) + ((1 : ℚ) / 2 + ∑ p ∈ S.erase 2, (1 : ℚ) / p) = (m : ℚ) := by
    have hm' : (m : ℚ) = bernoulli (2 * n) + ∑ p ∈ S, (1 : ℚ) / p := hm
    linarith [hm', hsplit]
  set r : ℚ := ∑ p ∈ S.erase 2, (1 : ℚ) / p
  have hprod_cop : (∏ p ∈ S.erase 2, ((1 : ℚ) / p).den).Coprime 2 := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨hne, _, hp_prime, _⟩ := hp
    rw [show ((1 : ℚ) / p).den = p by simp [hp_prime.ne_zero]]
    exact (Nat.coprime_primes hp_prime Nat.prime_two).mpr hne
  have hr_cop : r.den.Coprime 2 :=
    Nat.Coprime.of_dvd_left (den_sum_dvd_prod_den _ _) hprod_cop
  have hq_cop : ((m : ℚ) - r).den.Coprime 2 := by
    have hdvd : ((m : ℚ) - r).den ∣ r.den := by
      rw [sub_eq_add_neg]
      exact (Rat.add_den_dvd (m : ℚ) (-r)).trans (by simp)
    exact Nat.Coprime.of_dvd_left hdvd hr_cop
  have hq_odd : ¬ (2 ∣ ((m : ℚ) - r).den) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hq_cop.symm
  exact two_adic_of_eq_sub_half hq_odd (by linarith)
