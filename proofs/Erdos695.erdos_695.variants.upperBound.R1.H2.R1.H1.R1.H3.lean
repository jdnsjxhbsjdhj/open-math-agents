import OMAReductions.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1_H1_R1

-- Step Erdos695.erdos_695.variants.upperBound.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos695.erdos_695.variants.upperBound.R1.H2.R1.H1.R1
-- Credit: @derek1403
-- Let a be the least prime factor of n and n = a * m. If m were composite, m = q * r with
-- q, r >= a, so n >= a^3, against n < a^3. Hence m is a prime, and m >= a.

theorem OMA.solution :
    OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos695_erdos_695_variants_upperBound_R1_H2_R1_H1_R1.H3
  intro n hn hr hnp
  have hn1 : n ≠ 1 := by omega
  have ha : n.minFac.Prime := Nat.minFac_prime hn1
  have hge : ∀ d, 2 ≤ d → d ∣ n → n.minFac ≤ d := fun d hd hdn => Nat.minFac_le_of_dvd hd hdn
  have hlt : n < n.minFac ^ 3 := hr _ ha (Nat.minFac_dvd n)
  have hdvd := Nat.minFac_dvd n
  generalize n.minFac = a at ha hge hlt hdvd
  obtain ⟨m, hm⟩ := hdvd
  have hm0 : m ≠ 0 := by rintro rfl; rw [mul_zero] at hm; omega
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hm
    exact hnp (hm ▸ ha)
  have hmn : m ∣ n := ⟨a, by rw [hm, mul_comm]⟩
  have hmp : m.Prime := by
    by_contra hmp
    have hqp := Nat.minFac_prime hm1
    have hqd := Nat.minFac_dvd m
    generalize m.minFac = q at hqp hqd
    obtain ⟨r, hr'⟩ := hqd
    have hqa : a ≤ q := hge _ hqp.two_le (Dvd.intro r hr'.symm |>.trans hmn)
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr'; exact hm0 hr'
    have hr1 : r ≠ 1 := by
      rintro rfl
      rw [mul_one] at hr'
      exact hmp (hr' ▸ hqp)
    have hra : a ≤ r := hge r (by omega) ((Dvd.intro_left _ hr'.symm).trans hmn)
    have hbig : a ^ 3 ≤ n := by
      rw [hm, hr', pow_three]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hqa hra)
    omega
  exact ⟨a, m, ha, hmp, hge m hmp.two_le hmn, hm, hlt⟩
