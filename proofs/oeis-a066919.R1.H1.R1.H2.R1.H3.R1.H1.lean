import OMAReductions.R_oeis_a066919_R1_H1_R1_H2_R1_H3_R1

/-!
Prove `OMA.R_oeis_a066919_R1_H1_R1_H2_R1_H3_R1.H1`:
there are exactly 18 odd integers `1 < r ≤ 300` that are neither squarefree nor prime powers,
and for each of them `sigma (r ^ 2)` lies strictly between two consecutive squares,
contradicting `hsq 1`.
-/

namespace OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1

open OMA.S_oeis_a066919 (sigma)

private lemma sigma_eq_arith (n : ℕ) : sigma n = ArithmeticFunction.sigma 1 n := by
  simp [sigma, ArithmeticFunction.sigma_apply]

private lemma sigma_mul_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    sigma (m * n) = sigma m * sigma n := by
  simp only [sigma_eq_arith]
  exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h

private lemma sigma_prime_pow {p k : ℕ} (hp : p.Prime) :
    sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [sigma, Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma not_isSquare_sigma_sq {p a q b r t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hr : r ^ 2 = p ^ a * q ^ b)
    (h1 : t * t < (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i))
    (h2 : (∑ i ∈ Finset.range (a + 1), p ^ i) * (∑ i ∈ Finset.range (b + 1), q ^ i) <
      (t + 1) * (t + 1)) :
    ¬ IsSquare (sigma (r ^ 2)) := by
  rw [hr, sigma_mul_coprime (((Nat.coprime_primes hp hq).mpr hpq).pow a b),
    sigma_prime_pow hp, sigma_prime_pow hq]
  rintro ⟨u, hu⟩
  rcases le_or_gt u t with h | h <;> nlinarith

private lemma odd_not_sqfree_not_pp_cases {r : ℕ} (hr : r ≤ 300) (hodd : Odd r)
    (hnsq : ¬ Squarefree r) (hnpp : ¬ IsPrimePow r) :
    r = 45 ∨ r = 63 ∨ r = 75 ∨ r = 99 ∨ r = 117 ∨ r = 135 ∨
    r = 147 ∨ r = 153 ∨ r = 171 ∨ r = 175 ∨ r = 189 ∨ r = 207 ∨
    r = 225 ∨ r = 245 ∨ r = 261 ∨ r = 275 ∨ r = 279 ∨ r = 297 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hnsq
  push Not at hnsq
  obtain ⟨p, hp, hdvd⟩ := hnsq
  have hp_odd : p ≠ 2 := by
    rintro rfl
    obtain ⟨m, rfl⟩ := hdvd
    rcases hodd with ⟨k, hk⟩
    omega
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp_le17 : p ≤ 17 := by
    obtain ⟨m, hm⟩ := hdvd
    by_contra h
    push Not at h
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by
      rintro rfl
      rcases hodd with ⟨k, hk⟩
      omega)
    nlinarith
  have hp_cases : p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have h6 : p ≠ 6 := by rintro rfl; norm_num at hp
    have h8 : p ≠ 8 := by rintro rfl; norm_num at hp
    have h9 : p ≠ 9 := by rintro rfl; norm_num at hp
    have h10 : p ≠ 10 := by rintro rfl; norm_num at hp
    have h12 : p ≠ 12 := by rintro rfl; norm_num at hp
    have h14 : p ≠ 14 := by rintro rfl; norm_num at hp
    have h15 : p ≠ 15 := by rintro rfl; norm_num at hp
    have h16 : p ≠ 16 := by rintro rfl; norm_num at hp
    omega
  obtain ⟨m, hm⟩ := hdvd
  have hm_odd : Odd m := by
    have : Odd (p * p * m) := hm ▸ hodd
    exact (Nat.odd_mul.mp this).2
  have hpp_pow : ∀ (q k : ℕ), q.Prime → 0 < k → r ≠ q ^ k := by
    intro q k hq hk heq
    exact hnpp (heq ▸ hq.isPrimePow.pow hk.ne')
  rcases hm_odd with ⟨t, rfl⟩
  rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl
  · have ht_le : t ≤ 16 := by omega
    interval_cases t
    · exfalso; exact hpp_pow 3 2 (by norm_num) (by norm_num) (by omega)
    · exfalso; exact hpp_pow 3 3 (by norm_num) (by norm_num) (by omega)
    · omega
    · omega
    · exfalso; exact hpp_pow 3 4 (by norm_num) (by norm_num) (by omega)
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exfalso; exact hpp_pow 3 5 (by norm_num) (by norm_num) (by omega)
    · omega
    · omega
    · omega
  · have ht_le : t ≤ 5 := by omega
    interval_cases t
    · exfalso; exact hpp_pow 5 2 (by norm_num) (by norm_num) (by omega)
    · omega
    · exfalso; exact hpp_pow 5 3 (by norm_num) (by norm_num) (by omega)
    · omega
    · omega
    · omega
  · have ht_le : t ≤ 2 := by omega
    interval_cases t
    · exfalso; exact hpp_pow 7 2 (by norm_num) (by norm_num) (by omega)
    · omega
    · omega
  · have ht_eq : t = 0 := by omega
    exfalso; exact hpp_pow 11 2 (by norm_num) (by norm_num) (by omega)
  · have ht_eq : t = 0 := by omega
    exfalso; exact hpp_pow 13 2 (by norm_num) (by norm_num) (by omega)
  · have ht_eq : t = 0 := by omega
    exfalso; exact hpp_pow 17 2 (by norm_num) (by norm_num) (by omega)

end OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_oeis_a066919_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro r hr hodd _ hnsq hnpp hsq _
  have h1 : IsSquare (OMA.S_oeis_a066919.sigma (r ^ 2)) := by
    simpa using hsq 1
  have hcases :=
    OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.odd_not_sqfree_not_pp_cases hr hodd hnsq hnpp
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 5) (b := 2) (t := 61) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 7) (b := 2) (t := 83) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 2) (q := 5) (b := 4) (t := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 11) (b := 2) (t := 126) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 13) (b := 2) (t := 148) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 6) (q := 5) (b := 2) (t := 184) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 2) (q := 7) (b := 4) (t := 190) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 17) (b := 2) (t := 192) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 19) (b := 2) (t := 214) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 5) (a := 4) (q := 7) (b := 2) (t := 210) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 6) (q := 7) (b := 2) (t := 249) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 23) (b := 2) (t := 258) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 5) (b := 4) (t := 307) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 5) (a := 2) (q := 7) (b := 4) (t := 294) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 29) (b := 2) (t := 324) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 5) (a := 4) (q := 11) (b := 2) (t := 322) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 4) (q := 31) (b := 2) (t := 346) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
  · exact OMA.P_oeis_a066919_R1_H1_R1_H2_R1_H3_R1_H1.not_isSquare_sigma_sq (p := 3) (a := 6) (q := 11) (b := 2) (t := 381) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ]) h1
