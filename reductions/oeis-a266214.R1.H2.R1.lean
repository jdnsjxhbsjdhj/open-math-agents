import OMAReductions.R_oeis_a266214_R1

-- Reduction oeis-a266214.R1.H2.R1: splits H2 into Kummer's congruence (provable) and the
-- irregular-pair p-adic valuation bound, proving the von Staudt-Clausen exclusion for
-- (p - 1) | 2n and the factorial lower bound v_p(n) < v_p((2n)!).
-- Credit: @eitan654
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_oeis_a266214_R1_H2_R1

open OMA.S_oeis_a266214

private lemma den_sum_dvd_prod_den {ι : Type*} (s : Finset ι) (f : ι → ℚ) :
    (∑ i ∈ s, f i).den ∣ ∏ i ∈ s, (f i).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact dvd_trans (Rat.add_den_dvd _ _) (Nat.mul_dvd_mul_left _ ih)

private lemma not_dvd_bernoulli_num_of_pred_dvd {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hdvd : (p - 1) ∣ 2 * n) : ¬ (p ∣ (bernoulli (2 * n)).num.natAbs) := by
  obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen n
  let S := (Finset.range (2 * n + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * n)
  have hp_le : p - 1 ≤ 2 * n := Nat.le_of_dvd (by omega) hdvd
  have hp_mem : p ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp, hdvd⟩
  have hsplit : (∑ l ∈ S, (1 : ℚ) / l) = (1 : ℚ) / p + ∑ l ∈ S.erase p, (1 : ℚ) / l := by
    rw [← Finset.add_sum_erase S (fun l : ℕ => (1 : ℚ) / l) hp_mem]
  set s : ℚ := ∑ l ∈ S.erase p, (1 : ℚ) / l
  have hprod_cop : (∏ l ∈ S.erase p, ((1 : ℚ) / l).den).Coprime p := by
    refine Nat.Coprime.prod_left fun l hl => ?_
    simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hl
    obtain ⟨hne, _, hl_prime, _⟩ := hl
    rw [show ((1 : ℚ) / l).den = l by simp [hl_prime.ne_zero]]
    exact (Nat.coprime_primes hl_prime hp).mpr hne
  have hs_cop : s.den.Coprime p :=
    Nat.Coprime.of_dvd_left (den_sum_dvd_prod_den _ _) hprod_cop
  set q : ℚ := (m : ℚ) - s
  have hq_cop : q.den.Coprime p := by
    have hdvd_q : q.den ∣ s.den := by
      change ((m : ℚ) - s).den ∣ s.den
      rw [sub_eq_add_neg]
      exact (Rat.add_den_dvd (m : ℚ) (-s)).trans (by simp)
    exact Nat.Coprime.of_dvd_left hdvd_q hs_cop
  have hq_not_dvd : ¬ (p ∣ q.den) := (Nat.Prime.coprime_iff_not_dvd hp).mp hq_cop.symm
  set b : ℚ := bernoulli (2 * n)
  have hb_eq : b = q - (1 : ℚ) / p := by
    have hm' : (m : ℚ) = b + ∑ l ∈ S, (1 : ℚ) / l := hm
    linarith [hm', hsplit]
  have hq_rat : (b.num : ℚ) / (b.den : ℚ) = (q.num : ℚ) / (q.den : ℚ) - 1 / (p : ℚ) := by
    rw [Rat.num_div_den, Rat.num_div_den, hb_eq]
  have hq_cross : (b.num : ℚ) * ((p : ℚ) * (q.den : ℚ)) =
      (b.den : ℚ) * ((p : ℚ) * (q.num : ℚ) - (q.den : ℚ)) := by
    have h1 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have h2 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h3 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    field_simp [h1, h2, h3] at hq_rat
    linarith
  have hz_cross : b.num * ((p : ℤ) * (q.den : ℤ)) =
      (b.den : ℤ) * ((p : ℤ) * q.num - (q.den : ℤ)) := by
    exact_mod_cast hq_cross
  have hnat : b.num.natAbs * (p * q.den) =
      b.den * ((p : ℤ) * q.num - (q.den : ℤ)).natAbs := by
    have h := congrArg Int.natAbs hz_cross
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h
  have hnot_rhs : ¬ (p ∣ ((p : ℤ) * q.num - (q.den : ℤ)).natAbs) := by
    intro hpd
    have hpz : (p : ℤ) ∣ (p : ℤ) * q.num - (q.den : ℤ) := Int.ofNat_dvd_left.mpr hpd
    have hpq : (p : ℤ) ∣ (q.den : ℤ) := by
      have : (p : ℤ) ∣ (p : ℤ) * q.num - ((p : ℤ) * q.num - (q.den : ℤ)) :=
        dvd_sub (dvd_mul_right (p : ℤ) q.num) hpz
      simpa using this
    exact hq_not_dvd (Int.ofNat_dvd.mp hpq)
  have hp_den : p ∣ b.den := by
    have hp_prod : p ∣ b.den * ((p : ℤ) * q.num - (q.den : ℤ)).natAbs := by
      rw [← hnat]
      exact ⟨b.num.natAbs * q.den, by ring⟩
    exact (hp.dvd_mul.mp hp_prod).resolve_right hnot_rhs
  intro hp_num
  have hgcd : p ∣ Nat.gcd b.num.natAbs b.den := Nat.dvd_gcd hp_num hp_den
  rw [b.reduced] at hgcd
  exact hp.not_dvd_one hgcd

private lemma bernoulli_num_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    (bernoulli (2 * n)).num.natAbs ≠ 0 := by
  intro h0
  have h2 := not_dvd_bernoulli_num_of_pred_dvd hn Nat.prime_two (by simp)
  rw [h0] at h2
  exact h2 (dvd_zero 2)

private lemma not_dvd_bernoulli_den_of_not_pred_dvd {n p : ℕ} (hp : p.Prime)
    (hnot : ¬ ((p - 1) ∣ 2 * n)) : ¬ (p ∣ (bernoulli (2 * n)).den) := by
  obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen n
  let S := (Finset.range (2 * n + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * n)
  set s : ℚ := ∑ l ∈ S, (1 : ℚ) / l
  have hprod_cop : (∏ l ∈ S, ((1 : ℚ) / l).den).Coprime p := by
    refine Nat.Coprime.prod_left fun l hl => ?_
    simp only [S, Finset.mem_filter, Finset.mem_range] at hl
    obtain ⟨_, hl_prime, hl_dvd⟩ := hl
    have hne : l ≠ p := by
      intro heq
      subst heq
      exact hnot hl_dvd
    rw [show ((1 : ℚ) / l).den = l by simp [hl_prime.ne_zero]]
    exact (Nat.coprime_primes hl_prime hp).mpr hne
  have hs_cop : s.den.Coprime p :=
    Nat.Coprime.of_dvd_left (den_sum_dvd_prod_den _ _) hprod_cop
  have hb_eq : bernoulli (2 * n) = (m : ℚ) - s := by
    have hm' : (m : ℚ) = bernoulli (2 * n) + s := hm
    linarith
  have hb_cop : (bernoulli (2 * n)).den.Coprime p := by
    have hdvd_b : (bernoulli (2 * n)).den ∣ s.den := by
      rw [hb_eq, sub_eq_add_neg]
      exact (Rat.add_den_dvd (m : ℚ) (-s)).trans (by simp)
    exact Nat.Coprime.of_dvd_left hdvd_b hs_cop
  exact (Nat.Prime.coprime_iff_not_dvd hp).mp hb_cop.symm

private lemma r_cross_eq (n : ℕ) :
    (r n).num.natAbs * (bernoulli (2 * n)).den * (2 * n).factorial =
    (r n).den * 2 ^ (2 * n - 1) * (bernoulli (2 * n)).num.natAbs := by
  set b : ℚ := bernoulli (2 * n)
  have hq : ((r n).num : ℚ) / ((r n).den : ℚ) =
      (2 : ℚ) ^ (2 * n - 1) * ((b.num : ℚ) / (b.den : ℚ)) / ((2 * n).factorial : ℚ) := by
    rw [Rat.num_div_den, Rat.num_div_den, r]
  have hq_cross : ((r n).num : ℚ) * (b.den : ℚ) * ((2 * n).factorial : ℚ) =
      ((r n).den : ℚ) * (2 : ℚ) ^ (2 * n - 1) * (b.num : ℚ) := by
    have h1 : ((r n).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (r n).den_nz
    have h2 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have h3 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2, h3] at hq
    linarith
  have hz_cross : (r n).num * (b.den : ℤ) * ((2 * n).factorial : ℤ) =
      ((r n).den : ℤ) * (2 : ℤ) ^ (2 * n - 1) * b.num := by
    exact_mod_cast hq_cross
  have h := congrArg Int.natAbs hz_cross
  have h2 : Int.natAbs (2 : ℤ) = 2 := rfl
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow, h2] at h
  exact h

private lemma not_dvd_r_num_of_pred_dvd {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hdvd : (p - 1) ∣ 2 * n) : ¬ (p ∣ (r n).num.natAbs) := by
  intro hpr
  have hcross := r_cross_eq n
  have hp_rhs : p ∣ (r n).den * 2 ^ (2 * n - 1) * (bernoulli (2 * n)).num.natAbs := by
    rw [← hcross]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpr _) _
  rcases hp.dvd_mul.mp hp_rhs with h12 | hb
  · rcases hp.dvd_mul.mp h12 with hden | hpow
    · have hgcd : p ∣ Nat.gcd (r n).num.natAbs (r n).den := Nat.dvd_gcd hpr hden
      rw [(r n).reduced] at hgcd
      exact hp.not_dvd_one hgcd
    · have hp_dvd_2 : p ∣ 2 := hp.dvd_of_dvd_pow hpow
      have hpeq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd_2
      exact hp2 hpeq
  · exact not_dvd_bernoulli_num_of_pred_dvd hn hp hdvd hb

private lemma factorization_lt_of_dvd_r_num {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpr : p ∣ (r n).num.natAbs) :
    (2 * n).factorial.factorization p < (bernoulli (2 * n)).num.natAbs.factorization p := by
  have hcross := r_cross_eq n
  have hb_num_ne : (bernoulli (2 * n)).num.natAbs ≠ 0 := bernoulli_num_ne_zero hn
  have hb_den_ne : (bernoulli (2 * n)).den ≠ 0 := (bernoulli (2 * n)).den_nz
  have hr_den_ne : (r n).den ≠ 0 := (r n).den_nz
  have hfac_ne : (2 * n).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hpow_ne : 2 ^ (2 * n - 1) ≠ 0 := by positivity
  have hr_num_ne : (r n).num.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hcross
    have hpos : 0 < (r n).den * 2 ^ (2 * n - 1) * (bernoulli (2 * n)).num.natAbs :=
      Nat.mul_pos (Nat.mul_pos (Nat.pos_of_ne_zero hr_den_ne)
        (Nat.pos_of_ne_zero hpow_ne)) (Nat.pos_of_ne_zero hb_num_ne)
    omega
  have hv := congrArg (fun m : ℕ => m.factorization p) hcross
  rw [Nat.factorization_mul (Nat.mul_ne_zero hr_num_ne hb_den_ne) hfac_ne,
    Nat.factorization_mul hr_num_ne hb_den_ne,
    Nat.factorization_mul (Nat.mul_ne_zero hr_den_ne hpow_ne) hb_num_ne,
    Nat.factorization_mul hr_den_ne hpow_ne] at hv
  simp only [Finsupp.coe_add, Pi.add_apply] at hv
  have hvr_num : 1 ≤ (r n).num.natAbs.factorization p :=
    (Nat.Prime.dvd_iff_one_le_factorization hp hr_num_ne).mp hpr
  have hvr_den : (r n).den.factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hden
    have hgcd : p ∣ Nat.gcd (r n).num.natAbs (r n).den := Nat.dvd_gcd hpr hden
    rw [(r n).reduced] at hgcd
    exact hp.not_dvd_one hgcd
  have hvpow : (2 ^ (2 * n - 1)).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hpow
    have hp_dvd_2 : p ∣ 2 := hp.dvd_of_dvd_pow hpow
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd_2)
  rw [hvr_den, hvpow] at hv
  omega

private lemma div_le_factorial_factorization {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ m.factorial.factorization p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ,
      Nat.factorization_mul (Nat.succ_ne_zero m) (Nat.factorial_ne_zero m),
      Finsupp.coe_add, Pi.add_apply]
    by_cases hpd : p ∣ (m + 1)
    · have hge1 : 1 ≤ m.succ.factorization p :=
        (Nat.Prime.dvd_iff_one_le_factorization hp (Nat.succ_ne_zero m)).mp hpd
      obtain ⟨k, hk⟩ := hpd
      have hk_pos : 1 ≤ k := by
        rcases k with _ | k
        · simp at hk
        · omega
      have hdiv1 : (m + 1) / p = k := by
        rw [hk, Nat.mul_div_cancel_left k hp.pos]
      have hdiv2 : k - 1 ≤ m / p := by
        have hp_pos : 0 < p := hp.pos
        have hmul : p * (k - 1) ≤ m := by
          have : p * (k - 1) + p = p * k := by
            cases k with
            | zero => omega
            | succ k' => simp [Nat.mul_succ]
          omega
        exact (Nat.le_div_iff_mul_le hp_pos).mpr (by rw [mul_comm]; exact hmul)
      omega
    · have hdiv : (m + 1) / p = m / p := Nat.succ_div_of_not_dvd hpd
      omega

private lemma lt_two_mul_pow_pred {p a : ℕ} (hp3 : 3 ≤ p) (ha : 1 ≤ a) :
    a < 2 * p ^ (a - 1) := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero => simp
    | succ a =>
      have ih' : a + 1 < 2 * p ^ a := ih (by omega)
      have hpow : 2 * p ^ (a + 1) = 2 * p ^ a * p := by
        rw [pow_succ, mul_assoc]
      rw [show a + 1 + 1 - 1 = a + 1 by omega, hpow]
      have h1 : 1 ≤ 2 * p ^ a := by
        have : 1 ≤ p ^ a := Nat.one_le_pow a p (by omega)
        omega
      nlinarith

private lemma factorization_n_lt_factorial {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : p ∣ n) : n.factorization p < (2 * n).factorial.factorization p := by
  set a := n.factorization p
  have ha1 : 1 ≤ a := (Nat.Prime.dvd_iff_one_le_factorization hp (by omega)).mp hpn
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hpa_dvd : p ^ a ∣ n := Nat.ordProj_dvd n p
  have hpa_le : p ^ a ≤ n := Nat.le_of_dvd (by omega) hpa_dvd
  have hdiv_le : 2 * p ^ (a - 1) ≤ (2 * n) / p := by
    have hmul : p * (2 * p ^ (a - 1)) = 2 * p ^ a := by
      have : p ^ a = p * p ^ (a - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel ha1]
      rw [this]
      ring
    have hle : p * (2 * p ^ (a - 1)) ≤ 2 * n := by omega
    exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [mul_comm]; exact hle)
  have hfac := div_le_factorial_factorization hp (2 * n)
  have hlt := lt_two_mul_pow_pred hp3 ha1
  omega

private lemma factorization_le_n_of_not_dvd_div {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime)
    (hp2 : p ≠ 2) (hnot : ¬ ((p - 1) ∣ 2 * n))
    (hq : ¬ (p ∣ (bernoulli (2 * n) / (2 * n : ℚ)).num.natAbs)) :
    (bernoulli (2 * n)).num.natAbs.factorization p ≤ n.factorization p := by
  set b : ℚ := bernoulli (2 * n)
  set q : ℚ := b / (2 * n : ℚ)
  have hq_rat : (q.num : ℚ) / (q.den : ℚ) = ((b.num : ℚ) / (b.den : ℚ)) / (2 * n : ℚ) := by
    rw [Rat.num_div_den, Rat.num_div_den]
  have hq_cross : (q.num : ℚ) * (b.den : ℚ) * (2 * n : ℚ) = (q.den : ℚ) * (b.num : ℚ) := by
    have h1 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h2 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have h3 : (2 * n : ℚ) ≠ 0 := by positivity
    field_simp [h1, h2, h3] at hq_rat
    linarith
  have hz_cross : q.num * (b.den : ℤ) * ((2 * n : ℕ) : ℤ) = (q.den : ℤ) * b.num := by
    exact_mod_cast hq_cross
  have hnat : q.num.natAbs * b.den * (2 * n) = q.den * b.num.natAbs := by
    have h := congrArg Int.natAbs hz_cross
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    exact h
  have hb_num_ne : b.num.natAbs ≠ 0 := bernoulli_num_ne_zero hn
  have hb_den_ne : b.den ≠ 0 := b.den_nz
  have hq_den_ne : q.den ≠ 0 := q.den_nz
  have h2n_ne : 2 * n ≠ 0 := by omega
  have hq_num_ne : q.num.natAbs ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_mul] at hnat
    have hpos : 0 < q.den * b.num.natAbs :=
      Nat.mul_pos (Nat.pos_of_ne_zero hq_den_ne) (Nat.pos_of_ne_zero hb_num_ne)
    omega
  have hv := congrArg (fun m : ℕ => m.factorization p) hnat
  rw [Nat.factorization_mul (Nat.mul_ne_zero hq_num_ne hb_den_ne) h2n_ne,
    Nat.factorization_mul hq_num_ne hb_den_ne,
    Nat.factorization_mul hq_den_ne hb_num_ne,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) (by omega : n ≠ 0)] at hv
  simp only [Finsupp.coe_add, Pi.add_apply] at hv
  have hvq_num : q.num.natAbs.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hq
  have hvb_den : b.den.factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (not_dvd_bernoulli_den_of_not_pred_dvd hp hnot)
  have hv2 : (2 : ℕ).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hp_dvd_2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp_dvd_2)
  rw [hvq_num, hvb_den, hv2] at hv
  omega

/-- Kummer's congruence (non-vanishing mod `p`): for every odd prime `p` and `n ≥ 1` with
`¬ ((p - 1) ∣ 2 * n)`, if `p` does not divide the reduced numerator of
`bernoulli (2 * n % (p - 1))`, then `p` does not divide the reduced numerator of
`bernoulli (2 * n) / (2 * n)`. -/
def H1 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → p.Prime → p ≠ 2 → ¬ ((p - 1) ∣ 2 * n) →
    ¬ (p ∣ (bernoulli (2 * n % (p - 1))).num.natAbs) →
    ¬ (p ∣ (bernoulli (2 * n) / (2 * n : ℚ)).num.natAbs)

/-- Irregular-pair valuation bound: for every odd prime `p` and `n ≥ 1` with `p ∣ n`,
`¬ ((p - 1) ∣ 2 * n)`, and `p ∣ (bernoulli (2 * n % (p - 1))).num.natAbs` (an irregular pair),
the `p`-adic valuation of the numerator of `bernoulli (2 * n)` does not exceed that of `(2 * n)!`. -/
def H2 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → p.Prime → p ≠ 2 → p ∣ n → ¬ ((p - 1) ∣ 2 * n) →
    p ∣ (bernoulli (2 * n % (p - 1))).num.natAbs →
    (bernoulli (2 * n)).num.natAbs.factorization p ≤ (2 * n).factorial.factorization p

theorem main : H1 → H2 → OMA.R_oeis_a266214_R1.H2 := by
  intro h1 h2 n hn p hp hp2 hpg
  have hpn : p ∣ n := (Nat.dvd_gcd_iff.mp hpg).1
  have hpr : p ∣ (r n).num.natAbs := (Nat.dvd_gcd_iff.mp hpg).2
  by_cases hpred : (p - 1) ∣ 2 * n
  · exact not_dvd_r_num_of_pred_dvd hn hp hp2 hpred hpr
  · have hlt := factorization_lt_of_dvd_r_num hn hp hp2 hpr
    by_cases hirr : p ∣ (bernoulli (2 * n % (p - 1))).num.natAbs
    · have hle := h2 n p hn hp hp2 hpn hpred hirr
      omega
    · have hq := h1 n p hn hp hp2 hpred hirr
      have hle := factorization_le_n_of_not_dvd_div hn hp hp2 hpred hq
      have hfac := factorization_n_lt_factorial hn hp hp2 hpn
      omega

end OMA.R_oeis_a266214_R1_H2_R1
