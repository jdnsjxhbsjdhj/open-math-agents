import OMAReductions.R_Erdos205_erdos_205_variants_odd_counterexamples_R2

-- Step Erdos205.erdos_205.variants.odd_counterexamples.R2.H2: hypothesis H2 of reduction Erdos205.erdos_205.variants.odd_counterexamples.R2
-- Credit: @evowizz
-- H2 := ∀ᶠ B : ℕ in atTop, ∃ q : Finset ℕ, 2 * B ≤ q.card ∧     ∀ p ∈ q, p.Prime ∧ Odd p ∧ p ≤ B ^ 2

private lemma le_two_pow_div_eight : ∀ B : ℕ, 64 ≤ B → B ≤ 2 ^ (B / 8) := by
  intro B hB
  induction B using Nat.strong_induction_on with
  | h B ih =>
    by_cases hlt : B < 72
    · have hdiv : B / 8 = 8 := by omega
      rw [hdiv]
      omega
    · have hprev := ih (B - 8) (by omega) (by omega)
      have hdiv : B / 8 = (B - 8) / 8 + 1 := by omega
      rw [hdiv, pow_succ]
      omega

private lemma four_pow_le_succ_mul_centralBinom (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * Nat.centralBinom m := by
  have hsum : ∑ i ∈ Finset.range (2 * m + 1), (2 * m).choose i = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have h4 : 4 ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
  rw [h4, ← hsum]
  calc ∑ i ∈ Finset.range (2 * m + 1), (2 * m).choose i
      ≤ ∑ _i ∈ Finset.range (2 * m + 1), Nat.centralBinom m := by
        refine Finset.sum_le_sum fun i _ => ?_
        simpa [Nat.centralBinom] using Nat.choose_le_middle i (2 * m)
    _ = (2 * m + 1) * Nat.centralBinom m := by simp

private lemma pow_factorization_centralBinom_le (m p : ℕ) (hm : 1 ≤ m) (hp : p.Prime) :
    p ^ (Nat.centralBinom m).factorization p ≤ 2 * m := by
  have : Fact p.Prime := ⟨hp⟩
  let b : ℕ := Nat.log p (2 * m) + 1
  have hlt2m : Nat.log p (2 * m) < b := Nat.lt_succ_self _
  have hltm : Nat.log p m < b := Nat.lt_succ_of_le (Nat.log_mono_right (by omega))
  have hfact_eq : Nat.centralBinom m * (m.factorial * m.factorial) = (2 * m).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
    rw [show 2 * m - m = m by omega] at h
    simpa [Nat.centralBinom, mul_assoc] using h
  have hcb_ne : Nat.centralBinom m ≠ 0 := Nat.centralBinom_ne_zero m
  have hfac_ne : m.factorial ≠ 0 := Nat.factorial_ne_zero m
  have hv_add : padicValNat p (Nat.centralBinom m) + 2 * padicValNat p m.factorial =
      padicValNat p (2 * m).factorial := by
    have h1 := congrArg (padicValNat p) hfact_eq
    rw [padicValNat.mul hcb_ne (mul_ne_zero hfac_ne hfac_ne),
      padicValNat.mul hfac_ne hfac_ne] at h1
    omega
  have hv2m : padicValNat p (2 * m).factorial = ∑ i ∈ Finset.Ico 1 b, (2 * m) / p ^ i :=
    padicValNat_factorial hlt2m
  have hvm : padicValNat p m.factorial = ∑ i ∈ Finset.Ico 1 b, m / p ^ i :=
    padicValNat_factorial hltm
  have hle_b : padicValNat p (Nat.centralBinom m) ≤ Nat.log p (2 * m) := by
    have hsum_le : ∑ i ∈ Finset.Ico 1 b, (2 * m) / p ^ i ≤
        ∑ i ∈ Finset.Ico 1 b, (2 * (m / p ^ i) + 1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hdpos : 0 < p ^ i := pow_pos hp.pos i
      have h1 := Nat.div_add_mod m (p ^ i)
      have h2 := Nat.mod_lt m hdpos
      have h3 := Nat.div_add_mod (2 * m) (p ^ i)
      have h4 := Nat.mod_lt (2 * m) hdpos
      by_contra hgt
      have hge : 2 * (m / p ^ i) + 2 ≤ 2 * m / p ^ i := by omega
      have hmul : p ^ i * (2 * (m / p ^ i) + 2) ≤ p ^ i * (2 * m / p ^ i) :=
        Nat.mul_le_mul_left _ hge
      have hdist : p ^ i * (2 * (m / p ^ i) + 2) = 2 * (p ^ i * (m / p ^ i)) + 2 * p ^ i := by ring
      rw [hdist] at hmul
      have hk0 : 0 ≤ (2 * m) % p ^ i := Nat.zero_le _
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one] at hsum_le
    rw [hv2m, hvm] at hv_add
    omega
  have hfac_eq_pv : (Nat.centralBinom m).factorization p = padicValNat p (Nat.centralBinom m) :=
    Nat.factorization_def (Nat.centralBinom m) hp
  rw [hfac_eq_pv]
  exact (Nat.pow_le_pow_right hp.pos hle_b).trans (Nat.pow_log_le_self p (by omega))

theorem OMA.solution : OMA.R_Erdos205_erdos_205_variants_odd_counterexamples_R2.H2 := by
  change ∀ᶠ B : ℕ in Filter.atTop, ∃ q : Finset ℕ, 2 * B ≤ q.card ∧
    ∀ p ∈ q, p.Prime ∧ Odd p ∧ p ≤ B ^ 2
  refine Filter.eventually_atTop.mpr ⟨64, fun B hB => ?_⟩
  let m : ℕ := B ^ 2 / 2
  have hm1 : 1 ≤ m := by
    have : 4096 ≤ B ^ 2 := by nlinarith
    omega
  have h2m_le : 2 * m ≤ B ^ 2 := by omega
  have h2m_ge : B ^ 2 - 1 ≤ 2 * m := by omega
  let cb : ℕ := Nat.centralBinom m
  let q : Finset ℕ := cb.primeFactors.erase 2
  refine ⟨q, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hcard_le : cb.primeFactors.card ≤ 2 * B := by
      have hsub : cb.primeFactors ⊆ insert 2 q := by
        intro p hp
        by_cases h2 : p = 2
        · subst h2; exact Finset.mem_insert_self 2 q
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h2, hp⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le 2 q)
      omega
    have hcb_le : cb ≤ (2 * m) ^ (2 * B) := by
      have hprod : ∏ p ∈ cb.primeFactors, p ^ cb.factorization p = cb := by
        simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self (Nat.centralBinom_ne_zero m)
      calc cb
          = ∏ p ∈ cb.primeFactors, p ^ cb.factorization p := hprod.symm
        _ ≤ ∏ _p ∈ cb.primeFactors, (2 * m) := by
            refine Finset.prod_le_prod' fun p hp => ?_
            exact pow_factorization_centralBinom_le m p hm1 (Nat.prime_of_mem_primeFactors hp)
        _ = (2 * m) ^ cb.primeFactors.card := by simp
        _ ≤ (2 * m) ^ (2 * B) := Nat.pow_le_pow_right (by omega) hcard_le
    have h4m_le : 4 ^ m ≤ B ^ (4 * B + 3) := by
      have h1 := four_pow_le_succ_mul_centralBinom m
      have h2 : (2 * m + 1) * cb ≤ (B ^ 2 + 1) * (B ^ 2) ^ (2 * B) :=
        Nat.mul_le_mul (by omega) (hcb_le.trans (Nat.pow_le_pow_left h2m_le (2 * B)))
      have h3 : B ^ 2 + 1 ≤ B ^ 3 := by nlinarith
      have h4 : (B ^ 2) ^ (2 * B) = B ^ (4 * B) := by
        rw [← pow_mul]
        ring_nf
      calc 4 ^ m
          ≤ (2 * m + 1) * cb := h1
        _ ≤ (B ^ 2 + 1) * (B ^ 2) ^ (2 * B) := h2
        _ ≤ B ^ 3 * B ^ (4 * B) := by rw [h4]; exact Nat.mul_le_mul_right _ h3
        _ = B ^ (4 * B + 3) := by rw [← pow_add]; ring_nf
    have hpow_le : B ^ (4 * B + 3) ≤ 2 ^ ((B / 8) * (4 * B + 3)) := by
      calc B ^ (4 * B + 3)
          ≤ (2 ^ (B / 8)) ^ (4 * B + 3) := Nat.pow_le_pow_left (le_two_pow_div_eight B hB) _
        _ = 2 ^ ((B / 8) * (4 * B + 3)) := by rw [← pow_mul]
    have hpow_ge : 2 ^ (B ^ 2 - 1) ≤ 4 ^ m := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) h2m_ge
    have hexp_lt : (B / 8) * (4 * B + 3) < B ^ 2 - 1 := by
      have hmul : 8 * (B / 8) ≤ B := Nat.mul_div_le B 8
      have h8 : 8 * ((B / 8) * (4 * B + 3)) ≤ B * (4 * B + 3) := by
        calc 8 * ((B / 8) * (4 * B + 3))
            = (8 * (B / 8)) * (4 * B + 3) := by ring
          _ ≤ B * (4 * B + 3) := Nat.mul_le_mul_right _ hmul
      have hB2 : 1 ≤ B ^ 2 := by nlinarith
      have hlt8 : B * (4 * B + 3) < 8 * (B ^ 2 - 1) := by
        have hsub : 8 * (B ^ 2 - 1) + 8 = 8 * B ^ 2 := by omega
        nlinarith
      omega
    have hstrict : 2 ^ ((B / 8) * (4 * B + 3)) < 2 ^ (B ^ 2 - 1) :=
      Nat.pow_lt_pow_right (by decide) hexp_lt
    omega
  · intro p hp
    have hne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hmem : p ∈ cb.primeFactors := Finset.mem_of_mem_erase hp
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hmem
    have hodd : Odd p := hprime.odd_of_ne_two hne2
    have hdvd_cb : p ∣ cb := Nat.dvd_of_mem_primeFactors hmem
    have hdvd_fac : p ∣ (2 * m).factorial := by
      have hcb_dvd : cb ∣ (2 * m).factorial := by
        refine ⟨m.factorial * m.factorial, ?_⟩
        have h := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)
        rw [show 2 * m - m = m by omega] at h
        simpa [cb, Nat.centralBinom, mul_assoc] using h.symm
      exact dvd_trans hdvd_cb hcb_dvd
    have hle : p ≤ 2 * m := (hprime.dvd_factorial.mp hdvd_fac)
    exact ⟨hprime, hodd, hle.trans h2m_le⟩
