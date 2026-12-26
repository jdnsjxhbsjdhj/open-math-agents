import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H1_R1

open Nat Finset

private lemma prod_primeFactors_pow_add_one_eq_sum_unitaryDivisors (n : ℕ) (hn : 0 < n) :
    ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) =
      ∑ d ∈ insert n (Erdos1052.properUnitaryDivisors n), d := by
  have hn0 : n ≠ 0 := hn.ne'
  rw [prod_add]
  simp only [prod_const_one, mul_one]
  refine sum_nbij (fun t => ∏ p ∈ t, p ^ n.factorization p) ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_powerset] at ht
    set d := ∏ p ∈ t, p ^ n.factorization p
    set e := ∏ p ∈ n.primeFactors \ t, p ^ n.factorization p
    have hde : d * e = n := by
      have h1 : d * e = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
        rw [← prod_union disjoint_sdiff_self_right, union_sdiff_of_subset ht]
      rw [h1, ← Nat.support_factorization]
      exact prod_factorization_pow_eq_self hn0
    have hd_dvd : d ∣ n := ⟨e, hde.symm⟩
    have hd_pos : 0 < d := pos_of_dvd_of_pos hd_dvd hn
    have hd_le : d ≤ n := le_of_dvd hn hd_dvd
    have hcop : d.Coprime (n / d) := by
      have hdiv : n / d = e := by
        rw [← hde, Nat.mul_div_cancel_left e hd_pos]
      rw [hdiv]
      refine Coprime.prod_left fun p hp => ?_
      refine Coprime.prod_right fun q hq => ?_
      have hp_prime : p.Prime := prime_of_mem_primeFactors (ht hp)
      have hq_prime : q.Prime := prime_of_mem_primeFactors (mem_sdiff.mp hq).1
      have hpq : p ≠ q := fun h => (mem_sdiff.mp hq).2 (h ▸ hp)
      exact ((hp_prime.coprime_iff_not_dvd.mpr fun hdvd =>
        hpq ((prime_dvd_prime_iff_eq hp_prime hq_prime).mp hdvd)).pow_left _).pow_right _
    by_cases hdn : d = n
    · exact mem_insert.mpr (Or.inl hdn)
    · refine mem_insert.mpr (Or.inr ?_)
      simp only [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico]
      exact ⟨⟨hd_pos, lt_of_le_of_ne hd_le hdn⟩, hd_dvd, hcop⟩
  · intro t₁ ht₁ t₂ ht₂ hEq
    simp only [mem_coe, mem_powerset] at ht₁ ht₂
    ext p
    have hmem : ∀ t ⊆ n.primeFactors, p ∈ t ↔
        p.Prime ∧ p ∣ ∏ q ∈ t, q ^ n.factorization q := by
      intro t ht
      constructor
      · intro hp
        have hp_prime : p.Prime := prime_of_mem_primeFactors (ht hp)
        refine ⟨hp_prime, dvd_trans ?_ (dvd_prod_of_mem _ hp)⟩
        exact dvd_pow_self p (Finsupp.mem_support_iff.mp (support_factorization n ▸ ht hp))
      · rintro ⟨hp_prime, hdvd⟩
        rw [hp_prime.prime.dvd_finsetProd_iff] at hdvd
        obtain ⟨q, hq, hpq⟩ := hdvd
        have hq_prime : q.Prime := prime_of_mem_primeFactors (ht hq)
        have hpeq : p = q :=
          (prime_dvd_prime_iff_eq hp_prime hq_prime).mp (hp_prime.dvd_of_dvd_pow hpq)
        exact hpeq ▸ hq
    dsimp only at hEq
    rw [hmem t₁ ht₁, hmem t₂ ht₂, hEq]
  · intro d hd
    have hd_props : 0 < d ∧ d ∣ n ∧ d.Coprime (n / d) := by
      rcases mem_insert.mp (mem_coe.mp hd) with rfl | hd'
      · refine ⟨hn, dvd_refl d, ?_⟩
        rw [Nat.div_self hn]
        exact coprime_one_right d
      · simp only [Erdos1052.properUnitaryDivisors, mem_filter, mem_Ico] at hd'
        exact ⟨hd'.1.1, hd'.2.1, hd'.2.2⟩
    obtain ⟨hd_pos, hd_dvd, hcop⟩ := hd_props
    have hd0 : d ≠ 0 := hd_pos.ne'
    refine ⟨d.primeFactors, mem_powerset.mpr (primeFactors_mono hd_dvd hn0), ?_⟩
    have hfac : ∀ p ∈ d.primeFactors, n.factorization p = d.factorization p := by
      intro p hp
      have hp_prime : p.Prime := prime_of_mem_primeFactors hp
      have hp_dvd_d : p ∣ d := dvd_of_mem_primeFactors hp
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd_dvd
      have hnd0 : n / d ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hmul
        exact hn0 hmul.symm
      have hp_ndvd : ¬ p ∣ n / d := fun h =>
        hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_d h)
      rw [← hmul, Nat.factorization_mul hd0 hnd0, Finsupp.add_apply,
        factorization_eq_zero_of_not_dvd hp_ndvd, add_zero]
    dsimp only
    rw [prod_congr rfl fun p hp => by rw [hfac p hp], ← Nat.support_factorization]
    exact prod_factorization_pow_eq_self hd0
  · intro t _
    rfl

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R3_H1_R1_H1_R1.H1 := by
  intro n hn
  obtain ⟨hsum, hpos⟩ := hn
  refine ⟨hpos, ?_⟩
  rw [prod_primeFactors_pow_add_one_eq_sum_unitaryDivisors n hpos]
  have hnotmem : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [sum_insert hnotmem, hsum, two_mul]
