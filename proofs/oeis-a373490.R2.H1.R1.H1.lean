import OMAReductions.R_oeis_a373490_R2_H1_R1

open scoped BigOperators
open OMA.S_oeis_a373490 (ader plog)

private lemma ader_eq_of_squarefree {k : ℕ} (hk : Squarefree k) :
    ader k = ∑ p ∈ k.primeFactors, k / p := by
  unfold ader
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hk (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp), one_mul]

private lemma plog_eq_of_squarefree {k : ℕ} (hk : Squarefree k) :
    plog k = ∑ p ∈ k.primeFactors, ∏ q ∈ (Finset.range p).filter Nat.Prime, q := by
  unfold plog
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hk (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp), one_mul]

private lemma prim_2 : ∏ q ∈ (Finset.range 2).filter Nat.Prime, q = 1 := by
  norm_num [Finset.prod_filter, Finset.prod_range_succ]

private lemma prim_3 : ∏ q ∈ (Finset.range 3).filter Nat.Prime, q = 2 := by
  norm_num [Finset.prod_filter, Finset.prod_range_succ]

private lemma prim_5 : ∏ q ∈ (Finset.range 5).filter Nat.Prime, q = 6 := by
  norm_num [Finset.prod_filter, Finset.prod_range_succ]

private lemma prim_7 : ∏ q ∈ (Finset.range 7).filter Nat.Prime, q = 30 := by
  norm_num [Finset.prod_filter, Finset.prod_range_succ]

private lemma prim_11 : ∏ q ∈ (Finset.range 11).filter Nat.Prime, q = 210 := by
  norm_num [Finset.prod_filter, Finset.prod_range_succ]

private lemma prim_ge_of_ge_13 {p : ℕ} (hp : 13 ≤ p) :
    2310 ≤ ∏ q ∈ (Finset.range p).filter Nat.Prime, q := by
  have hsub : ({2, 3, 5, 7, 11} : Finset ℕ) ⊆ (Finset.range p).filter Nat.Prime := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hq with rfl | rfl | rfl | rfl | rfl <;> refine ⟨by omega, by norm_num⟩
  have hprod : ∏ q ∈ ({2, 3, 5, 7, 11} : Finset ℕ), q = 2310 := by norm_num
  rw [← hprod]
  exact Finset.prod_le_prod_of_subset_of_one_le' hsub fun q hq _ =>
    (Finset.mem_filter.mp hq).2.pos

private lemma large_prime_case {k e p : ℕ} (hk302 : k ≤ 302) (hs : Squarefree k)
    (h2 : 2 ∈ k.primeFactors) (hp_mem : p ∈ k.primeFactors) (hp13 : 13 ≤ p)
    (he1 : 1 < e) : ader k ≠ e * plog k := by
  have hplog_ge : 2310 ≤ plog k := by
    rw [plog_eq_of_squarefree hs]
    exact (prim_ge_of_ge_13 hp13).trans
      (Finset.single_le_sum (f := fun p => ∏ q ∈ (Finset.range p).filter Nat.Prime, q)
        (fun _ _ => Nat.zero_le _) hp_mem)
  set s := k.primeFactors.erase 2
  set r := s.erase p
  have hp_ne_2 : p ≠ 2 := by omega
  have hp_s : p ∈ s := Finset.mem_erase.mpr ⟨hp_ne_2, hp_mem⟩
  have hprod_k : ∏ q ∈ k.primeFactors, q = k := Nat.prod_primeFactors_of_squarefree hs
  have hmul : 2 * (p * ∏ q ∈ r, q) = k := by
    have h1 : p * ∏ q ∈ r, q = ∏ q ∈ s, q := Finset.mul_prod_erase s id hp_s
    have h2' : 2 * ∏ q ∈ s, q = ∏ q ∈ k.primeFactors, q :=
      Finset.mul_prod_erase k.primeFactors id h2
    linarith
  have hprod_r_le : ∏ q ∈ r, q ≤ 11 := by nlinarith
  have h3pow : 3 ^ r.card ≤ ∏ q ∈ r, q := by
    calc 3 ^ r.card = ∏ _q ∈ r, (3 : ℕ) := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ r, q := by
        apply Finset.prod_le_prod'
        intro q hq
        have hqs := Finset.mem_of_mem_erase hq
        have hq2 : q ≠ 2 := (Finset.mem_erase.mp hqs).1
        have hqpf : q ∈ k.primeFactors := Finset.mem_of_mem_erase hqs
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqpf
        have := hqp.two_le
        omega
  have hr_card : r.card ≤ 2 := by
    by_contra h
    push Not at h
    have : 27 ≤ 3 ^ r.card := by
      calc (27 : ℕ) = 3 ^ 3 := by norm_num
        _ ≤ 3 ^ r.card := Nat.pow_le_pow_right (by norm_num) h
    omega
  have hcard : k.primeFactors.card ≤ 4 := by
    have h1 : s.card = r.card + 1 := (Finset.card_erase_add_one hp_s).symm
    have h2' : k.primeFactors.card = s.card + 1 := (Finset.card_erase_add_one h2).symm
    omega
  have hader_le : ader k ≤ 604 := by
    rw [ader_eq_of_squarefree hs]
    calc ∑ q ∈ k.primeFactors, k / q
        ≤ ∑ _q ∈ k.primeFactors, (151 : ℕ) := by
          apply Finset.sum_le_sum
          intro q hq
          have hq2 : 2 ≤ q := (Nat.prime_of_mem_primeFactors hq).two_le
          have := Nat.div_le_div_left (a := k) hq2 (by norm_num : 0 < 2)
          omega
      _ = k.primeFactors.card * 151 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 4 * 151 := by omega
      _ = 604 := by norm_num
  nlinarith

private lemma pf_subset_small {k : ℕ} (h : ∀ p ∈ k.primeFactors, p < 13) :
    k.primeFactors ⊆ {2, 3, 5, 7, 11} := by
  intro p hp
  have hlt : p < 13 := h p hp
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have h2 : 2 ≤ p := hpr.two_le
  interval_cases p
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exfalso; norm_num at hpr
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exfalso; norm_num at hpr
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exfalso; norm_num at hpr
  · exfalso; norm_num at hpr
  · exfalso; norm_num at hpr
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exfalso; norm_num at hpr

private lemma pf_eq_helper {k : ℕ} {s : Finset ℕ}
    (hsub : k.primeFactors ⊆ {2, 3, 5, 7, 11})
    (hss : ∀ q ∈ s, q ∈ k.primeFactors)
    (hrev : ∀ q ∈ ({2, 3, 5, 7, 11} : Finset ℕ), q ∈ k.primeFactors → q ∈ s) :
    k.primeFactors = s :=
  Finset.Subset.antisymm (fun q hq => hrev q (hsub hq) hq) hss

theorem OMA.solution : OMA.R_oeis_a373490_R2_H1_R1.H1 := by
  intro k hk2 hk302 hs heven e he1 _heodd _hke hkp heq
  have h2k : 2 ∣ k := even_iff_two_dvd.mp heven
  have h2mem : 2 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2k, hs.ne_zero⟩
  by_cases hbig : ∃ p ∈ k.primeFactors, 13 ≤ p
  · rcases hbig with ⟨p, hp_mem, hp13⟩
    exact large_prime_case hk302 hs h2mem hp_mem hp13 he1 heq
  · push Not at hbig
    have hsub := pf_subset_small hbig
    have hprod_k : ∏ q ∈ k.primeFactors, q = k := Nat.prod_primeFactors_of_squarefree hs
    have hader := ader_eq_of_squarefree hs
    have hplog := plog_eq_of_squarefree hs
    by_cases h3 : 3 ∈ k.primeFactors <;>
    by_cases h5 : 5 ∈ k.primeFactors <;>
    by_cases h7 : 7 ∈ k.primeFactors <;>
    by_cases h11 : 11 ∈ k.primeFactors
    · -- {2,3,5,7,11}: k = 2310 > 302
      have hpf : k.primeFactors = {2, 3, 5, 7, 11} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by intro q hq _; exact hq)
      rw [hpf] at hprod_k; norm_num at hprod_k; omega
    · -- {2,3,5,7}: k = 210, plog = 39, 3 | gcd
      have hpf : k.primeFactors = {2, 3, 5, 7} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h11)
      rw [hpf] at hprod_k hplog
      norm_num [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Finset.sum_singleton, prim_2, prim_3, prim_5, prim_7] at hprod_k hplog
      exact Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 3) (by omega) (by omega) hkp
    · -- {2,3,5,11}: k = 330 > 302
      have hpf : k.primeFactors = {2, 3, 5, 11} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h7)
      rw [hpf] at hprod_k; norm_num at hprod_k; omega
    · -- {2,3,5}: k = 30, plog = 9, 3 | gcd
      have hpf : k.primeFactors = {2, 3, 5} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h7 | exact absurd hqm h11)
      rw [hpf] at hprod_k hplog
      norm_num [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Finset.sum_singleton, prim_2, prim_3, prim_5] at hprod_k hplog
      exact Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 3) (by omega) (by omega) hkp
    · -- {2,3,7,11}: k = 462 > 302
      have hpf : k.primeFactors = {2, 3, 7, 11} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h5)
      rw [hpf] at hprod_k; norm_num at hprod_k; omega
    · -- {2,3,7}: k = 42, plog = 33, 3 | gcd
      have hpf : k.primeFactors = {2, 3, 7} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h5 | exact absurd hqm h11)
      rw [hpf] at hprod_k hplog
      norm_num [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Finset.sum_singleton, prim_2, prim_3, prim_7] at hprod_k hplog
      exact Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 3) (by omega) (by omega) hkp
    · -- {2,3,11}: k = 66, ader = 61, plog = 213
      have hpf : k.primeFactors = {2, 3, 11} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h5 | exact absurd hqm h7)
      rw [hpf] at hprod_k hader hplog
      norm_num [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Finset.sum_singleton, prim_2, prim_3, prim_11] at hprod_k hader hplog
      subst hprod_k; nlinarith
    · -- {2,3}: k = 6, plog = 3, 3 | gcd
      have hpf : k.primeFactors = {2, 3} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h5 | exact absurd hqm h7 | exact absurd hqm h11)
      rw [hpf] at hprod_k hplog
      norm_num [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Finset.sum_singleton, prim_2, prim_3] at hprod_k hplog
      exact Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 3) (by omega) (by omega) hkp
    · -- {2,5,7,11}: k = 770 > 302
      have hpf : k.primeFactors = {2, 5, 7, 11} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h3)
      rw [hpf] at hprod_k; norm_num at hprod_k; omega
    · -- {2,5,7}: k = 70, ader = 59, plog = 37
      have hpf : k.primeFactors = {2, 5, 7} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h3 | exact absurd hqm h11)
      rw [hpf] at hprod_k hader hplog
      norm_num [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Finset.sum_singleton, prim_2, prim_5, prim_7] at hprod_k hader hplog
      subst hprod_k; nlinarith
    · -- {2,5,11}: k = 110, ader = 87, plog = 217
      have hpf : k.primeFactors = {2, 5, 11} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h3 | exact absurd hqm h7)
      rw [hpf] at hprod_k hader hplog
      norm_num [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Finset.sum_singleton, prim_2, prim_5, prim_11] at hprod_k hader hplog
      subst hprod_k; nlinarith
    · -- {2,5}: k = 10, ader = 7, plog = 7
      have hpf : k.primeFactors = {2, 5} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h3 | exact absurd hqm h7 | exact absurd hqm h11)
      rw [hpf] at hprod_k hader hplog
      norm_num [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Finset.sum_singleton, prim_2, prim_5] at hprod_k hader hplog
      subst hprod_k; nlinarith
    · -- {2,7,11}: k = 154, ader = 113, plog = 241
      have hpf : k.primeFactors = {2, 7, 11} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h3 | exact absurd hqm h5)
      rw [hpf] at hprod_k hader hplog
      norm_num [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Finset.sum_singleton, prim_2, prim_7, prim_11] at hprod_k hader hplog
      subst hprod_k; nlinarith
    · -- {2,7}: k = 14, ader = 9, plog = 31
      have hpf : k.primeFactors = {2, 7} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h3 | exact absurd hqm h5 | exact absurd hqm h11)
      rw [hpf] at hprod_k hader hplog
      norm_num [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Finset.sum_singleton, prim_2, prim_7] at hprod_k hader hplog
      subst hprod_k; nlinarith
    · -- {2,11}: k = 22, ader = 13, plog = 211
      have hpf : k.primeFactors = {2, 11} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq; rcases hq with rfl | rfl <;> assumption)
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h3 | exact absurd hqm h5 | exact absurd hqm h7)
      rw [hpf] at hprod_k hader hplog
      norm_num [Finset.prod_insert, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
        Finset.prod_singleton, Finset.sum_singleton, prim_2, prim_11] at hprod_k hader hplog
      subst hprod_k; nlinarith
    · -- {2}: k = 2, ader = 1, plog = 1
      have hpf : k.primeFactors = {2} := pf_eq_helper hsub
        (by intro q hq; simp only [Finset.mem_singleton] at hq; rwa [hq])
        (by intro q hq hqm; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | tauto | exact absurd hqm h3 | exact absurd hqm h5 | exact absurd hqm h7 | exact absurd hqm h11)
      rw [hpf] at hprod_k hader hplog
      simp only [Finset.prod_singleton, Finset.sum_singleton, prim_2] at hprod_k hader hplog
      norm_num at hprod_k hader hplog
      subst hprod_k; nlinarith
