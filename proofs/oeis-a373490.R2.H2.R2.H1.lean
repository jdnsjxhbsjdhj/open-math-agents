import OMAReductions.R_oeis_a373490_R2_H2_R2

-- Credit: @ordinarybob

/-!
# Proof of `oeis-a373490.R2.H2.R2.H1` (6-prime odd squarefree case)

For any odd squarefree `k` with `k.primeFactors.card = 6` and largest prime factor `p >= 17`:
1. The six prime factors satisfy `q_1 >= 3, q_2 >= 5, q_3 >= 7, q_4 >= 11, q_5 >= 13, q_6 >= 17`,
   giving `ader k / k <= 1/3 + 1/5 + 1/7 + 1/11 + 1/13 + 1/17 = 230477 / 255255 < 1`, so `ader k < k`.
2. Combining `ader k = e * plog k`, `primorial p <= p * plog k`, and `primorial p = k * M` yields
   `e * M < p`, hence `2 * M < p` and `primorial p = k * M < p^7`.
3. Bertrand induction (with base cases `p in {31, 37, 41}` and `128^7 <= primorial 43` for
   `43 <= p <= 128`) proves `p^7 <= primorial p` for all primes `p >= 31`, forcing `p in {17, 19, 23, 29}`.
4. Counting missing odd primes below `p` eliminates `p = 23` (`M >= 18`, `2M >= 36 > 23`),
   `p = 29` (`M >= 54`, `2M >= 108 > 29`), and reduces `p = 19` to `k = 1616615` and `p = 17`
   to `k = 255255`, both ruled out by direct arithmetic.
-/

namespace OMA.P_oeis_a373490_R2_H2_R2_H1

open scoped BigOperators
open Finset OMA.S_oeis_a373490

private lemma ader_sf {k : ℕ} (hk : Squarefree k) :
    ader k = ∑ q ∈ k.primeFactors, k / q := by
  unfold ader
  apply Finset.sum_congr rfl
  intro q hq
  rw [Nat.factorization_eq_one_of_squarefree hk (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq), one_mul]

private lemma plog_sf {k : ℕ} (hk : Squarefree k) :
    plog k = ∑ q ∈ k.primeFactors, ∏ r ∈ (Finset.range q).filter Nat.Prime, r := by
  unfold plog
  apply Finset.sum_congr rfl
  intro q hq
  rw [Nat.factorization_eq_one_of_squarefree hk (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq), one_mul]

private lemma prevPrim_eq_primorial_pred {p : ℕ} (hp : p.Prime) :
    (∏ q ∈ (Finset.range p).filter Nat.Prime, q) = primorial (p - 1) := by
  have hpos : 0 < p := hp.pos
  rw [primorial]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩

private lemma primorial_prime_eq {p : ℕ} (hp : p.Prime) :
    primorial p = p * primorial (p - 1) := by
  have hpos : 0 < p := hp.pos
  rw [primorial, Finset.prod_filter, Finset.prod_range_succ,
    if_pos hp, ← Finset.prod_filter, prevPrim_eq_primorial_pred hp, mul_comm]

private lemma primorial_mono {a b : ℕ} (hab : a ≤ b) : primorial a ≤ primorial b := by
  apply Nat.le_of_dvd (primorial_pos _)
  apply Finset.prod_dvd_prod_of_subset
  intro r hr
  simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
  exact ⟨by omega, hr.2⟩

private lemma primorial_eq_two_mul_odd {p : ℕ} (hp2 : 2 ≤ p) :
    primorial p = 2 * ∏ q ∈ ((Finset.range (p + 1)).filter Nat.Prime).erase 2, q := by
  rw [primorial]
  have h2mem : 2 ∈ (Finset.range (p + 1)).filter Nat.Prime :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  exact (Finset.mul_prod_erase _ _ h2mem).symm

private lemma pow7_le_primorial {p : ℕ} (hp : p.Prime) (hp31 : 31 ≤ p) :
    p ^ 7 ≤ primorial p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hlt : p < 129
    · by_cases h43 : 43 ≤ p
      · have hbase : 128 ^ 7 ≤ primorial 43 := by decide
        have hp128 : p ^ 7 ≤ 128 ^ 7 := Nat.pow_le_pow_left (by omega) 7
        exact hp128.trans (hbase.trans (primorial_mono h43))
      · have hcases : p = 31 ∨ p = 37 ∨ p = 41 := by
          interval_cases p
          · left; rfl
          · exact absurd hp (by decide)
          · exact absurd hp (by decide)
          · exact absurd hp (by decide)
          · exact absurd hp (by decide)
          · exact absurd hp (by decide)
          · right; left; rfl
          · exact absurd hp (by decide)
          · exact absurd hp (by decide)
          · exact absurd hp (by decide)
          · right; right; rfl
          · exact absurd hp (by decide)
        rcases hcases with rfl | rfl | rfl <;> decide
    · let m := (p - 1) / 2
      have hm : 64 ≤ m := by omega
      obtain ⟨q, hqp, hmlt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
      have hq31 : 31 ≤ q := by omega
      have hqlt : q < p := by omega
      have hq_ih : q ^ 7 ≤ primorial q := ih q hqlt hqp hq31
      have hq_mono : primorial q ≤ primorial (p - 1) := primorial_mono (by omega)
      have hp_le_2q : p ≤ 2 * q := by omega
      calc p ^ 7 ≤ (2 * q) ^ 7 := Nat.pow_le_pow_left hp_le_2q 7
        _ = 128 * q ^ 7 := by ring
        _ ≤ p * primorial q := Nat.mul_le_mul (by omega) hq_ih
        _ ≤ p * primorial (p - 1) := Nat.mul_le_mul_left p hq_mono
        _ = primorial p := (primorial_prime_eq hp).symm

private lemma ader_lt_of_card_six {k : ℕ} (hk : Squarefree k) (hodd : Odd k)
    (hcard : k.primeFactors.card = 6) : ader k < k := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk.ne_zero
  let l := k.primeFactors.sort (· ≤ ·)
  have hlen : l.length = 6 := by simp [l, hcard]
  have hnd : l.Nodup := k.primeFactors.sort_nodup _
  have hsorted : l.Pairwise (· ≤ ·) := k.primeFactors.pairwise_sort _
  match hl : l with
  | [a, b, c, d, f, g] =>
    have hmem : ∀ x ∈ ([a, b, c, d, f, g] : List ℕ), x ∈ k.primeFactors := by
      intro x hx; exact (Finset.mem_sort _).mp (hl ▸ hx)
    have hlt_list : a < b ∧ b < c ∧ c < d ∧ d < f ∧ f < g := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.nodup_cons, List.nodup_nil, and_true] at hsorted hnd
      omega
    have ha3 : 3 ≤ a := by
      have hp := Nat.prime_of_mem_primeFactors (hmem a (by simp))
      have hne : a ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors (hmem a (by simp)))
      have := hp.two_le; omega
    have hb5 : 5 ≤ b := by
      have hp := Nat.prime_of_mem_primeFactors (hmem b (by simp))
      have h4 : b ≠ 4 := fun h => absurd (h ▸ hp) (by decide)
      omega
    have hc7 : 7 ≤ c := by
      have hp := Nat.prime_of_mem_primeFactors (hmem c (by simp))
      have h6 : c ≠ 6 := fun h => absurd (h ▸ hp) (by decide)
      omega
    have hd11 : 11 ≤ d := by
      have hp := Nat.prime_of_mem_primeFactors (hmem d (by simp))
      have h8 : d ≠ 8 := fun h => absurd (h ▸ hp) (by decide)
      have h9 : d ≠ 9 := fun h => absurd (h ▸ hp) (by decide)
      have h10 : d ≠ 10 := fun h => absurd (h ▸ hp) (by decide)
      omega
    have hf13 : 13 ≤ f := by
      have hp := Nat.prime_of_mem_primeFactors (hmem f (by simp))
      have h12 : f ≠ 12 := fun h => absurd (h ▸ hp) (by decide)
      omega
    have hg17 : 17 ≤ g := by
      have hp := Nat.prime_of_mem_primeFactors (hmem g (by simp))
      have h14 : g ≠ 14 := fun h => absurd (h ▸ hp) (by decide)
      have h15 : g ≠ 15 := fun h => absurd (h ▸ hp) (by decide)
      have h16 : g ≠ 16 := fun h => absurd (h ▸ hp) (by decide)
      omega
    have hset : k.primeFactors = {a, b, c, d, f, g} := by
      ext x
      rw [← Finset.mem_sort (· ≤ ·)]
      change x ∈ l ↔ _
      rw [hl]
      simp
    have hsub : ∀ x ∈ ({a, b, c, d, f, g} : Finset ℕ), x ∣ k := fun x hx =>
      Nat.dvd_of_mem_primeFactors (hset.symm ▸ hx)
    have hsum : ader k = k / a + k / b + k / c + k / d + k / f + k / g := by
      rw [ader_sf hk, hset,
        Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_singleton]
      ring
    have h1 : 3 * (k / a) ≤ k := (Nat.mul_le_mul_right _ ha3).trans_eq (Nat.mul_div_cancel' (hsub a (by simp)))
    have h2 : 5 * (k / b) ≤ k := (Nat.mul_le_mul_right _ hb5).trans_eq (Nat.mul_div_cancel' (hsub b (by simp)))
    have h3 : 7 * (k / c) ≤ k := (Nat.mul_le_mul_right _ hc7).trans_eq (Nat.mul_div_cancel' (hsub c (by simp)))
    have h4 : 11 * (k / d) ≤ k := (Nat.mul_le_mul_right _ hd11).trans_eq (Nat.mul_div_cancel' (hsub d (by simp)))
    have h5 : 13 * (k / f) ≤ k := (Nat.mul_le_mul_right _ hf13).trans_eq (Nat.mul_div_cancel' (hsub f (by simp)))
    have h6 : 17 * (k / g) ≤ k := (Nat.mul_le_mul_right _ hg17).trans_eq (Nat.mul_div_cancel' (hsub g (by simp)))
    omega
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | [_, _, _] => simp at hlen
  | [_, _, _, _] => simp at hlen
  | [_, _, _, _, _] => simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

private lemma solve_H1 : OMA.R_oeis_a373490_R2_H2_R2.H1 := by
  intro k p e M _hk2 hk hodd hcard hp_mem htop hp17 hM _hM_even he _ _ _ _ heq
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk.ne_zero
  have hM_pos : 0 < M := by
    by_contra h
    have : M = 0 := by omega
    rw [this, mul_zero] at hM
    exact (primorial_pos p).ne' hM
  have hlog_ge : primorial p ≤ p * plog k := by
    have hterm : primorial (p - 1) ≤ plog k := by
      rw [plog_sf hk]
      calc primorial (p - 1)
          = ∏ q ∈ (Finset.range p).filter Nat.Prime, q := (prevPrim_eq_primorial_pred hp_pr).symm
        _ ≤ ∑ q ∈ k.primeFactors, ∏ r ∈ (Finset.range q).filter Nat.Prime, r :=
            Finset.single_le_sum (f := fun q => ∏ r ∈ (Finset.range q).filter Nat.Prime, r)
              (fun _ _ => Nat.zero_le _) hp_mem
    rw [primorial_prime_eq hp_pr]
    exact Nat.mul_le_mul_left p hterm
  have had_lt : ader k < k := ader_lt_of_card_six hk hodd hcard
  have heM_lt_p : e * M < p := by
    have : (e * M) * primorial p < p * primorial p := by
      calc (e * M) * primorial p
          ≤ (e * M) * (p * plog k) := Nat.mul_le_mul_left _ hlog_ge
        _ = p * (M * (e * plog k)) := by ring
        _ = p * (M * ader k) := by rw [heq]
        _ < p * (M * k) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left had_lt hM_pos) hp_pr.pos
        _ = p * primorial p := by rw [hM]; ring
    exact Nat.lt_of_mul_lt_mul_right this
  have hM_lt_p : 2 * M < p := lt_of_le_of_lt (Nat.mul_le_mul_right M (by omega)) heM_lt_p
  have hk_le_p6 : k ≤ p ^ 6 := by
    rw [← Nat.prod_primeFactors_of_squarefree hk]
    calc ∏ q ∈ k.primeFactors, q
        ≤ ∏ _q ∈ k.primeFactors, p := Finset.prod_le_prod' fun q hq => htop q hq
      _ = p ^ k.primeFactors.card := by simp
      _ = p ^ 6 := by rw [hcard]
  have hp_lt_31 : p < 31 := by
    by_contra h31
    push Not at h31
    have hpow := pow7_le_primorial hp_pr h31
    have : primorial p < p ^ 7 := by
      calc primorial p = k * M := hM
        _ ≤ p ^ 6 * M := Nat.mul_le_mul_right M hk_le_p6
        _ < p ^ 6 * p := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos hp_pr.pos)
        _ = p ^ 7 := by ring
    omega
  have hpcases : p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 := by
    interval_cases p
    · left; rfl
    · exact absurd hp_pr (by decide)
    · right; left; rfl
    · exact absurd hp_pr (by decide)
    · exact absurd hp_pr (by decide)
    · exact absurd hp_pr (by decide)
    · right; right; left; rfl
    · exact absurd hp_pr (by decide)
    · exact absurd hp_pr (by decide)
    · exact absurd hp_pr (by decide)
    · exact absurd hp_pr (by decide)
    · exact absurd hp_pr (by decide)
    · right; right; right; rfl
    · exact absurd hp_pr (by decide)
  have hsub_all : k.primeFactors ⊆ ((Finset.range (p + 1)).filter Nat.Prime).erase 2 := by
    intro q hq
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.prime_of_mem_primeFactors hq⟩⟩
    · exact fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hq)
    · have := htop q hq; omega
  have hM_prod : M = 2 * ∏ q ∈ (((Finset.range (p + 1)).filter Nat.Prime).erase 2) \ k.primeFactors, q := by
    let S := ((Finset.range (p + 1)).filter Nat.Prime).erase 2
    have hprodS : ∏ q ∈ S, q = k * ∏ q ∈ S \ k.primeFactors, q := by
      have hu : k.primeFactors ∪ (S \ k.primeFactors) = S := Finset.union_sdiff_of_subset hsub_all
      calc ∏ q ∈ S, q
          = ∏ q ∈ k.primeFactors ∪ (S \ k.primeFactors), q := by rw [hu]
        _ = (∏ q ∈ k.primeFactors, q) * ∏ q ∈ S \ k.primeFactors, q :=
            Finset.prod_union Finset.disjoint_sdiff
        _ = k * ∏ q ∈ S \ k.primeFactors, q := by rw [Nat.prod_primeFactors_of_squarefree hk]
    have hprim : primorial p = k * (2 * ∏ q ∈ S \ k.primeFactors, q) := by
      rw [primorial_eq_two_mul_odd hp_pr.two_le, hprodS]; ring
    exact Nat.eq_of_mul_eq_mul_left hk_pos (hM.symm.trans hprim)
  rcases hpcases with rfl | rfl | rfl | rfl
  · let S := ((Finset.range (17 + 1)).filter Nat.Prime).erase 2
    have hS : S = {3, 5, 7, 11, 13, 17} := by decide
    have heq_set : k.primeFactors = {3, 5, 7, 11, 13, 17} := by
      apply Finset.eq_of_subset_of_card_le
      · exact hS ▸ hsub_all
      · rw [hcard]; decide
    have hk_val : k = 255255 := by
      rw [← Nat.prod_primeFactors_of_squarefree hk, heq_set]; decide
    have h1 : ader k = 230456 := by
      rw [ader_sf hk, heq_set, hk_val]; decide
    have h2 : plog k = 32588 := by
      rw [plog_sf hk, heq_set]; decide
    rw [h1, h2] at heq
    omega
  · let S := ((Finset.range (19 + 1)).filter Nat.Prime).erase 2
    have hS : S = {3, 5, 7, 11, 13, 17, 19} := by decide
    have hdiff_card : (S \ k.primeFactors).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub_all, hcard]; change S.card - 6 = 1; rw [hS]; decide
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hdiff_card
    have hr_in : r ∈ ({3, 5, 7, 11, 13, 17, 19} : Finset ℕ) := by
      have : r ∈ S := (Finset.mem_sdiff.mp (hr ▸ Finset.mem_singleton_self r)).1
      exact hS ▸ this
    have hMr : M = 2 * r := by
      rw [hM_prod]; change 2 * ∏ q ∈ S \ k.primeFactors, q = 2 * r
      rw [hr, Finset.prod_singleton]
    have hr_eq3 : r = 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
      rcases hr_in with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    subst hr_eq3
    have heq_set : k.primeFactors = {5, 7, 11, 13, 17, 19} := by
      have hu : k.primeFactors = S \ (S \ k.primeFactors) := by
        rw [Finset.sdiff_sdiff_eq_self hsub_all]
      rw [hu, hr, hS]; decide
    have hk_val : k = 1616615 := by
      rw [← Nat.prod_primeFactors_of_squarefree hk, heq_set]; decide
    have h1 : ader k = 1005768 := by
      rw [ader_sf hk, heq_set, hk_val]; decide
    have h2 : plog k = 543096 := by
      rw [plog_sf hk, heq_set]; decide
    rw [h1, h2] at heq
    have : 2 * 543096 ≤ e * 543096 := Nat.mul_le_mul_right 543096 (by omega)
    omega
  · let S := ((Finset.range (23 + 1)).filter Nat.Prime).erase 2
    have hS : S = {3, 5, 7, 11, 13, 17, 19, 23} := by decide
    have hdiff_card : (S \ k.primeFactors).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub_all, hcard]; change S.card - 6 = 2; rw [hS]; decide
    have hprod_ge : 3 ^ 2 ≤ ∏ q ∈ S \ k.primeFactors, q := by
      calc 3 ^ 2 = ∏ _q ∈ S \ k.primeFactors, 3 := by rw [Finset.prod_const, hdiff_card]
        _ ≤ ∏ q ∈ S \ k.primeFactors, q := by
          apply Finset.prod_le_prod'
          intro q hq
          have hqS : q ∈ ({3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) :=
            hS ▸ (Finset.mem_sdiff.mp hq).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
          rcases hqS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hM_ge : 18 ≤ M := by
      rw [hM_prod]; change 18 ≤ 2 * ∏ q ∈ S \ k.primeFactors, q
      exact Nat.mul_le_mul_left 2 hprod_ge
    omega
  · let S := ((Finset.range (29 + 1)).filter Nat.Prime).erase 2
    have hS : S = {3, 5, 7, 11, 13, 17, 19, 23, 29} := by decide
    have hdiff_card : (S \ k.primeFactors).card = 3 := by
      rw [Finset.card_sdiff_of_subset hsub_all, hcard]; change S.card - 6 = 3; rw [hS]; decide
    have hprod_ge : 3 ^ 3 ≤ ∏ q ∈ S \ k.primeFactors, q := by
      calc 3 ^ 3 = ∏ _q ∈ S \ k.primeFactors, 3 := by rw [Finset.prod_const, hdiff_card]
        _ ≤ ∏ q ∈ S \ k.primeFactors, q := by
          apply Finset.prod_le_prod'
          intro q hq
          have hqS : q ∈ ({3, 5, 7, 11, 13, 17, 19, 23, 29} : Finset ℕ) :=
            hS ▸ (Finset.mem_sdiff.mp hq).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
          rcases hqS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hM_ge : 54 ≤ M := by
      rw [hM_prod]; change 54 ≤ 2 * ∏ q ∈ S \ k.primeFactors, q
      exact Nat.mul_le_mul_left 2 hprod_ge
    omega

end OMA.P_oeis_a373490_R2_H2_R2_H1

theorem OMA.solution : OMA.R_oeis_a373490_R2_H2_R2.H1 :=
  OMA.P_oeis_a373490_R2_H2_R2_H1.solve_H1
