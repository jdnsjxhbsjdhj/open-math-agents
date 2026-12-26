import OMAReductions.R_oeis_a373490_R2_H1_R2

/-!
Proof of `OMA.R_oeis_a373490_R2_H1_R2.H1` (the 5-prime even squarefree case for OEIS A373490).

Proof overview:
1. Since `k` is squarefree with `k.primeFactors.card = 5`, `2 ∈ k.primeFactors`, `p ∈ k.primeFactors`,
   and every prime factor of `k` is `≤ p`, the quotient `M = primorial p / k` equals the product of
   all primes in `P p \ k.primeFactors`, where `P n = (Finset.range (n + 1)).filter Nat.Prime`.
   Moreover, for any finset `S ⊆ P p` of odd primes strictly below `p`, at most 3 elements of `S`
   can lie in `k.primeFactors`, so `S \ k.primeFactors` has at least `S.card - 3` elements and its
   product divides `M`.
2. Combining `Odd e` and `1 < e` gives `3 ≤ e`, so the budget hypothesis implies
   `6930 * M ≤ p * (70 * p + 2717)`.
3. For `p ≥ 17`, this budget is impossible:
   - `p = 17`: `S = {3, 5, 7, 11, 13}` leaves at least 2 distinct odd primes dividing `M`, giving `M ≥ 15`.
   - `p = 19, 23, 29 ≤ p ≤ 40`: `S` has 6, 7, or 8 odd primes `< p`, giving `M ≥ 3^3, 3^4, 3^5`.
   - `41 ≤ p ≤ 50000`: `S = {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}` has product `3710419656165`
     and at most 3 factors `≤ 37` removed, giving `37^3 * M ≥ 3710419656165`, hence `M ≥ 73251725`.
   - `p > 50000`: six applications of Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`)
     on `(p / 2^(j+1), p / 2^j]` (`1 ≤ j ≤ 6`) produce 6 distinct odd primes `< p` all `≥ p / 128`,
     so at least 3 divide `M`, yielding `M ≥ (p / 128)^3`, contradicting the quadratic budget.
4. This leaves only `p = 11` (`k = 2310`) and `p = 13` (`k ∈ {10010, 6006, 4290, 2730}`), in all
   five of which direct evaluation of `ader k` and `plog k` rules out `ader k = e * plog k`.
-/

namespace OMA.Proof_oeis_a373490_R2_H1_R2_H1

open scoped BigOperators
open Finset OMA.S_oeis_a373490

private def primeSet (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter Nat.Prime

private lemma primorial_eq_prod_primeSet (n : ℕ) : primorial n = ∏ q ∈ primeSet n, q := rfl

private lemma ader_eq_of_squarefree {k : ℕ} (hk : Squarefree k) :
    ader k = ∑ q ∈ k.primeFactors, k / q := by
  unfold ader
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Nat.factorization_eq_one_of_squarefree hk (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq), one_mul]

private lemma plog_eq_of_squarefree {k : ℕ} (hk : Squarefree k) :
    plog k = ∑ q ∈ k.primeFactors, ∏ r ∈ (Finset.range q).filter Nat.Prime, r := by
  unfold plog
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [Nat.factorization_eq_one_of_squarefree hk (Nat.prime_of_mem_primeFactors hq)
    (Nat.dvd_of_mem_primeFactors hq), one_mul]

private lemma M_eq_prod_sdiff {k p M : ℕ} (hk2 : 2 ≤ k) (hksf : Squarefree k)
    (htop : ∀ q ∈ k.primeFactors, q ≤ p) (hM_eq : primorial p = k * M) :
    M = ∏ q ∈ primeSet p \ k.primeFactors, q := by
  have hsub : k.primeFactors ⊆ primeSet p := by
    intro q hq
    exact mem_filter.mpr ⟨mem_range.mpr (by have := htop q hq; omega),
      Nat.prime_of_mem_primeFactors hq⟩
  have hk_prod : ∏ q ∈ k.primeFactors, q = k := Nat.prod_primeFactors_of_squarefree hksf
  have hsplit : (∏ q ∈ primeSet p \ k.primeFactors, q) * (∏ q ∈ k.primeFactors, q) =
      ∏ q ∈ primeSet p, q := Finset.prod_sdiff hsub
  rw [hk_prod, ← primorial_eq_prod_primeSet, hM_eq, mul_comm] at hsplit
  exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) hsplit.symm

private lemma prod_subset_le_M {k p M : ℕ} (hk2 : 2 ≤ k) (hksf : Squarefree k)
    (htop : ∀ q ∈ k.primeFactors, q ≤ p) (hM_eq : primorial p = k * M)
    {S : Finset ℕ} (hS : S ⊆ primeSet p) :
    (∏ q ∈ S \ k.primeFactors, q) ≤ M := by
  have hMeq := M_eq_prod_sdiff hk2 hksf htop hM_eq
  have hMpos : 0 < M := by
    have hppos : 0 < primorial p := primorial_pos p
    rw [hM_eq] at hppos
    exact Nat.pos_of_mul_pos_left hppos
  have hdvd : (∏ q ∈ S \ k.primeFactors, q) ∣ M := by
    rw [hMeq]
    exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.sdiff_subset_sdiff hS Subset.rfl)
  exact Nat.le_of_dvd hMpos hdvd

private lemma card_inter_le_three {k p : ℕ} (hk2 : 2 ≤ k) (heven : Even k)
    (hcard : k.primeFactors.card = 5) (hp_mem : p ∈ k.primeFactors) (hp11 : 11 ≤ p)
    {S : Finset ℕ} (hS_no2 : 2 ∉ S) (hS_nop : p ∉ S) :
    (S ∩ k.primeFactors).card ≤ 3 := by
  have h2_mem : 2 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, by omega⟩
  have hsub : S ∩ k.primeFactors ⊆ (k.primeFactors.erase 2).erase p := by
    intro q hq
    obtain ⟨hqS, hqk⟩ := mem_inter.mp hq
    refine mem_erase.mpr ⟨fun h => hS_nop (h ▸ hqS), ?_⟩
    exact mem_erase.mpr ⟨fun h => hS_no2 (h ▸ hqS), hqk⟩
  have hle := Finset.card_le_card hsub
  have hp_in_erase : p ∈ k.primeFactors.erase 2 := mem_erase.mpr ⟨by omega, hp_mem⟩
  rw [Finset.card_erase_of_mem hp_in_erase, Finset.card_erase_of_mem h2_mem, hcard] at hle
  exact hle

private lemma pow_le_prod_of_le {A : Finset ℕ} {c : ℕ} (hc : ∀ q ∈ A, c ≤ q) :
    c ^ A.card ≤ ∏ q ∈ A, q := by
  calc c ^ A.card = ∏ _q ∈ A, c := by simp
    _ ≤ ∏ q ∈ A, q := Finset.prod_le_prod' fun q hq => hc q hq

private lemma prod_ge_15_of_card_two_odd_primes {A : Finset ℕ}
    (hcard : 2 ≤ A.card) (hodd : ∀ q ∈ A, q.Prime ∧ 3 ≤ q) :
    15 ≤ ∏ q ∈ A, q := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  have hsub : ({a, b} : Finset ℕ) ⊆ A := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · exact ha
    · rw [mem_singleton.mp hx']; exact hb
  have hApos : 0 < ∏ q ∈ A, q :=
    Finset.prod_pos fun q hq => (hodd q hq).1.pos
  have hdvd : (∏ q ∈ ({a, b} : Finset ℕ), q) ∣ ∏ q ∈ A, q :=
    Finset.prod_dvd_prod_of_subset _ _ id hsub
  have hle : a * b ≤ ∏ q ∈ A, q := by
    have hprod : ∏ q ∈ ({a, b} : Finset ℕ), q = a * b := Finset.prod_pair hab
    rw [← hprod]
    exact Nat.le_of_dvd hApos hdvd
  have ha3 := (hodd a ha).2
  have hb3 := (hodd b hb).2
  have hap := (hodd a ha).1
  have hbp := (hodd b hb).1
  have ha4 : a ≠ 4 := fun h => absurd (h ▸ hap) (by decide)
  have hb4 : b ≠ 4 := fun h => absurd (h ▸ hbp) (by decide)
  have h15 : 15 ≤ a * b := by
    by_cases ha5 : 5 ≤ a
    · nlinarith
    · have ha_eq : a = 3 := by omega
      have hb5 : 5 ≤ b := by omega
      nlinarith
  omega

private lemma prime_dvd_mul_bound {k p M : ℕ} (hk2 : 2 ≤ k) (hksf : Squarefree k)
    (heven : Even k) (hcard : k.primeFactors.card = 5)
    (hp_mem : p ∈ k.primeFactors) (htop : ∀ q ∈ k.primeFactors, q ≤ p) (hp11 : 11 ≤ p)
    (hM_eq : primorial p = k * M)
    {S : Finset ℕ} (hS_sub : S ⊆ primeSet p) (hS_no2 : 2 ∉ S) (hS_nop : p ∉ S)
    {B : ℕ} (hB1 : 1 ≤ B) (hSB : ∀ q ∈ S, q ≤ B) :
    ∏ q ∈ S, q ≤ M * B ^ 3 := by
  have hinter_card : (S ∩ k.primeFactors).card ≤ 3 :=
    card_inter_le_three hk2 heven hcard hp_mem hp11 hS_no2 hS_nop
  have hsplit : (∏ q ∈ S \ k.primeFactors, q) * (∏ q ∈ S ∩ k.primeFactors, q) = ∏ q ∈ S, q := by
    rw [← Finset.sdiff_inter_self_left]
    exact Finset.prod_sdiff Finset.inter_subset_left
  have hleM : ∏ q ∈ S \ k.primeFactors, q ≤ M :=
    prod_subset_le_M hk2 hksf htop hM_eq hS_sub
  have hleB : ∏ q ∈ S ∩ k.primeFactors, q ≤ B ^ 3 := by
    have h1 : ∏ q ∈ S ∩ k.primeFactors, q ≤ B ^ (S ∩ k.primeFactors).card := by
      calc ∏ q ∈ S ∩ k.primeFactors, q ≤ ∏ _q ∈ S ∩ k.primeFactors, B :=
            Finset.prod_le_prod' fun q hq => hSB q (mem_inter.mp hq).1
        _ = B ^ (S ∩ k.primeFactors).card := by simp
    exact h1.trans (Nat.pow_le_pow_right hB1 hinter_card)
  calc ∏ q ∈ S, q = (∏ q ∈ S \ k.primeFactors, q) * (∏ q ∈ S ∩ k.primeFactors, q) := hsplit.symm
    _ ≤ M * B ^ 3 := Nat.mul_le_mul hleM hleB

private lemma bertrand_bound_large_p {k p M : ℕ} (hk2 : 2 ≤ k) (hksf : Squarefree k)
    (heven : Even k) (hcard : k.primeFactors.card = 5)
    (hp_mem : p ∈ k.primeFactors) (htop : ∀ q ∈ k.primeFactors, q ≤ p) (hp_big : 50000 < p)
    (hM_eq : primorial p = k * M) :
    (p / 128) ^ 3 ≤ M := by
  obtain ⟨q1, hq1p, hq1lo, hq1hi⟩ := Nat.exists_prime_lt_and_le_two_mul (p / 4) (by omega)
  obtain ⟨q2, hq2p, hq2lo, hq2hi⟩ := Nat.exists_prime_lt_and_le_two_mul (p / 8) (by omega)
  obtain ⟨q3, hq3p, hq3lo, hq3hi⟩ := Nat.exists_prime_lt_and_le_two_mul (p / 16) (by omega)
  obtain ⟨q4, hq4p, hq4lo, hq4hi⟩ := Nat.exists_prime_lt_and_le_two_mul (p / 32) (by omega)
  obtain ⟨q5, hq5p, hq5lo, hq5hi⟩ := Nat.exists_prime_lt_and_le_two_mul (p / 64) (by omega)
  obtain ⟨q6, hq6p, hq6lo, hq6hi⟩ := Nat.exists_prime_lt_and_le_two_mul (p / 128) (by omega)
  have hord : q6 < q5 ∧ q5 < q4 ∧ q4 < q3 ∧ q3 < q2 ∧ q2 < q1 ∧ q1 < p := by omega
  let S : Finset ℕ := {q1, q2, q3, q4, q5, q6}
  have hScard : S.card = 6 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_singleton]
  have hS_sub : S ⊆ primeSet p := by
    intro q hq
    simp only [S, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by assumption⟩
  have hS_no2 : 2 ∉ S := by simp only [S, mem_insert, mem_singleton]; omega
  have hS_nop : p ∉ S := by simp only [S, mem_insert, mem_singleton]; omega
  have hinter : (S ∩ k.primeFactors).card ≤ 3 :=
    card_inter_le_three hk2 heven hcard hp_mem (by omega) hS_no2 hS_nop
  have hsdiff_card : 3 ≤ (S \ k.primeFactors).card := by
    have hadd := Finset.card_sdiff_add_card_inter S k.primeFactors
    omega
  have hlow : ∀ q ∈ S \ k.primeFactors, p / 128 ≤ q := by
    intro q hq
    have hqS := (mem_sdiff.mp hq).1
    simp only [S, mem_insert, mem_singleton] at hqS
    rcases hqS with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hpow : (p / 128) ^ 3 ≤ ∏ q ∈ S \ k.primeFactors, q :=
    (Nat.pow_le_pow_right (by omega : 1 ≤ p / 128) hsdiff_card).trans (pow_le_prod_of_le hlow)
  exact hpow.trans (prod_subset_le_M hk2 hksf htop hM_eq hS_sub)

private lemma p_lt_17 {k p e M : ℕ} (hk2 : 2 ≤ k) (hksf : Squarefree k) (heven : Even k)
    (hcard : k.primeFactors.card = 5) (hp_mem : p ∈ k.primeFactors)
    (htop : ∀ q ∈ k.primeFactors, q ≤ p) (hp11 : 11 ≤ p)
    (hM_eq : primorial p = k * M) (he1 : 1 < e) (he_odd : Odd e)
    (hbudget : 2310 * (e * M) ≤ p * (70 * p + 2717)) :
    p < 17 := by
  have he3 : 3 ≤ e := by
    rcases he_odd with ⟨r, rfl⟩
    omega
  have hbud : 6930 * M ≤ p * (70 * p + 2717) := by
    have : 2310 * (3 * M) ≤ 2310 * (e * M) :=
      Nat.mul_le_mul_left 2310 (Nat.mul_le_mul_right M he3)
    omega
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  by_contra hge17
  push Not at hge17
  by_cases hbig : 50000 < p
  · have hM := bertrand_bound_large_p hk2 hksf heven hcard hp_mem htop hbig hM_eq
    set q := p / 128
    have hq_lo : 390 ≤ q := by omega
    have hp_le : p ≤ 128 * q + 127 := by omega
    have hbud_q : 6930 * q ^ 3 ≤ (128 * q + 127) * (70 * (128 * q + 127) + 2717) := by
      calc 6930 * q ^ 3 ≤ 6930 * M := Nat.mul_le_mul_left 6930 hM
        _ ≤ p * (70 * p + 2717) := hbud
        _ ≤ (128 * q + 127) * (70 * (128 * q + 127) + 2717) :=
            Nat.mul_le_mul hp_le (by omega)
    nlinarith [sq_nonneg q]
  · by_cases h41 : 41 ≤ p
    · let S : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}
      have hS_sub : S ⊆ primeSet p := by
        intro q hq
        simp only [S, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩
      have hS_no2 : 2 ∉ S := by decide
      have hS_nop : p ∉ S := by simp only [S, mem_insert, mem_singleton]; omega
      have hSB : ∀ q ∈ S, q ≤ 37 := by decide
      have hprod_le := prime_dvd_mul_bound hk2 hksf heven hcard hp_mem htop hp11 hM_eq
        hS_sub hS_no2 hS_nop (by decide : 1 ≤ 37) hSB
      have hprod_val : ∏ q ∈ S, q = 3710369067405 := by decide
      rw [hprod_val] at hprod_le
      have hM_lo : 73250727 ≤ M := by omega
      have hp_le50 : p ≤ 50000 := by omega
      have hbud_max : 6930 * 73250727 ≤ 50000 * (70 * 50000 + 2717) := by
        calc 6930 * 73250727 ≤ 6930 * M := Nat.mul_le_mul_left 6930 hM_lo
          _ ≤ p * (70 * p + 2717) := hbud
          _ ≤ 50000 * (70 * 50000 + 2717) := Nat.mul_le_mul hp_le50 (by omega)
      omega
    · by_cases h29 : 29 ≤ p
      · let S : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23}
        have hS_sub : S ⊆ primeSet p := by
          intro q hq
          simp only [S, mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact mem_filter.mpr ⟨mem_range.mpr (by omega), by decide⟩
        have hS_no2 : 2 ∉ S := by decide
        have hS_nop : p ∉ S := by simp only [S, mem_insert, mem_singleton]; omega
        have hinter := card_inter_le_three hk2 heven hcard hp_mem hp11 hS_no2 hS_nop
        have hScard : S.card = 8 := by decide
        have hsdiff : 5 ≤ (S \ k.primeFactors).card := by
          have := Finset.card_sdiff_add_card_inter S k.primeFactors; omega
        have hlow : ∀ q ∈ S \ k.primeFactors, 3 ≤ q := fun q hq => by
          have hqS := (mem_sdiff.mp hq).1
          simp only [S, mem_insert, mem_singleton] at hqS
          rcases hqS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        have hM_lo : 3 ^ 5 ≤ M :=
          ((Nat.pow_le_pow_right (by decide : 1 ≤ 3) hsdiff).trans
            (pow_le_prod_of_le hlow)).trans (prod_subset_le_M hk2 hksf htop hM_eq hS_sub)
        have hp_le40 : p ≤ 40 := by omega
        have hbud_max : 6930 * 243 ≤ 40 * (70 * 40 + 2717) := by
          calc 6930 * 243 ≤ 6930 * M := Nat.mul_le_mul_left 6930 hM_lo
            _ ≤ p * (70 * p + 2717) := hbud
            _ ≤ 40 * (70 * 40 + 2717) := Nat.mul_le_mul hp_le40 (by omega)
        omega
      · have hp_cases : p = 17 ∨ p = 19 ∨ p = 23 := by
          interval_cases p
          · left; rfl
          · exact absurd hp_prime (by decide)
          · right; left; rfl
          · exact absurd hp_prime (by decide)
          · exact absurd hp_prime (by decide)
          · exact absurd hp_prime (by decide)
          · right; right; rfl
          · exact absurd hp_prime (by decide)
          · exact absurd hp_prime (by decide)
          · exact absurd hp_prime (by decide)
          · exact absurd hp_prime (by decide)
          · exact absurd hp_prime (by decide)
        rcases hp_cases with rfl | rfl | rfl
        · let S : Finset ℕ := {3, 5, 7, 11, 13}
          have hS_sub : S ⊆ primeSet 17 := by decide
          have hS_no2 : 2 ∉ S := by decide
          have hS_nop : 17 ∉ S := by decide
          have hinter := card_inter_le_three hk2 heven hcard hp_mem hp11 hS_no2 hS_nop
          have hScard : S.card = 5 := by decide
          have hsdiff : 2 ≤ (S \ k.primeFactors).card := by
            have := Finset.card_sdiff_add_card_inter S k.primeFactors; omega
          have hodd : ∀ q ∈ S \ k.primeFactors, q.Prime ∧ 3 ≤ q := fun q hq => by
            have hqS := (mem_sdiff.mp hq).1
            simp only [S, mem_insert, mem_singleton] at hqS
            rcases hqS with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by omega⟩
          have hM_lo : 15 ≤ M :=
            (prod_ge_15_of_card_two_odd_primes hsdiff hodd).trans
              (prod_subset_le_M hk2 hksf htop hM_eq hS_sub)
          omega
        · let S : Finset ℕ := {3, 5, 7, 11, 13, 17}
          have hS_sub : S ⊆ primeSet 19 := by decide
          have hS_no2 : 2 ∉ S := by decide
          have hS_nop : 19 ∉ S := by decide
          have hinter := card_inter_le_three hk2 heven hcard hp_mem hp11 hS_no2 hS_nop
          have hScard : S.card = 6 := by decide
          have hsdiff : 3 ≤ (S \ k.primeFactors).card := by
            have := Finset.card_sdiff_add_card_inter S k.primeFactors; omega
          have hlow : ∀ q ∈ S \ k.primeFactors, 3 ≤ q := fun q hq => by
            have hqS := (mem_sdiff.mp hq).1
            simp only [S, mem_insert, mem_singleton] at hqS
            rcases hqS with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hM_lo : 3 ^ 3 ≤ M :=
            ((Nat.pow_le_pow_right (by decide : 1 ≤ 3) hsdiff).trans
              (pow_le_prod_of_le hlow)).trans (prod_subset_le_M hk2 hksf htop hM_eq hS_sub)
          omega
        · let S : Finset ℕ := {3, 5, 7, 11, 13, 17, 19}
          have hS_sub : S ⊆ primeSet 23 := by decide
          have hS_no2 : 2 ∉ S := by decide
          have hS_nop : 23 ∉ S := by decide
          have hinter := card_inter_le_three hk2 heven hcard hp_mem hp11 hS_no2 hS_nop
          have hScard : S.card = 7 := by decide
          have hsdiff : 4 ≤ (S \ k.primeFactors).card := by
            have := Finset.card_sdiff_add_card_inter S k.primeFactors; omega
          have hlow : ∀ q ∈ S \ k.primeFactors, 3 ≤ q := fun q hq => by
            have hqS := (mem_sdiff.mp hq).1
            simp only [S, mem_insert, mem_singleton] at hqS
            rcases hqS with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hM_lo : 3 ^ 4 ≤ M :=
            ((Nat.pow_le_pow_right (by decide : 1 ≤ 3) hsdiff).trans
              (pow_le_prod_of_le hlow)).trans (prod_subset_le_M hk2 hksf htop hM_eq hS_sub)
          omega

private lemma eval_case {k e : ℕ} (hksf : Squarefree k)
    {S : Finset ℕ} (hpf : k.primeFactors = S)
    {a b : ℕ} (ha : ∑ q ∈ S, k / q = a)
    (hb : ∑ q ∈ S, ∏ r ∈ (Finset.range q).filter Nat.Prime, r = b)
    (hndvd : ¬ b ∣ a) :
    ader k ≠ e * plog k := by
  intro heq
  rw [ader_eq_of_squarefree hksf, plog_eq_of_squarefree hksf, hpf, ha, hb] at heq
  exact hndvd ⟨e, by rw [mul_comm]; exact heq⟩

end OMA.Proof_oeis_a373490_R2_H1_R2_H1

open Finset OMA.S_oeis_a373490 OMA.Proof_oeis_a373490_R2_H1_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a373490_R2_H1_R2.H1 := by
  intro k p e M hk2 hksf heven hcard hp_mem htop hp11 hM_eq _hM_odd he1 he_odd
    _hcop_e _hcop_p _hcop_a hbudget
  have hp_lt : p < 17 :=
    p_lt_17 hk2 hksf heven hcard hp_mem htop hp11 hM_eq he1 he_odd hbudget
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_cases : p = 11 ∨ p = 13 := by
    interval_cases p
    · left; rfl
    · exact absurd hp_prime (by decide)
    · right; rfl
    · exact absurd hp_prime (by decide)
    · exact absurd hp_prime (by decide)
    · exact absurd hp_prime (by decide)
  have hsub : k.primeFactors ⊆ primeSet p := fun q hq =>
    mem_filter.mpr ⟨mem_range.mpr (by have := htop q hq; omega),
      Nat.prime_of_mem_primeFactors hq⟩
  have h2_mem : 2 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, by omega⟩
  rcases hp_cases with rfl | rfl
  · have hP11 : primeSet 11 = {2, 3, 5, 7, 11} := by decide
    have hpf : k.primeFactors = {2, 3, 5, 7, 11} := by
      apply Finset.eq_of_subset_of_card_le (hP11 ▸ hsub)
      rw [hcard]; decide
    have hk_eq : k = 2310 := by
      have h1 := Nat.prod_primeFactors_of_squarefree hksf
      rw [hpf] at h1
      simpa using h1.symm
    subst hk_eq
    exact eval_case hksf hpf (a := 2927) (b := 249) (by decide) (by decide) (by decide)
  · have hP13 : primeSet 13 = {2, 3, 5, 7, 11, 13} := by decide
    have hsub13 : k.primeFactors ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := hP13 ▸ hsub
    have hsdiff_card : (({2, 3, 5, 7, 11, 13} : Finset ℕ) \ k.primeFactors).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card hsub13
      have h2 : ({2, 3, 5, 7, 11, 13} : Finset ℕ).card = 6 := by decide
      omega
    obtain ⟨m, hm_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hm_in : m ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) \ k.primeFactors := by
      rw [hm_eq]; exact mem_singleton_self m
    obtain ⟨hm_P, hm_notk⟩ := mem_sdiff.mp hm_in
    have hpf_erase : k.primeFactors = ({2, 3, 5, 7, 11, 13} : Finset ℕ).erase m := by
      ext q
      simp only [mem_erase]
      constructor
      · intro hq
        exact ⟨fun h => hm_notk (h ▸ hq), hsub13 hq⟩
      · rintro ⟨hqm, hqP⟩
        by_contra hqnot
        have h1 : q ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ) \ k.primeFactors :=
          mem_sdiff.mpr ⟨hqP, hqnot⟩
        rw [hm_eq, mem_singleton] at h1
        exact hqm h1
    simp only [mem_insert, mem_singleton] at hm_P
    rcases hm_P with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h2_mem hm_notk
    · have hpf : k.primeFactors = {2, 5, 7, 11, 13} := by rw [hpf_erase]; decide
      have hk_eq : k = 10010 := by
        have h1 := Nat.prod_primeFactors_of_squarefree hksf; rw [hpf] at h1; simpa using h1.symm
      subst hk_eq
      exact eval_case hksf hpf (a := 10117) (b := 2557) (by decide) (by decide) (by decide)
    · have hpf : k.primeFactors = {2, 3, 7, 11, 13} := by rw [hpf_erase]; decide
      have hk_eq : k = 6006 := by
        have h1 := Nat.prod_primeFactors_of_squarefree hksf; rw [hpf] at h1; simpa using h1.symm
      subst hk_eq
      exact eval_case hksf hpf (a := 6871) (b := 2553) (by decide) (by decide) (by decide)
    · have hpf : k.primeFactors = {2, 3, 5, 11, 13} := by rw [hpf_erase]; decide
      have hk_eq : k = 4290 := by
        have h1 := Nat.prod_primeFactors_of_squarefree hksf; rw [hpf] at h1; simpa using h1.symm
      subst hk_eq
      exact eval_case hksf hpf (a := 5153) (b := 2529) (by decide) (by decide) (by decide)
    · have hpf : k.primeFactors = {2, 3, 5, 7, 13} := by rw [hpf_erase]; decide
      have hk_eq : k = 2730 := by
        have h1 := Nat.prod_primeFactors_of_squarefree hksf; rw [hpf] at h1; simpa using h1.symm
      subst hk_eq
      exact eval_case hksf hpf (a := 3421) (b := 2349) (by decide) (by decide) (by decide)
    · exact absurd hp_mem hm_notk
