import OMAReductions.R_oeis_a373490_R2

/-!
Reduction `oeis-a373490.R2.H1.R2` of step `oeis-a373490.R2.H1` (the even squarefree branch
with odd `e >= 3`).
Credit: @sbkoth.

Eliminates unconditionally all even squarefree `k` with `k.primeFactors.card <= 4`:
1. `omega(k) = 1` (`k = 2`): `ader 2 = 1 != e * 1`.
2. `omega(k) = 2` (`k = 2 * p`): `p = 3` fails directly; `p >= 5` uses Bertrand `p <= (p-1)#`.
3. `omega(k) = 3` (`k = 2 * a * p`): `k = 30` fails directly; `p >= 7` satisfies `ader k < k`,
   forcing `p# < p^3`, ruled out for all primes `p >= 11` by Bertrand induction and at `p = 7`.
4. `omega(k) = 4` (`k = 2 * a * b * p`): `2 * ader k < 3 * k`, forcing `2 * M < p` and
   `p# < p^4`, ruled out for all primes `p >= 13` by Bertrand induction and finitely at `p in {7, 11}`.

Also proves the sharpened global primorial budget (with `p# = k * M`, `Odd M`, `k.Coprime (ader k)`):
  `2310 * (e * M) <= p * (70 * p + 2717)`.

Splits the remainder (`5 <= omega(k)`) into:
- `H1`: `k.primeFactors.card = 5` (`p >= 11`),
- `H2`: `6 <= k.primeFactors.card` (`p >= 13`).
-/

namespace OMA.R_oeis_a373490_R2_H1_R2

open scoped BigOperators
open Finset OMA.S_oeis_a373490

section Helpers

private lemma ader_sf {k : ℕ} (hk : Squarefree k) :
    ader k = ∑ p ∈ k.primeFactors, k / p := by
  unfold ader
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hk (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp), one_mul]

private lemma plog_sf {k : ℕ} (hk : Squarefree k) :
    plog k = ∑ p ∈ k.primeFactors, ∏ q ∈ (Finset.range p).filter Nat.Prime, q := by
  unfold plog
  apply Finset.sum_congr rfl
  intro p hp
  rw [Nat.factorization_eq_one_of_squarefree hk (Nat.prime_of_mem_primeFactors hp)
    (Nat.dvd_of_mem_primeFactors hp), one_mul]

private lemma coprime_ader_sf {k : ℕ} (hk : Squarefree k) : k.Coprime (ader k) := by
  apply Nat.coprime_of_dvd
  intro p hp hpk hpa
  have hmem : p ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpk, hk.ne_zero⟩
  have hmod : ader k ≡ k / p [MOD p] := by
    rw [ader_sf hk]
    apply Nat.sum_modEq_single (a := p)
    · intro h; exact (h hmem).elim
    · intro q hq hqp
      apply Nat.modEq_zero_iff_dvd.mpr
      have hqk := Nat.dvd_of_mem_primeFactors hq
      have hqpCop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq) hp).mpr hqp
      exact (Nat.dvd_div_iff_mul_dvd hqk).mpr (hqpCop.mul_dvd_of_dvd_of_dvd hqk hpk)
  have hdiv : p ∣ k / p :=
    Nat.modEq_zero_iff_dvd.mp (hmod.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpa))
  exact Nat.squarefree_iff_prime_squarefree.mp hk p hp
    ((Nat.dvd_div_iff_mul_dvd hpk).mp hdiv)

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
  rw [primorial, Finset.prod_filter, Finset.prod_range_succ,
    if_pos hp, ← Finset.prod_filter, prevPrim_eq_primorial_pred hp, mul_comm]

private lemma primorial_dvd_of_max {k p : ℕ} (hk : Squarefree k)
    (htop : ∀ q ∈ k.primeFactors, q ≤ p) :
    k ∣ primorial p := by
  have hprod : k = ∏ q ∈ k.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hk).symm
  rw [hprod, primorial]
  apply Finset.prod_dvd_prod_of_subset
  intro q hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := htop q hq; omega),
    Nat.prime_of_mem_primeFactors hq⟩

private lemma prevPrim_ge_self {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ≤ primorial (p - 1) := by
  have hp_cases : p = 5 ∨ p = 7 ∨ 11 ≤ p := by
    by_contra h; push Not at h
    have : p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact absurd hp (by decide)
  rcases hp_cases with rfl | rfl | h11
  · decide
  · decide
  · obtain ⟨q, hqp, hmlt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 2) (by omega)
    have hq_dvd : q ∣ primorial (p - 1) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp⟩)
    have h2_dvd : 2 ∣ primorial (p - 1) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩)
    have h2q_dvd : 2 * q ∣ primorial (p - 1) :=
      ((Nat.coprime_primes Nat.prime_two hqp).mpr (by omega : 2 ≠ q)).mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd
    have hle : 2 * q ≤ primorial (p - 1) := Nat.le_of_dvd (primorial_pos _) h2q_dvd
    omega

private lemma pow3_le_primorial {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p) :
    p ^ 3 ≤ primorial p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hlt : p < 23
    · have hcases : p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
        interval_cases p
        · left; rfl
        · exact absurd hp (by decide)
        · right; left; rfl
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · right; right; left; rfl
        · exact absurd hp (by decide)
        · right; right; right; rfl
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    · obtain ⟨q, hqp, hmlt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 2) (by omega)
      have hq_ih : q ^ 3 ≤ primorial q := ih q (by omega) hqp (by omega)
      have hq_mono : primorial q ≤ primorial (p - 1) := by
        apply Nat.le_of_dvd (primorial_pos _)
        apply Finset.prod_dvd_prod_of_subset
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
        exact ⟨by omega, hr.2⟩
      calc p ^ 3 ≤ (2 * q) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 8 * q ^ 3 := by ring
        _ ≤ p * primorial q := Nat.mul_le_mul (by omega) hq_ih
        _ ≤ p * primorial (p - 1) := Nat.mul_le_mul_left p hq_mono
        _ = primorial p := (primorial_prime_eq hp).symm

private lemma pow4_le_primorial {p : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) :
    p ^ 4 ≤ primorial p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hlt : p < 29
    · have hcases : p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 := by
        interval_cases p
        · left; rfl
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · right; left; rfl
        · exact absurd hp (by decide)
        · right; right; left; rfl
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · right; right; right; rfl
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    · obtain ⟨q, hqp, hmlt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 2) (by omega)
      have hq13 : 13 ≤ q := by
        by_contra h
        have : q = 14 := by omega
        exact absurd (this ▸ hqp) (by decide)
      have hq_ih : q ^ 4 ≤ primorial q := ih q (by omega) hqp hq13
      have hq_mono : primorial q ≤ primorial (p - 1) := by
        apply Nat.le_of_dvd (primorial_pos _)
        apply Finset.prod_dvd_prod_of_subset
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
        exact ⟨by omega, hr.2⟩
      calc p ^ 4 ≤ (2 * q) ^ 4 := Nat.pow_le_pow_left (by omega) 4
        _ = 16 * q ^ 4 := by ring
        _ ≤ p * primorial q := Nat.mul_le_mul (by omega) hq_ih
        _ ≤ p * primorial (p - 1) := Nat.mul_le_mul_left p hq_mono
        _ = primorial p := (primorial_prime_eq hp).symm

private lemma card_ne_one {k e : ℕ} (hk : Squarefree k) (heven : Even k) (he : 1 < e)
    (heq : ader k = e * plog k) : k.primeFactors.card ≠ 1 := by
  intro hcard
  have h2m : 2 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, hk.ne_zero⟩
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  have h2p : 2 = p := Finset.mem_singleton.mp (hp ▸ h2m)
  subst h2p
  have hk2 : k = 2 := by rw [← Nat.prod_primeFactors_of_squarefree hk, hp, Finset.prod_singleton]
  subst hk2
  have h1 : ader 2 = 1 := by rw [ader_sf hk, hp]; decide
  have h2 : plog 2 = 1 := by rw [plog_sf hk, hp]; decide
  rw [h1, h2] at heq; omega

private lemma card_ne_two {k e : ℕ} (hk : Squarefree k) (heven : Even k) (he : 1 < e)
    (hodd_e : Odd e) (heq : ader k = e * plog k) : k.primeFactors.card ≠ 2 := by
  intro hcard
  have h2m : 2 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, hk.ne_zero⟩
  have hcard_er : (k.primeFactors.erase 2).card = 1 := by
    rw [Finset.card_erase_of_mem h2m, hcard]
  obtain ⟨p, hp_er⟩ := Finset.card_eq_one.mp hcard_er
  have hp_mem : p ∈ k.primeFactors := (Finset.mem_erase.mp (hp_er ▸ Finset.mem_singleton_self p)).2
  have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp (hp_er ▸ Finset.mem_singleton_self p)).1
  have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
  have hp3 : 3 ≤ p := by have := hp_pr.two_le; omega
  have hset : k.primeFactors = {2, p} := by
    rw [← Finset.insert_erase h2m, hp_er]
  have hk_eq : k = 2 * p := by
    rw [← Nat.prod_primeFactors_of_squarefree hk, hset, Finset.prod_pair hp_ne2.symm]
  have hader : ader k = p + 2 := by
    rw [ader_sf hk, hset, Finset.sum_pair hp_ne2.symm, hk_eq]
    rw [Nat.mul_div_cancel_left p (by decide), Nat.mul_div_cancel 2 hp_pr.pos]
  have hplog : plog k = 1 + primorial (p - 1) := by
    rw [plog_sf hk, hset, Finset.sum_pair hp_ne2.symm,
      prevPrim_eq_primorial_pred Nat.prime_two, prevPrim_eq_primorial_pred hp_pr]
    have h1 : primorial (2 - 1) = 1 := by decide
    rw [h1]
  have he3 : 3 ≤ e := by obtain ⟨m, hm⟩ := hodd_e; omega
  by_cases hp5 : 5 ≤ p
  · have hpp := prevPrim_ge_self hp_pr hp5
    have : 3 * (1 + p) ≤ e * plog k := by
      rw [hplog]; exact Nat.mul_le_mul he3 (Nat.add_le_add_left hpp 1)
    omega
  · have hp_eq3 : p = 3 := by
      have : p ≠ 4 := fun h => absurd (h ▸ hp_pr) (by decide)
      omega
    subst hp_eq3
    rw [hader, hplog] at heq
    have : primorial 2 = 2 := by decide
    rw [this] at heq; omega

private lemma card_ne_three {k e : ℕ} (hk : Squarefree k) (heven : Even k) (he : 1 < e)
    (hodd_e : Odd e) (heq : ader k = e * plog k) : k.primeFactors.card ≠ 3 := by
  intro hcard
  have he3 : 3 ≤ e := by obtain ⟨m, hm⟩ := hodd_e; omega
  have h2m : 2 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, hk.ne_zero⟩
  let R := k.primeFactors.erase 2
  have hR_card : R.card = 2 := by rw [Finset.card_erase_of_mem h2m, hcard]
  obtain ⟨a, p, hap_ne, hR_eq⟩ := Finset.card_eq_two.mp hR_card
  have ha_m : a ∈ R := hR_eq ▸ by simp
  have hp_m : p ∈ R := hR_eq ▸ by simp
  wlog hlt : a < p generalizing a p
  · exact this p a hap_ne.symm (by rw [Finset.pair_comm]; exact hR_eq) hp_m ha_m (by omega)
  have ha_ne2 : a ≠ 2 := (Finset.mem_erase.mp ha_m).1
  have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp_m).1
  have ha_pf : a ∈ k.primeFactors := (Finset.mem_erase.mp ha_m).2
  have hp_pf : p ∈ k.primeFactors := (Finset.mem_erase.mp hp_m).2
  have ha_pr := Nat.prime_of_mem_primeFactors ha_pf
  have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
  have ha3 : 3 ≤ a := by have := ha_pr.two_le; omega
  have hp5 : 5 ≤ p := by have : p ≠ 4 := fun h => absurd (h ▸ hp_pr) (by decide); omega
  have hset : k.primeFactors = {2, a, p} := by
    rw [← Finset.insert_erase h2m, show k.primeFactors.erase 2 = R from rfl, hR_eq]
  have hk_eq : k = 2 * a * p := by
    rw [← Nat.prod_primeFactors_of_squarefree hk, hset,
      Finset.prod_insert (by simp [ha_ne2.symm, hp_ne2.symm]), Finset.prod_pair hap_ne]; ring
  have hader : ader k = a * p + 2 * p + 2 * a := by
    rw [ader_sf hk, hset,
      Finset.sum_insert (by simp [ha_ne2.symm, hp_ne2.symm]), Finset.sum_pair hap_ne, hk_eq]
    have h1 : 2 * a * p / 2 = a * p := by rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    have h2 : 2 * a * p / a = 2 * p := by
      have : 2 * a * p = a * (2 * p) := by ring
      rw [this, Nat.mul_div_cancel_left _ ha_pr.pos]
    have h3 : 2 * a * p / p = 2 * a := Nat.mul_div_cancel _ hp_pr.pos
    omega
  by_cases hp_eq5 : p = 5
  · subst hp_eq5
    have ha_eq3 : a = 3 := by
      have : a ≠ 4 := fun h => absurd (h ▸ ha_pr) (by decide)
      omega
    subst ha_eq3
    have hpl : plog k = 9 := by
      rw [plog_sf hk, hset]; decide
    rw [hader, hpl] at heq; omega
  · have hp7 : 7 ≤ p := by
      have : p ≠ 6 := fun h => absurd (h ▸ hp_pr) (by decide)
      omega
    have had_lt : ader k < k := by
      rw [hader, hk_eq]
      have ha_cases : a = 3 ∨ 5 ≤ a := by
        by_contra h
        have : a = 4 := by omega
        exact absurd (this ▸ ha_pr) (by decide)
      rcases ha_cases with rfl | ha5
      · nlinarith
      · nlinarith
    have htop : ∀ q ∈ k.primeFactors, q ≤ p := by
      intro q hq; rw [hset] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      omega
    obtain ⟨M, hM⟩ := primorial_dvd_of_max hk htop
    have hM_pos : 0 < M := by
      by_contra h; have : M = 0 := by omega
      rw [this, mul_zero] at hM; exact (primorial_pos p).ne' hM
    have hlog_ge : primorial p ≤ p * plog k := by
      have hterm : primorial (p - 1) ≤ plog k := by
        rw [plog_sf hk]
        calc primorial (p - 1)
            = ∏ q ∈ (Finset.range p).filter Nat.Prime, q := (prevPrim_eq_primorial_pred hp_pr).symm
          _ ≤ ∑ q ∈ k.primeFactors, ∏ r ∈ (Finset.range q).filter Nat.Prime, r :=
              Finset.single_le_sum (f := fun q => ∏ r ∈ (Finset.range q).filter Nat.Prime, r)
                (fun _ _ => Nat.zero_le _) hp_pf
      rw [primorial_prime_eq hp_pr]; exact Nat.mul_le_mul_left p hterm
    have heM_lt_p : e * M < p := by
      have : (e * M) * primorial p < p * primorial p := by
        calc (e * M) * primorial p
            ≤ (e * M) * (p * plog k) := Nat.mul_le_mul_left _ hlog_ge
          _ = p * (M * (e * plog k)) := by ring
          _ = p * (M * ader k) := by rw [heq]
          _ < p * (M * k) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left had_lt hM_pos) hp_pr.pos
          _ = p * primorial p := by rw [hM]; ring
      exact Nat.lt_of_mul_lt_mul_right this
    have h3M_lt_p : 3 * M < p := lt_of_le_of_lt (Nat.mul_le_mul_right M he3) heM_lt_p
    by_cases hp11 : 11 ≤ p
    · have hpow := pow3_le_primorial hp_pr hp11
      have hk_le : k ≤ 2 * p ^ 2 := by rw [hk_eq]; nlinarith
      have : 3 * primorial p < 2 * p ^ 3 := by
        calc 3 * primorial p = 3 * (k * M) := by rw [hM]
          _ ≤ 3 * ((2 * p ^ 2) * M) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right M hk_le)
          _ = 2 * p ^ 2 * (3 * M) := by ring
          _ < 2 * p ^ 2 * p := Nat.mul_lt_mul_of_pos_left h3M_lt_p (by positivity)
          _ = 2 * p ^ 3 := by ring
      omega
    · have hp_eq7 : p = 7 := by
        have h8 : p ≠ 8 := fun h => absurd (h ▸ hp_pr) (by decide)
        have h9 : p ≠ 9 := fun h => absurd (h ▸ hp_pr) (by decide)
        have h10 : p ≠ 10 := fun h => absurd (h ▸ hp_pr) (by decide)
        omega
      subst hp_eq7
      have ha_cases : a = 3 ∨ a = 5 := by
        have h4 : a ≠ 4 := fun h => absurd (h ▸ ha_pr) (by decide)
        have h6 : a ≠ 6 := fun h => absurd (h ▸ ha_pr) (by decide)
        omega
      have hp7_val : primorial 7 = 210 := by decide
      rw [hp7_val, hk_eq] at hM
      rcases ha_cases with rfl | rfl <;> omega

private lemma card_ne_four {k e : ℕ} (hk : Squarefree k) (heven : Even k) (he : 1 < e)
    (hodd_e : Odd e) (heq : ader k = e * plog k) : k.primeFactors.card ≠ 4 := by
  intro hcard
  have he3 : 3 ≤ e := by obtain ⟨m, hm⟩ := hodd_e; omega
  have h2m : 2 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, hk.ne_zero⟩
  let R := k.primeFactors.erase 2
  have hR_card : R.card = 3 := by rw [Finset.card_erase_of_mem h2m, hcard]
  let l := R.sort (· ≤ ·)
  have hlen : l.length = 3 := by simp [l, hR_card]
  have hnd : l.Nodup := R.sort_nodup _
  have hsorted : l.Pairwise (· ≤ ·) := R.pairwise_sort _
  match hl : l with
  | [a, b, p] =>
    have hlt_l : a < b ∧ b < p := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq, List.nodup_cons, List.nodup_nil, and_true] at hsorted hnd
      omega
    have hR_eq : R = {a, b, p} := by
      ext x; rw [← Finset.mem_sort (· ≤ ·)]; change x ∈ l ↔ _; rw [hl]; simp
    have ha_m : a ∈ R := hR_eq ▸ by simp
    have hb_m : b ∈ R := hR_eq ▸ by simp
    have hp_m : p ∈ R := hR_eq ▸ by simp
    have ha_ne2 : a ≠ 2 := (Finset.mem_erase.mp ha_m).1
    have hb_ne2 : b ≠ 2 := (Finset.mem_erase.mp hb_m).1
    have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp_m).1
    have ha_pf : a ∈ k.primeFactors := (Finset.mem_erase.mp ha_m).2
    have hb_pf : b ∈ k.primeFactors := (Finset.mem_erase.mp hb_m).2
    have hp_pf : p ∈ k.primeFactors := (Finset.mem_erase.mp hp_m).2
    have ha_pr := Nat.prime_of_mem_primeFactors ha_pf
    have hb_pr := Nat.prime_of_mem_primeFactors hb_pf
    have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
    have ha3 : 3 ≤ a := by have := ha_pr.two_le; omega
    have hb5 : 5 ≤ b := by have : b ≠ 4 := fun h => absurd (h ▸ hb_pr) (by decide); omega
    have hp7 : 7 ≤ p := by have : p ≠ 6 := fun h => absurd (h ▸ hp_pr) (by decide); omega
    have hset : k.primeFactors = {2, a, b, p} := by
      rw [← Finset.insert_erase h2m, show k.primeFactors.erase 2 = R from rfl, hR_eq]
    have hab : a ≠ b := by omega
    have hap : a ≠ p := by omega
    have hbp : b ≠ p := by omega
    have hk_eq : k = 2 * a * b * p := by
      rw [← Nat.prod_primeFactors_of_squarefree hk, hset,
        Finset.prod_insert (by simp [ha_ne2.symm, hb_ne2.symm, hp_ne2.symm]),
        Finset.prod_insert (by simp [hab, hap]),
        Finset.prod_pair hbp]; ring
    have h2ad_lt : 2 * ader k < 3 * k := by
      have hsum : ader k = k / 2 + k / a + k / b + k / p := by
        rw [ader_sf hk, hset,
          Finset.sum_insert (by simp [ha_ne2.symm, hb_ne2.symm, hp_ne2.symm]),
          Finset.sum_insert (by simp [hab, hap]),
          Finset.sum_pair hbp]; ring
      have h1 : 2 * (k / 2) = k := Nat.mul_div_cancel' (even_iff_two_dvd.mp heven)
      have h2 : 3 * (k / a) ≤ k := (Nat.mul_le_mul_right _ ha3).trans_eq (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors ha_pf))
      have h3 : 5 * (k / b) ≤ k := (Nat.mul_le_mul_right _ hb5).trans_eq (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hb_pf))
      have h4 : 7 * (k / p) ≤ k := (Nat.mul_le_mul_right _ hp7).trans_eq (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp_pf))
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk.ne_zero
      omega
    have htop : ∀ q ∈ k.primeFactors, q ≤ p := by
      intro q hq; rw [hset] at hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      omega
    obtain ⟨M, hM⟩ := primorial_dvd_of_max hk htop
    have hM_pos : 0 < M := by
      by_contra h; have : M = 0 := by omega
      rw [this, mul_zero] at hM; exact (primorial_pos p).ne' hM
    have hlog_ge : primorial p ≤ p * plog k := by
      have hterm : primorial (p - 1) ≤ plog k := by
        rw [plog_sf hk]
        calc primorial (p - 1)
            = ∏ q ∈ (Finset.range p).filter Nat.Prime, q := (prevPrim_eq_primorial_pred hp_pr).symm
          _ ≤ ∑ q ∈ k.primeFactors, ∏ r ∈ (Finset.range q).filter Nat.Prime, r :=
              Finset.single_le_sum (f := fun q => ∏ r ∈ (Finset.range q).filter Nat.Prime, r)
                (fun _ _ => Nat.zero_le _) hp_pf
      rw [primorial_prime_eq hp_pr]; exact Nat.mul_le_mul_left p hterm
    have h2eM_lt : 2 * (e * M) < 3 * p := by
      have : (2 * (e * M)) * primorial p < (3 * p) * primorial p := by
        calc (2 * (e * M)) * primorial p
            ≤ (2 * (e * M)) * (p * plog k) := Nat.mul_le_mul_left _ hlog_ge
          _ = p * (M * (2 * (e * plog k))) := by ring
          _ = p * (M * (2 * ader k)) := by rw [heq]
          _ < p * (M * (3 * k)) := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left h2ad_lt hM_pos) hp_pr.pos
          _ = (3 * p) * (k * M) := by ring
          _ = (3 * p) * primorial p := by rw [hM]
      exact Nat.lt_of_mul_lt_mul_right this
    have h2M_lt_p : 2 * M < p := by nlinarith
    by_cases hp13 : 13 ≤ p
    · have hpow := pow4_le_primorial hp_pr hp13
      have hk_le : k ≤ 2 * p ^ 3 := by rw [hk_eq]; have : a * b ≤ p * p := Nat.mul_le_mul (by omega) (by omega); nlinarith
      have : primorial p < p ^ 4 := by
        calc primorial p = k * M := hM
          _ ≤ (2 * p ^ 3) * M := Nat.mul_le_mul_right M hk_le
          _ = p ^ 3 * (2 * M) := by ring
          _ < p ^ 3 * p := Nat.mul_lt_mul_of_pos_left h2M_lt_p (by positivity)
          _ = p ^ 4 := by ring
      omega
    · have hp_cases : p = 7 ∨ p = 11 := by
        have h8 : p ≠ 8 := fun h => absurd (h ▸ hp_pr) (by decide)
        have h9 : p ≠ 9 := fun h => absurd (h ▸ hp_pr) (by decide)
        have h10 : p ≠ 10 := fun h => absurd (h ▸ hp_pr) (by decide)
        have h12 : p ≠ 12 := fun h => absurd (h ▸ hp_pr) (by decide)
        omega
      rcases hp_cases with rfl | rfl
      · have hab_eq : a = 3 ∧ b = 5 := by
          have h4 : a ≠ 4 := fun h => absurd (h ▸ ha_pr) (by decide)
          have h4b : b ≠ 4 := fun h => absurd (h ▸ hb_pr) (by decide)
          have h6b : b ≠ 6 := fun h => absurd (h ▸ hb_pr) (by decide)
          omega
        rcases hab_eq with ⟨rfl, rfl⟩
        have h1 : ader k = 247 := by rw [ader_sf hk, hset, hk_eq]; decide
        have h2 : plog k = 39 := by rw [plog_sf hk, hset]; decide
        rw [h1, h2] at heq; omega
      · have hab_cases : (a = 3 ∧ b = 5) ∨ (a = 3 ∧ b = 7) ∨ (a = 5 ∧ b = 7) := by
          have ha4 : a ≠ 4 := fun h => absurd (h ▸ ha_pr) (by decide)
          have ha6 : a ≠ 6 := fun h => absurd (h ▸ ha_pr) (by decide)
          have ha8 : a ≠ 8 := fun h => absurd (h ▸ ha_pr) (by decide)
          have ha9 : a ≠ 9 := fun h => absurd (h ▸ ha_pr) (by decide)
          have hb6 : b ≠ 6 := fun h => absurd (h ▸ hb_pr) (by decide)
          have hb8 : b ≠ 8 := fun h => absurd (h ▸ hb_pr) (by decide)
          have hb9 : b ≠ 9 := fun h => absurd (h ▸ hb_pr) (by decide)
          have hb10 : b ≠ 10 := fun h => absurd (h ▸ hb_pr) (by decide)
          omega
        have hp11_val : primorial 11 = 2310 := by decide
        rw [hp11_val, hk_eq] at hM
        rcases hab_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have : M = 11 := by omega
          omega
        · have h1 : ader k = 493 := by rw [ader_sf hk, hset, hk_eq]; decide
          have h2 : plog k = 243 := by rw [plog_sf hk, hset]; decide
          rw [h1, h2] at heq; omega
        · have h1 : ader k = 719 := by rw [ader_sf hk, hset, hk_eq]; decide
          have h2 : plog k = 247 := by rw [plog_sf hk, hset]; decide
          rw [h1, h2] at heq; omega
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | _ :: _ :: _ :: _ :: _ => simp at hlen

private lemma sharp_budget_even {k p e M : ℕ} (hk : Squarefree k) (heven : Even k)
    (hp_mem : p ∈ k.primeFactors) (htop : ∀ q ∈ k.primeFactors, q ≤ p)
    (hM : primorial p = k * M) (heq : ader k = e * plog k) :
    2310 * (e * M) ≤ p * (70 * p + 2717) := by
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have h2m : 2 ∈ k.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp heven, hk.ne_zero⟩
  let S5 := k.primeFactors.filter (5 ≤ ·)
  have hS5_card : 3 * S5.card ≤ p + 6 := by
    let f : ℕ → ℕ × ℕ := fun q => (q / 6, q % 6)
    have hmap : S5.image f ⊆ (Finset.range (p / 6 + 1)) ×ˢ ({1, 5} : Finset ℕ) := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hqm, hq5⟩ := Finset.mem_filter.mp hq
      have hqp := Nat.prime_of_mem_primeFactors hqm
      have hqle : q ≤ p := htop q hqm
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega), ?_⟩
      have h2 : q % 2 ≠ 0 := fun h => by
        have := (Nat.dvd_prime hqp).mp (Nat.dvd_of_mod_eq_zero h); rcases this with h | h <;> omega
      have h3 : q % 3 ≠ 0 := fun h => by
        have := (Nat.dvd_prime hqp).mp (Nat.dvd_of_mod_eq_zero h); rcases this with h | h <;> omega
      simp only [f, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hinj : Set.InjOn f S5 := by
      intro a _ b _ hab
      have h1 : a / 6 = b / 6 := congrArg Prod.fst hab
      have h2 : a % 6 = b % 6 := congrArg Prod.snd hab
      omega
    have hle : S5.card ≤ 2 * (p / 6 + 1) := by
      calc S5.card = (S5.image f).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((Finset.range (p / 6 + 1)) ×ˢ ({1, 5} : Finset ℕ)).card := Finset.card_le_card hmap
        _ = 2 * (p / 6 + 1) := by simp [mul_comm]
    omega
  have hcard_le : 3 * k.primeFactors.card ≤ p + 12 := by
    have hsub : k.primeFactors ⊆ {2, 3} ∪ S5 := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hq2 := hqp.two_le
      by_cases h5 : 5 ≤ q
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h5⟩)
      · have hcases : q = 2 ∨ q = 3 := by
          interval_cases q
          · left; rfl
          · right; rfl
          · exact absurd hqp (by decide)
        exact Finset.mem_union_left _ (by simp [hcases])
    have : k.primeFactors.card ≤ 2 + S5.card := by
      calc k.primeFactors.card ≤ ({2, 3} ∪ S5).card := Finset.card_le_card hsub
        _ ≤ ({2, 3} : Finset ℕ).card + S5.card := Finset.card_union_le _ _
        _ = 2 + S5.card := by simp
    omega
  have had_term : ∀ q ∈ k.primeFactors,
      2310 * (k / q) ≤ 210 * k + (if q = 2 then 945 * k else 0) +
        (if q = 3 then 560 * k else 0) + (if q = 5 then 252 * k else 0) +
        (if q = 7 then 120 * k else 0) := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    by_cases h2 : q = 2
    · subst h2; have := Nat.mul_div_cancel' hqd; simp; omega
    · by_cases h3 : q = 3
      · subst h3; have := Nat.mul_div_cancel' hqd; simp; omega
      · by_cases h5 : q = 5
        · subst h5; have := Nat.mul_div_cancel' hqd; simp; omega
        · by_cases h7 : q = 7
          · subst h7; have := Nat.mul_div_cancel' hqd; simp; omega
          · have h11 : 11 ≤ q := by
              by_contra hlt
              have hq2 := hqp.two_le
              have hcases : q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
              rcases hcases with rfl | rfl | rfl | rfl | rfl <;> exact absurd hqp (by decide)
            have : 11 * (k / q) ≤ k := (Nat.mul_le_mul_right _ h11).trans_eq (Nat.mul_div_cancel' hqd)
            simp [h2, h3, h5, h7]; omega
  have hsum_le : 2310 * ader k ≤ (210 * k.primeFactors.card + 1877) * k := by
    rw [ader_sf hk, Finset.mul_sum]
    calc ∑ q ∈ k.primeFactors, 2310 * (k / q)
        ≤ ∑ q ∈ k.primeFactors,
            (210 * k + (if q = 2 then 945 * k else 0) +
              (if q = 3 then 560 * k else 0) + (if q = 5 then 252 * k else 0) +
              (if q = 7 then 120 * k else 0)) := Finset.sum_le_sum had_term
      _ = k.primeFactors.card * (210 * k) +
          (∑ q ∈ k.primeFactors, if q = 2 then 945 * k else 0) +
          (∑ q ∈ k.primeFactors, if q = 3 then 560 * k else 0) +
          (∑ q ∈ k.primeFactors, if q = 5 then 252 * k else 0) +
          (∑ q ∈ k.primeFactors, if q = 7 then 120 * k else 0) := by
            simp [Finset.sum_add_distrib]
      _ ≤ k.primeFactors.card * (210 * k) + 945 * k + 560 * k + 252 * k + 120 * k := by
            have hb : ∀ (a c : ℕ), (∑ q ∈ k.primeFactors, if q = a then c else 0) ≤ c := by
              intro a c; simp only [Finset.sum_ite_eq']; split_ifs <;> omega
            have := hb 2 (945 * k); have := hb 3 (560 * k)
            have := hb 5 (252 * k); have := hb 7 (120 * k); omega
      _ = (210 * k.primeFactors.card + 1877) * k := by ring
  have h3_sum : 2310 * ader k ≤ (70 * p + 2717) * k := by
    have : 210 * k.primeFactors.card + 1877 ≤ 70 * p + 2717 := by omega
    exact hsum_le.trans (Nat.mul_le_mul_right k this)
  have hlog_ge : primorial p ≤ p * plog k := by
    have hterm : primorial (p - 1) ≤ plog k := by
      rw [plog_sf hk]
      calc primorial (p - 1)
          = ∏ q ∈ (Finset.range p).filter Nat.Prime, q := (prevPrim_eq_primorial_pred hp_pr).symm
        _ ≤ ∑ q ∈ k.primeFactors, ∏ r ∈ (Finset.range q).filter Nat.Prime, r :=
            Finset.single_le_sum (f := fun q => ∏ r ∈ (Finset.range q).filter Nat.Prime, r)
              (fun _ _ => Nat.zero_le _) hp_mem
    rw [primorial_prime_eq hp_pr]; exact Nat.mul_le_mul_left p hterm
  apply Nat.le_of_mul_le_mul_right _ (primorial_pos p)
  calc 2310 * (e * M) * primorial p
      ≤ 2310 * (e * M) * (p * plog k) := Nat.mul_le_mul_left _ hlog_ge
    _ = p * (M * (2310 * (e * plog k))) := by ring
    _ = p * (M * (2310 * ader k)) := by rw [heq]
    _ ≤ p * (M * ((70 * p + 2717) * k)) := Nat.mul_le_mul_left p (Nat.mul_le_mul_left M h3_sum)
    _ = p * (70 * p + 2717) * (k * M) := by ring
    _ = p * (70 * p + 2717) * primorial p := by rw [hM]

end Helpers

/-- Remaining 5-prime even squarefree case (`p >= 11`, `Odd e >= 3`, `Odd M`)
with `k.Coprime (ader k)` and sharpened budget `2310 * (e * M) ≤ p * (70 * p + 2717)`. -/
def H1 : Prop :=
  ∀ k p e M : ℕ, 2 ≤ k → Squarefree k → Even k → k.primeFactors.card = 5 →
    p ∈ k.primeFactors → (∀ q ∈ k.primeFactors, q ≤ p) → 11 ≤ p →
    primorial p = k * M → Odd M → 1 < e → Odd e →
    k.Coprime e → k.Coprime (plog k) → k.Coprime (ader k) →
    2310 * (e * M) ≤ p * (70 * p + 2717) →
    ader k ≠ e * plog k

/-- Remaining even squarefree case with `6 <= k.primeFactors.card` (`p >= 13`, `Odd e >= 3`,
`Odd M`), `k.Coprime (ader k)`, and sharpened budget `2310 * (e * M) ≤ p * (70 * p + 2717)`. -/
def H2 : Prop :=
  ∀ k p e M : ℕ, 2 ≤ k → Squarefree k → Even k → 6 ≤ k.primeFactors.card →
    p ∈ k.primeFactors → (∀ q ∈ k.primeFactors, q ≤ p) → 13 ≤ p →
    primorial p = k * M → Odd M → 1 < e → Odd e →
    k.Coprime e → k.Coprime (plog k) → k.Coprime (ader k) →
    2310 * (e * M) ≤ p * (70 * p + 2717) →
    ader k ≠ e * plog k

theorem main : H1 → H2 → OMA.R_oeis_a373490_R2.H1 := by
  intro h1 h2 k hk2 hksf heven e he hodd_e hcop_e hcop_p heq
  have hne : k.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega : 1 < k)
  have hc0 : k.primeFactors.card ≠ 0 := (Finset.card_pos.mpr hne).ne'
  have hc1 : k.primeFactors.card ≠ 1 := card_ne_one hksf heven he heq
  have hc2 : k.primeFactors.card ≠ 2 := card_ne_two hksf heven he hodd_e heq
  have hc3 : k.primeFactors.card ≠ 3 := card_ne_three hksf heven he hodd_e heq
  have hc4 : k.primeFactors.card ≠ 4 := card_ne_four hksf heven he hodd_e heq
  have hc5 : 5 ≤ k.primeFactors.card := by omega
  generalize hp_def : k.primeFactors.max' hne = p
  have hp_mem : p ∈ k.primeFactors := hp_def ▸ Finset.max'_mem _ _
  have htop : ∀ q ∈ k.primeFactors, q ≤ p := fun q hq => hp_def ▸ Finset.le_max' _ q hq
  obtain ⟨M, hM⟩ := primorial_dvd_of_max hksf htop
  have hM_odd : Odd M := by
    refine Nat.not_even_iff_odd.mp fun hM_ev => ?_
    have h4p : 4 ∣ primorial p := by
      rw [hM]; exact mul_dvd_mul (even_iff_two_dvd.mp heven) (even_iff_two_dvd.mp hM_ev)
    have hsf_p : Squarefree (primorial p) := by
      rw [primorial]
      have hnd : ∀ s : Finset ℕ, (∀ q ∈ s, q.Prime) → Squarefree (∏ q ∈ s, q) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | @insert q t hqt ih =>
          intro hpr
          rw [Finset.prod_insert hqt]
          have hqp : q.Prime := hpr q (Finset.mem_insert_self q t)
          have hcop : q.Coprime (∏ r ∈ t, r) :=
            Nat.Coprime.prod_right fun r hr =>
              (Nat.coprime_primes hqp (hpr r (Finset.mem_insert_of_mem hr))).mpr (fun h => hqt (h ▸ hr))
          exact (Nat.squarefree_mul hcop).mpr ⟨hqp.squarefree, ih fun r hr => hpr r (Finset.mem_insert_of_mem hr)⟩
      exact hnd _ fun q hq => (Finset.mem_filter.mp hq).2
    exact Nat.squarefree_iff_prime_squarefree.mp hsf_p 2 Nat.prime_two (by simpa using h4p)
  have hcop_a : k.Coprime (ader k) := coprime_ader_sf hksf
  have hbud := sharp_budget_even hksf heven hp_mem htop hM heq
  have hsub_all : k.primeFactors ⊆ (Finset.range (p + 1)).filter Nat.Prime := fun q hq =>
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := htop q hq; omega),
      Nat.prime_of_mem_primeFactors hq⟩
  by_cases h5 : k.primeFactors.card = 5
  · have hp11 : 11 ≤ p := by
      by_contra hlt
      have : (Finset.range (p + 1)).filter Nat.Prime ⊆ (Finset.range 11).filter Nat.Prime := by
        intro q hq; simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢; exact ⟨by omega, hq.2⟩
      have := (Finset.card_le_card hsub_all).trans ((Finset.card_le_card this).trans (by decide : ((Finset.range 11).filter Nat.Prime).card ≤ 4))
      omega
    exact h1 k p e M hk2 hksf heven h5 hp_mem htop hp11 hM hM_odd he hodd_e hcop_e hcop_p hcop_a hbud heq
  · have h6 : 6 ≤ k.primeFactors.card := by omega
    have hp13 : 13 ≤ p := by
      by_contra hlt
      have : (Finset.range (p + 1)).filter Nat.Prime ⊆ (Finset.range 13).filter Nat.Prime := by
        intro q hq; simp only [Finset.mem_filter, Finset.mem_range] at hq ⊢; exact ⟨by omega, hq.2⟩
      have := (Finset.card_le_card hsub_all).trans ((Finset.card_le_card this).trans (by decide : ((Finset.range 13).filter Nat.Prime).card ≤ 5))
      omega
    exact h2 k p e M hk2 hksf heven h6 hp_mem htop hp13 hM hM_odd he hodd_e hcop_e hcop_p hcop_a hbud heq

end OMA.R_oeis_a373490_R2_H1_R2
