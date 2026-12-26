import OMAReductions.R_oeis_a373490_R2

/-!
Reduction `oeis-a373490.R2.H2.R2` of step `oeis-a373490.R2.H2`.
Credit: @sbkoth.

Eliminates unconditionally:
1. All odd squarefree semiprimes (`k.primeFactors.card = 2`): `plog(qp) = q^- + p^- >= 2 + p`,
   so `e * plog(qp) >= 2 * (2 + p) > p + q = ader(qp)` for all `e >= 2`.
2. All 4-prime odd squarefree numbers (`k.primeFactors.card = 4`):
   - `ader k < k` (since `1/3 + 1/5 + 1/7 + 1/11 = 886/1155 < 1`), forcing `2 * M <= e * M < p`
     where `M = p# / k`, hence `2 * p# < p^5`.
   - Bertrand induction gives `p^5 <= p#` for all primes `p >= 19`.
   - Finite checks rule out `p in {11, 13, 17}` (at `p = 13`, only `k = 5005, M = 6, e = 2`
     survives the budget, and `ader 5005 = 2556 != 2 * 2556`).

Also proves a ~10x sharper global primorial budget than `R2.H2.R1`'s `3 * (e * M) <= p^2`:
  `1155 * (e * M) <= p * (35 * p + 781)`
using `|{q in k.primeFactors : q >= 5}| <= 2 * (p / 6 + 1)` and `q >= 11` outside `{3, 5, 7}`.

Splits the remaining `6 <= k.primeFactors.card` into:
- `H1`: `k.primeFactors.card = 6` (`p >= 17`),
- `H2`: `8 <= k.primeFactors.card` (`p >= 23`), carrying `k.Coprime (ader k)`, `Even M`,
  `k.Coprime M`, and `1155 * (e * M) <= p * (35 * p + 781)`.
-/

namespace OMA.R_oeis_a373490_R2_H2_R2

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
  have hpos : 0 < p := hp.pos
  rw [primorial, show p + 1 = p + 1 from rfl, Finset.prod_filter, Finset.prod_range_succ,
    if_pos hp, ← Finset.prod_filter, prevPrim_eq_primorial_pred hp, mul_comm]

private lemma primorial_eq_mul_of_max {k p : ℕ} (hk : Squarefree k)
    (htop : ∀ q ∈ k.primeFactors, q ≤ p) :
    k ∣ primorial p := by
  have hprod : k = ∏ q ∈ k.primeFactors, q := by
    have := Nat.prod_primeFactors_of_squarefree hk
    exact this.symm
  rw [hprod, primorial]
  apply Finset.prod_dvd_prod_of_subset
  intro q hq
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := htop q hq; omega),
    Nat.prime_of_mem_primeFactors hq⟩

private lemma prevPrim_ge_self {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    p ≤ primorial (p - 1) := by
  have hp_cases : p = 5 ∨ p = 7 ∨ 11 ≤ p := by
    by_contra h
    push Not at h
    have : p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact absurd hp (by decide)
  rcases hp_cases with rfl | rfl | h11
  · decide
  · decide
  · have hm : 5 ≤ (p - 1) / 2 := by omega
    obtain ⟨q, hqp, hmlt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul ((p - 1) / 2) (by omega)
    have hq_le : q ≤ p - 1 := by omega
    have hq_dvd : q ∣ primorial (p - 1) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hqp⟩)
    have h2_dvd : 2 ∣ primorial (p - 1) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩)
    have hq_ne2 : q ≠ 2 := by omega
    have h2q_dvd : 2 * q ∣ primorial (p - 1) :=
      ((Nat.coprime_primes Nat.prime_two hqp).mpr hq_ne2.symm).mul_dvd_of_dvd_of_dvd h2_dvd hq_dvd
    have hle : 2 * q ≤ primorial (p - 1) := Nat.le_of_dvd (primorial_pos _) h2q_dvd
    omega

private lemma pow5_le_primorial {p : ℕ} (hp : p.Prime) (hp19 : 19 ≤ p) :
    p ^ 5 ≤ primorial p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases hlt : p < 37
    · have hcases : p = 19 ∨ p = 23 ∨ p = 29 ∨ p = 31 := by
        interval_cases p
        · left; rfl
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · right; left; rfl
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · right; right; left; rfl
        · exact absurd hp (by decide)
        · right; right; right; rfl
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
      rcases hcases with rfl | rfl | rfl | rfl <;> decide
    · have h37 : 37 ≤ p := by omega
      let m := (p - 1) / 2
      have hm18 : 18 ≤ m := by omega
      obtain ⟨q, hqp, hmlt, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
      have hq19 : 19 ≤ q := by omega
      have hqlt : q < p := by omega
      have hq_ih : q ^ 5 ≤ primorial q := ih q hqlt hqp hq19
      have hq_mono : primorial q ≤ primorial (p - 1) := by
        apply Nat.le_of_dvd (primorial_pos _)
        apply Finset.prod_dvd_prod_of_subset
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
        exact ⟨by omega, hr.2⟩
      have hp_le_2q : p ≤ 2 * q := by omega
      calc p ^ 5 ≤ (2 * q) ^ 5 := Nat.pow_le_pow_left hp_le_2q 5
        _ = 32 * q ^ 5 := by ring
        _ ≤ p * primorial q := Nat.mul_le_mul (by omega) hq_ih
        _ ≤ p * primorial (p - 1) := Nat.mul_le_mul_left p hq_mono
        _ = primorial p := (primorial_prime_eq hp).symm

private lemma card_ne_two {k e : ℕ} (hk : Squarefree k) (hodd : Odd k) (he : 1 < e)
    (heq : ader k = e * plog k) : k.primeFactors.card ≠ 2 := by
  intro hcard
  obtain ⟨q, p, hqp_ne, hpf⟩ := Finset.card_eq_two.mp hcard
  have hmem_q : q ∈ k.primeFactors := by rw [hpf]; simp
  have hmem_p : p ∈ k.primeFactors := by rw [hpf]; simp
  have hqpr := Nat.prime_of_mem_primeFactors hmem_q
  have hppr := Nat.prime_of_mem_primeFactors hmem_p
  wlog hlt : q < p generalizing q p
  · exact this p q hqp_ne.symm (by rw [Finset.pair_comm]; exact hpf) hmem_p hmem_q hppr hqpr
      (by omega)
  have hq3 : 3 ≤ q := by
    have h2 := hqpr.two_le
    have hne : q ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hmem_q)
    omega
  have hp5 : 5 ≤ p := by have h4 : p ≠ 4 := fun h => absurd (h ▸ hppr) (by decide); omega
  have hk_eq : k = q * p := by
    rw [← Nat.prod_primeFactors_of_squarefree hk, hpf, Finset.prod_pair hqp_ne]
  have hader : ader k = p + q := by
    rw [ader_sf hk, hpf, Finset.sum_pair hqp_ne, hk_eq]
    rw [Nat.mul_div_cancel_left p hqpr.pos, Nat.mul_div_cancel q hppr.pos]
  have hplog : plog k = primorial (q - 1) + primorial (p - 1) := by
    rw [plog_sf hk, hpf, Finset.sum_pair hqp_ne,
      prevPrim_eq_primorial_pred hqpr, prevPrim_eq_primorial_pred hppr]
  have hqprev : 2 ≤ primorial (q - 1) :=
    Nat.le_of_dvd (primorial_pos _)
      (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩))
  have hpprev : p ≤ primorial (p - 1) := prevPrim_ge_self hppr hp5
  have : 2 * (2 + p) ≤ e * plog k := by
    rw [hplog]
    exact Nat.mul_le_mul (by omega) (Nat.add_le_add hqprev hpprev)
  omega

private lemma ader_lt_of_card_four {k : ℕ} (hk : Squarefree k) (hodd : Odd k)
    (hcard : k.primeFactors.card = 4) : ader k < k := by
  have hk_pos : 0 < k := Nat.pos_of_ne_zero hk.ne_zero
  let l := k.primeFactors.sort (· ≤ ·)
  have hlen : l.length = 4 := by simp [l, hcard]
  have hnd : l.Nodup := k.primeFactors.sort_nodup _
  have hsorted : l.Pairwise (· ≤ ·) := k.primeFactors.pairwise_sort _
  match hl : l with
  | [a, b, c, d] =>
    have hmem : ∀ x ∈ ([a, b, c, d] : List ℕ), x ∈ k.primeFactors := by
      intro x hx; exact (Finset.mem_sort _).mp (hl ▸ hx)
    have hlt_list : a < b ∧ b < c ∧ c < d := by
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
    have hset : k.primeFactors = {a, b, c, d} := by
      ext x
      rw [← Finset.mem_sort (· ≤ ·)]
      change x ∈ l ↔ _
      rw [hl]
      simp
    have hsub : ∀ x ∈ ({a, b, c, d} : Finset ℕ), x ∣ k := fun x hx =>
      Nat.dvd_of_mem_primeFactors (hset.symm ▸ hx)
    have hdiv_le : ∀ x y : ℕ, 0 < y → y ≤ x → k / x ≤ k / y := fun x y hy hyx =>
      Nat.div_le_div_left hyx hy
    have hab : a ≠ b := by omega
    have hac : a ≠ c := by omega
    have had : a ≠ d := by omega
    have hbc : b ≠ c := by omega
    have hbd : b ≠ d := by omega
    have hcd : c ≠ d := by omega
    have hsum : ader k = k / a + k / b + k / c + k / d := by
      rw [ader_sf hk, hset,
        Finset.sum_insert (by simp [hab, hac, had]),
        Finset.sum_insert (by simp [hbc, hbd]),
        Finset.sum_insert (by simp [hcd]),
        Finset.sum_singleton]
      ring
    have h1 : 3 * (k / a) ≤ k := (Nat.mul_le_mul_right _ ha3).trans_eq (Nat.mul_div_cancel' (hsub a (by simp)))
    have h2 : 5 * (k / b) ≤ k := (Nat.mul_le_mul_right _ hb5).trans_eq (Nat.mul_div_cancel' (hsub b (by simp)))
    have h3 : 7 * (k / c) ≤ k := (Nat.mul_le_mul_right _ hc7).trans_eq (Nat.mul_div_cancel' (hsub c (by simp)))
    have h4 : 11 * (k / d) ≤ k := (Nat.mul_le_mul_right _ hd11).trans_eq (Nat.mul_div_cancel' (hsub d (by simp)))
    omega
  | [] => simp at hlen
  | [_] => simp at hlen
  | [_, _] => simp at hlen
  | [_, _, _] => simp at hlen
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen

private lemma card_ne_four {k e : ℕ} (hk : Squarefree k) (hodd : Odd k) (he : 1 < e)
    (heq : ader k = e * plog k) : k.primeFactors.card ≠ 4 := by
  intro hcard
  have hne : k.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  generalize hp_def : k.primeFactors.max' hne = p
  have hp_mem : p ∈ k.primeFactors := hp_def ▸ Finset.max'_mem _ _
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have htop : ∀ q ∈ k.primeFactors, q ≤ p := fun q hq => hp_def ▸ Finset.le_max' _ q hq
  have hdvd : k ∣ primorial p := primorial_eq_mul_of_max hk htop
  obtain ⟨M, hM⟩ := hdvd
  have hM_even : 2 ∣ M := by
    have h2p : 2 ∣ primorial p :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hp_pr.two_le; omega), Nat.prime_two⟩)
    rw [hM] at h2p
    exact (Nat.prime_two.dvd_mul.mp h2p).resolve_left hodd.not_two_dvd_nat
  have hM_pos : 0 < M := by
    by_contra h
    have : M = 0 := by omega
    rw [this, mul_zero] at hM
    exact (primorial_pos p).ne' hM
  have hM2 : 2 ≤ M := Nat.le_of_dvd hM_pos hM_even
  have hlog_ge : primorial p ≤ p * plog k := by
    have hterm : primorial (p - 1) ≤ plog k := by
      rw [plog_sf hk]
      calc primorial (p - 1)
          = ∏ q ∈ (Finset.range p).filter Nat.Prime, q := (prevPrim_eq_primorial_pred hp_pr).symm
        _ ≤ ∑ q ∈ k.primeFactors, ∏ r ∈ (Finset.range q).filter Nat.Prime, r :=
            Finset.single_le_sum (f := fun q => ∏ r ∈ (Finset.range q).filter Nat.Prime, r) (fun _ _ => Nat.zero_le _) hp_mem
    rw [primorial_prime_eq hp_pr]
    exact Nat.mul_le_mul_left p hterm
  have had_lt : ader k < k := ader_lt_of_card_four hk hodd hcard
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
  have hk_le_p4 : k ≤ p ^ 4 := by
    rw [← Nat.prod_primeFactors_of_squarefree hk]
    calc ∏ q ∈ k.primeFactors, q
        ≤ ∏ _q ∈ k.primeFactors, p := Finset.prod_le_prod' fun q hq => htop q hq
      _ = p ^ k.primeFactors.card := by simp
      _ = p ^ 4 := by rw [hcard]
  have hp_lt_19 : p < 19 := by
    by_contra h19
    push Not at h19
    have hpow := pow5_le_primorial hp_pr h19
    have : primorial p < p ^ 5 := by
      calc primorial p = k * M := hM
        _ ≤ p ^ 4 * M := Nat.mul_le_mul_right M hk_le_p4
        _ < p ^ 4 * p := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos hp_pr.pos)
        _ = p ^ 5 := by ring
    omega
  have hp11 : 11 ≤ p := by
    have hsub : k.primeFactors ⊆ ({3, 5, 7} : Finset ℕ) ∪ (k.primeFactors.filter (11 ≤ ·)) := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hq3 : 3 ≤ q := by
        have hne : q ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hq)
        have := hqp.two_le; omega
      by_cases h11 : 11 ≤ q
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h11⟩)
      · apply Finset.mem_union_left
        have hcases : q = 3 ∨ q = 5 ∨ q = 7 := by
          interval_cases q
          · left; rfl
          · exact absurd hqp (by decide)
          · right; left; rfl
          · exact absurd hqp (by decide)
          · right; right; rfl
          · exact absurd hqp (by decide)
          · exact absurd hqp (by decide)
          · exact absurd hqp (by decide)
        simp [hcases]
    have hne11 : (k.primeFactors.filter (11 ≤ ·)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.union_empty] at hsub
      have := Finset.card_le_card hsub
      have h3 : ({3, 5, 7} : Finset ℕ).card = 3 := by decide
      omega
    obtain ⟨q, hq⟩ := hne11
    have := (Finset.mem_filter.mp hq).2
    have := htop q (Finset.mem_filter.mp hq).1
    omega
  have hpcases : p = 11 ∨ p = 13 ∨ p = 17 := by
    interval_cases p
    · left; rfl
    · exact absurd hp_pr (by decide)
    · right; left; rfl
    · exact absurd hp_pr (by decide)
    · exact absurd hp_pr (by decide)
    · exact absurd hp_pr (by decide)
    · right; right; rfl
    · exact absurd hp_pr (by decide)
  have hsub_all : k.primeFactors ⊆ ((Finset.range (p + 1)).filter Nat.Prime).erase 2 := by
    intro q hq
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.prime_of_mem_primeFactors hq⟩⟩
    · exact fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hq)
    · have := htop q hq; omega
  rcases hpcases with hp11_eq | hp13_eq | hp17_eq
  · subst hp11_eq
    have heq_set : k.primeFactors = {3, 5, 7, 11} := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hq; exact (by decide : ((Finset.range 12).filter Nat.Prime).erase 2 = {3, 5, 7, 11}) ▸ hsub_all hq
      · rw [hcard]; decide
    have hk1155 : k = 1155 := by
      rw [← Nat.prod_primeFactors_of_squarefree hk, heq_set]; decide
    subst hk1155
    have h1 : ader 1155 = 886 := by
      rw [ader_sf hk, heq_set]; decide
    have h2 : plog 1155 = 248 := by
      rw [plog_sf hk, heq_set]
      decide
    rw [h1, h2] at heq; omega
  · subst hp13_eq
    let S := ((Finset.range 14).filter Nat.Prime).erase 2
    have hS : S = {3, 5, 7, 11, 13} := by decide
    have hdiff_card : (S \ k.primeFactors).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub_all, hcard]; decide
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hdiff_card
    have hr_in : r ∈ ({3, 5, 7, 11, 13} : Finset ℕ) := by
      have : r ∈ S := (Finset.mem_sdiff.mp (hr ▸ Finset.mem_singleton_self r)).1
      exact hS ▸ this
    have hk_eq_div : k * r = 15015 := by
      have hprod : k * r = ∏ q ∈ S, q := by
        rw [← Nat.prod_primeFactors_of_squarefree hk]
        have hu : k.primeFactors ∪ (S \ k.primeFactors) = S := Finset.union_sdiff_of_subset hsub_all
        rw [← hu, Finset.prod_union Finset.disjoint_sdiff, hr, Finset.prod_singleton]
      rw [hprod, hS]; decide
    have hM_eq : M = 2 * r := by
      have hp13 : primorial 13 = 30030 := by decide
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk.ne_zero
      rw [hp13] at hM; nlinarith
    have hr_eq3 : r = 3 := by
      have h3 : r ≤ 3 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr_in
      omega
    subst hr_eq3
    have hk5005 : k = 5005 := by omega
    have heq_set : k.primeFactors = {5, 7, 11, 13} := by
      have : k.primeFactors = S \ {3} := by
        ext q
        have h := Finset.ext_iff.mp hr q
        simp only [Finset.mem_sdiff, Finset.mem_singleton] at h ⊢
        constructor
        · intro hq; exact ⟨hsub_all hq, fun h3 => (h.mpr h3).2 hq⟩
        · intro ⟨hqS, hq3⟩
          by_contra hnq
          exact hq3 (h.mp ⟨hqS, hnq⟩)
      rw [this, hS]; decide
    have h1 : ader k = 2556 := by
      rw [ader_sf hk, heq_set, hk5005]; decide
    have h2 : plog k = 2556 := by
      rw [plog_sf hk, heq_set]
      have h5 : (∏ q ∈ (Finset.range 5).filter Nat.Prime, q) = 6 := by decide
      have h7 : (∏ q ∈ (Finset.range 7).filter Nat.Prime, q) = 30 := by decide
      have h11 : (∏ q ∈ (Finset.range 11).filter Nat.Prime, q) = 210 := by decide
      have h13 : (∏ q ∈ (Finset.range 13).filter Nat.Prime, q) = 2310 := by decide
      simp [h5, h7, h11, h13]
    rw [h1, h2] at heq; omega
  · subst hp17_eq
    let S := ((Finset.range 18).filter Nat.Prime).erase 2
    have hS : S = {3, 5, 7, 11, 13, 17} := by decide
    have hdiff_card : (S \ k.primeFactors).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub_all, hcard]; decide
    obtain ⟨r1, r2, hr_ne, hr_eq⟩ := Finset.card_eq_two.mp hdiff_card
    have hprod_all : k * (r1 * r2) = 255255 := by
      have hprod : k * (r1 * r2) = ∏ q ∈ S, q := by
        rw [← Nat.prod_primeFactors_of_squarefree hk]
        have hu : k.primeFactors ∪ (S \ k.primeFactors) = S := Finset.union_sdiff_of_subset hsub_all
        rw [← hu, Finset.prod_union Finset.disjoint_sdiff, hr_eq, Finset.prod_pair hr_ne]
      rw [hprod, hS]; decide
    have hM_eq : M = 2 * (r1 * r2) := by
      have hp17 : primorial 17 = 510510 := by decide
      have hk_pos : 0 < k := Nat.pos_of_ne_zero hk.ne_zero
      rw [hp17] at hM; nlinarith
    have hr1_in : r1 ∈ ({3, 5, 7, 11, 13, 17} : Finset ℕ) :=
      hS ▸ (Finset.mem_sdiff.mp (hr_eq ▸ (by simp : r1 ∈ ({r1, r2} : Finset ℕ)))).1
    have hr2_in : r2 ∈ ({3, 5, 7, 11, 13, 17} : Finset ℕ) :=
      hS ▸ (Finset.mem_sdiff.mp (hr_eq ▸ (by simp : r2 ∈ ({r1, r2} : Finset ℕ)))).1
    have hr_prod_ge : 15 ≤ r1 * r2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr1_in hr2_in
      rcases hr1_in with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hr2_in with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hr_ne | omega
    omega

private lemma sharp_budget {k p e M : ℕ} (hk : Squarefree k) (hodd : Odd k)
    (hp_mem : p ∈ k.primeFactors) (htop : ∀ q ∈ k.primeFactors, q ≤ p)
    (hM : primorial p = k * M) (heq : ader k = e * plog k) :
    1155 * (e * M) ≤ p * (35 * p + 781) := by
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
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
  have hcard_le : 3 * k.primeFactors.card ≤ p + 9 := by
    have hsub : k.primeFactors ⊆ {3} ∪ S5 := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hq3 : 3 ≤ q := by
        have hne : q ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hq)
        have := hqp.two_le; omega
      by_cases h5 : 5 ≤ q
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h5⟩)
      · have : q = 3 := by
          interval_cases q
          · rfl
          · exact absurd hqp (by decide)
        exact Finset.mem_union_left _ (by simp [this])
    have : k.primeFactors.card ≤ 1 + S5.card := by
      calc k.primeFactors.card ≤ ({3} ∪ S5).card := Finset.card_le_card hsub
        _ ≤ ({3} : Finset ℕ).card + S5.card := Finset.card_union_le _ _
        _ = 1 + S5.card := by simp
    omega
  have had_term : ∀ q ∈ k.primeFactors,
      1155 * (k / q) ≤ 105 * k + (if q = 3 then 280 * k else 0) +
        (if q = 5 then 126 * k else 0) + (if q = 7 then 60 * k else 0) := by
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hq3 : 3 ≤ q := by
      have hne : q ≠ 2 := fun h => hodd.not_two_dvd_nat (h ▸ hqd)
      have := hqp.two_le; omega
    by_cases h3 : q = 3
    · subst h3
      have : 3 * (k / 3) = k := Nat.mul_div_cancel' hqd
      simp; omega
    · by_cases h5 : q = 5
      · subst h5
        have : 5 * (k / 5) = k := Nat.mul_div_cancel' hqd
        simp; omega
      · by_cases h7 : q = 7
        · subst h7
          have : 7 * (k / 7) = k := Nat.mul_div_cancel' hqd
          simp; omega
        · have h11 : 11 ≤ q := by
            by_contra hlt
            have hcases : q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 9 ∨ q = 10 := by omega
            rcases hcases with rfl | rfl | rfl | rfl | rfl <;> exact absurd hqp (by decide)
          have : 11 * (k / q) ≤ k := (Nat.mul_le_mul_right _ h11).trans_eq (Nat.mul_div_cancel' hqd)
          simp [h3, h5, h7]; omega
  have hsum_le : 1155 * ader k ≤ (105 * k.primeFactors.card + 466) * k := by
    rw [ader_sf hk, Finset.mul_sum]
    calc ∑ q ∈ k.primeFactors, 1155 * (k / q)
        ≤ ∑ q ∈ k.primeFactors,
            (105 * k + (if q = 3 then 280 * k else 0) +
              (if q = 5 then 126 * k else 0) + (if q = 7 then 60 * k else 0)) :=
          Finset.sum_le_sum had_term
      _ = k.primeFactors.card * (105 * k) +
          (∑ q ∈ k.primeFactors, if q = 3 then 280 * k else 0) +
          (∑ q ∈ k.primeFactors, if q = 5 then 126 * k else 0) +
          (∑ q ∈ k.primeFactors, if q = 7 then 60 * k else 0) := by
            simp [Finset.sum_add_distrib]
      _ ≤ k.primeFactors.card * (105 * k) + 280 * k + 126 * k + 60 * k := by
            have hb : ∀ (a c : ℕ), (∑ q ∈ k.primeFactors, if q = a then c else 0) ≤ c := by
              intro a c; simp only [Finset.sum_ite_eq']; split_ifs <;> omega
            have := hb 3 (280 * k); have := hb 5 (126 * k); have := hb 7 (60 * k); omega
      _ = (105 * k.primeFactors.card + 466) * k := by ring
  have h3_sum : 1155 * ader k ≤ (35 * p + 781) * k := by
    have : 105 * k.primeFactors.card + 466 ≤ 35 * p + 781 := by omega
    exact hsum_le.trans (Nat.mul_le_mul_right k this)
  have hlog_ge : primorial p ≤ p * plog k := by
    have hterm : primorial (p - 1) ≤ plog k := by
      rw [plog_sf hk]
      calc primorial (p - 1)
          = ∏ q ∈ (Finset.range p).filter Nat.Prime, q := (prevPrim_eq_primorial_pred hp_pr).symm
        _ ≤ ∑ q ∈ k.primeFactors, ∏ r ∈ (Finset.range q).filter Nat.Prime, r :=
            Finset.single_le_sum (f := fun q => ∏ r ∈ (Finset.range q).filter Nat.Prime, r) (fun _ _ => Nat.zero_le _) hp_mem
    rw [primorial_prime_eq hp_pr]
    exact Nat.mul_le_mul_left p hterm
  apply Nat.le_of_mul_le_mul_right _ (primorial_pos p)
  calc 1155 * (e * M) * primorial p
      ≤ 1155 * (e * M) * (p * plog k) := Nat.mul_le_mul_left _ hlog_ge
    _ = p * (M * (1155 * (e * plog k))) := by ring
    _ = p * (M * (1155 * ader k)) := by rw [heq]
    _ ≤ p * (M * ((35 * p + 781) * k)) := Nat.mul_le_mul_left p (Nat.mul_le_mul_left M h3_sum)
    _ = p * (35 * p + 781) * (k * M) := by ring
    _ = p * (35 * p + 781) * primorial p := by rw [hM]

end Helpers

/-- Remaining 6-prime odd squarefree case with `k.Coprime (ader k)` and the sharpened
primorial budget `1155 * (e * M) ≤ p * (35 * p + 781)`. -/
def H1 : Prop :=
  ∀ k p e M : ℕ, 2 ≤ k → Squarefree k → Odd k → k.primeFactors.card = 6 →
    p ∈ k.primeFactors → (∀ q ∈ k.primeFactors, q ≤ p) → 17 ≤ p →
    primorial p = k * M → 2 ∣ M → 1 < e →
    k.Coprime e → k.Coprime (plog k) → k.Coprime (ader k) →
    1155 * (e * M) ≤ p * (35 * p + 781) →
    ader k ≠ e * plog k

/-- Remaining odd squarefree case with at least 8 (even) prime factors, `k.Coprime (ader k)`,
and the sharpened primorial budget `1155 * (e * M) ≤ p * (35 * p + 781)`. -/
def H2 : Prop :=
  ∀ k p e M : ℕ, 2 ≤ k → Squarefree k → Odd k →
    Even k.primeFactors.card → 8 ≤ k.primeFactors.card →
    p ∈ k.primeFactors → (∀ q ∈ k.primeFactors, q ≤ p) → 19 ≤ p →
    primorial p = k * M → 2 ∣ M → 1 < e →
    k.Coprime e → k.Coprime (plog k) → k.Coprime (ader k) →
    1155 * (e * M) ≤ p * (35 * p + 781) →
    ader k ≠ e * plog k

theorem main : H1 → H2 → OMA.R_oeis_a373490_R2.H2 := by
  intro h1 h2 k hk2 hksf hodd heven e he hcop_e hcop_p heq
  have hcard_ne0 : k.primeFactors.card ≠ 0 := by
    intro h0
    have hne := Nat.nonempty_primeFactors.mpr (by omega : 1 < k)
    exact hne.ne_empty (Finset.card_eq_zero.mp h0)
  have hcard_ne2 : k.primeFactors.card ≠ 2 := card_ne_two hksf hodd he heq
  have hcard_ne4 : k.primeFactors.card ≠ 4 := card_ne_four hksf hodd he heq
  have hcard_ge6 : 6 ≤ k.primeFactors.card := by
    obtain ⟨m, hm⟩ := heven; omega
  have hne : k.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
  let p := k.primeFactors.max' hne
  have hp_mem : p ∈ k.primeFactors := Finset.max'_mem _ _
  have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have htop : ∀ q ∈ k.primeFactors, q ≤ p := fun q hq => Finset.le_max' _ q hq
  obtain ⟨M, hM⟩ := primorial_eq_mul_of_max hksf htop
  have hM_even : 2 ∣ M := by
    have h2p : 2 ∣ primorial p :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hp_pr.two_le; omega), Nat.prime_two⟩)
    rw [hM] at h2p
    exact (Nat.prime_two.dvd_mul.mp h2p).resolve_left hodd.not_two_dvd_nat
  have hcop_a : k.Coprime (ader k) := coprime_ader_sf hksf
  have hsub_all : k.primeFactors ⊆ ((Finset.range (p + 1)).filter Nat.Prime).erase 2 := by
    intro q hq
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, Nat.prime_of_mem_primeFactors hq⟩⟩
    · exact fun h => hodd.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors hq)
    · have := htop q hq; omega
  have hp17 : 17 ≤ p := by
    by_contra hlt
    have hle : p ≤ 16 := by omega
    have hcard_le : (((Finset.range (p + 1)).filter Nat.Prime).erase 2).card ≤ 5 := by
      have : ((Finset.range (p + 1)).filter Nat.Prime).erase 2 ⊆
          ((Finset.range 17).filter Nat.Prime).erase 2 := by
        intro q hq
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hq ⊢
        exact ⟨hq.1, by omega, hq.2.2⟩
      exact (Finset.card_le_card this).trans (by decide)
    have := Finset.card_le_card hsub_all
    omega
  have hbud := sharp_budget hksf hodd hp_mem htop hM heq
  by_cases h6 : k.primeFactors.card = 6
  · exact h1 k p e M hk2 hksf hodd h6 hp_mem htop hp17 hM hM_even he hcop_e hcop_p hcop_a hbud heq
  · have h8 : 8 ≤ k.primeFactors.card := by obtain ⟨m, hm⟩ := heven; omega
    have hp19 : 19 ≤ p := by
      by_contra hlt
      have hle : p ≤ 18 := by omega
      have hcard_le : (((Finset.range (p + 1)).filter Nat.Prime).erase 2).card ≤ 6 := by
        have : ((Finset.range (p + 1)).filter Nat.Prime).erase 2 ⊆
            ((Finset.range 19).filter Nat.Prime).erase 2 := by
          intro q hq
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hq ⊢
          exact ⟨hq.1, by omega, hq.2.2⟩
        exact (Finset.card_le_card this).trans (by decide)
      have := Finset.card_le_card hsub_all
      omega
    exact h2 k p e M hk2 hksf hodd heven h8 hp_mem htop hp19 hM hM_even he hcop_e hcop_p hcop_a hbud heq

end OMA.R_oeis_a373490_R2_H2_R2
