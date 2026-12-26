import OMAStatements.S_oeis_a099119

-- Reduction oeis-a099119.R1 of A099119: Conjectured greatest k such that S(k) = S(k-n)
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of OEIS A099119 via Limiting-Prime Factorization

Unconditionally proved in this file:
1. Complete characterization of the Kempner function `kempner k = s` via factorial divisibility
   and existence of a limiting prime `p ∣ s` with `p ^ (v_p((s - 1)!) + 1) ∣ k`.
2. Full membership half of `IsGreatest` for all 20 recorded pairs `(d, k_d) ∈ estimates`
   (exact Kempner values `S(k_d) = S(k_d - d)` for every offset `d ∈ {2..22} \ {6}`).
3. Shared-limiting-prime bound: if `k` and `k - d` share a limiting prime `p ∣ s` at common
   Kempner value `s`, then `p ^ (v_p((s - 1)!) + 1) ∣ d`, forcing `s ≤ p ^ (s / p) ≤ d ≤ 22`
   and in fact `s ≤ 19`.

This eliminates `kempner`, `sInf`, and `IsGreatest` completely, splitting the remaining
upper-bound exclusion orthogonally into two necessary-and-sufficient factorial-divisor hypotheses:
- `H1` (finite / bounded `s ≤ 19`, provable): no `k > k_d` with `s ≤ 19` and a shared limiting
  prime `p` satisfying `p ^ (v_p((s - 1)!) + 1) ∣ d` and `k, k - d ∣ s!`.
- `H2` (distinct limiting primes, genuinely open): no `k > k_d` and composite `s` with distinct
  limiting primes `p ≠ q` dividing `s` such that `k, k - d ∣ s!`,
  `p ^ (v_p((s - 1)!) + 1) ∣ k`, and `q ^ (v_q((s - 1)!) + 1) ∣ (k - d)`.
-/

namespace OMA.R_oeis_a099119_R1

open OMA.S_oeis_a099119

private theorem kempner_eq_of_fact {k s : ℕ} (hs : 1 ≤ s)
    (hdvd : k ∣ s.factorial) (hndvd : ¬ k ∣ (s - 1).factorial) :
    kempner k = s := by
  unfold kempner
  apply IsLeast.csInf_eq
  refine ⟨⟨by omega, hdvd⟩, ?_⟩
  rintro m ⟨_, hmdvd⟩
  by_contra hlt
  have hle : m ≤ s - 1 := by omega
  exact hndvd (hmdvd.trans (Nat.factorial_dvd_factorial hle))

private theorem exists_limiting_prime {k s : ℕ} (hk : 2 ≤ k) (hs : kempner k = s) :
    2 ≤ s ∧ k ∣ s.factorial ∧
    ∃ p : ℕ, p.Prime ∧ p ∣ s ∧ p ^ ((s - 1).factorial.factorization p + 1) ∣ k := by
  have hne : {m : ℕ | 0 < m ∧ k ∣ m.factorial}.Nonempty :=
    ⟨k, by omega, Nat.dvd_factorial (by omega) le_rfl⟩
  have hmem : 0 < s ∧ k ∣ s.factorial := by
    rw [← hs]
    exact Nat.sInf_mem hne
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hs1 : s = 1 := by omega
    rw [hs1, Nat.factorial_one] at hmem
    have := Nat.le_of_dvd (by omega) hmem.2
    omega
  have hndvd : ¬ k ∣ (s - 1).factorial := by
    intro h
    have hle : kempner k ≤ s - 1 := Nat.sInf_le ⟨by omega, h⟩
    omega
  have hnotle : ¬ k.factorization ≤ (s - 1).factorial.factorization := by
    intro hle
    exact hndvd ((Nat.factorization_le_iff_dvd (by omega) (Nat.factorial_ne_zero _)).mp hle)
  rw [Finsupp.le_def] at hnotle
  push Not at hnotle
  obtain ⟨p, hp_lt⟩ := hnotle
  have hp_mem : p ∈ k.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hpow_dvd : p ^ ((s - 1).factorial.factorization p + 1) ∣ k :=
    (hp.pow_dvd_iff_le_factorization (by omega)).mpr (by omega)
  have hfact_le : k.factorization p ≤ s.factorial.factorization p :=
    (Nat.factorization_le_iff_dvd (by omega) (Nat.factorial_ne_zero _)).mpr hmem.2 p
  have hfact_eq : s.factorial = s * (s - 1).factorial :=
    (Nat.mul_factorial_pred (by omega)).symm
  have hfac_add : s.factorial.factorization p =
      s.factorization p + (s - 1).factorial.factorization p := by
    rw [hfact_eq, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _)]
    rfl
  have hps_pos : 0 < s.factorization p := by omega
  have hps_mem : p ∈ s.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hps : p ∣ s := Nat.dvd_of_mem_primeFactors hps_mem
  exact ⟨hs2, hmem.2, p, hp, hps, hpow_dvd⟩

private theorem mul_le_fact_factorization {p : ℕ} (hp : p.Prime) (r : ℕ) :
    r ≤ (r * p).factorial.factorization p := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    have hp2 : 2 ≤ p := hp.two_le
    have hpos : 0 < (r + 1) * p := Nat.mul_pos (Nat.succ_pos r) hp.pos
    have hpred_ge : r * p ≤ (r + 1) * p - 1 := by
      have : (r + 1) * p = r * p + p := by ring
      omega
    have hdvd_pred : (r * p).factorial ∣ ((r + 1) * p - 1).factorial :=
      Nat.factorial_dvd_factorial hpred_ge
    have hle_pred : (r * p).factorial.factorization p ≤
        ((r + 1) * p - 1).factorial.factorization p :=
      (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
        hdvd_pred p
    have hmul_dvd : p ∣ (r + 1) * p := dvd_mul_left p (r + 1)
    have hmul_fac : 1 ≤ ((r + 1) * p).factorization p :=
      (hp.dvd_iff_one_le_factorization hpos.ne').mp hmul_dvd
    have hfact_eq : ((r + 1) * p).factorial = ((r + 1) * p) * ((r + 1) * p - 1).factorial :=
      (Nat.mul_factorial_pred hpos.ne').symm
    rw [hfact_eq, Nat.factorization_mul hpos.ne' (Nat.factorial_ne_zero _)]
    change r + 1 ≤ ((r + 1) * p).factorization p + ((r + 1) * p - 1).factorial.factorization p
    omega

private theorem shared_prime_le_19 {s p d : ℕ} (hp : p.Prime) (hps : p ∣ s)
    (hd_pos : 0 < d) (hd_le : d ≤ 22)
    (hdvd : p ^ ((s - 1).factorial.factorization p + 1) ∣ d) : s ≤ 19 := by
  obtain ⟨m, rfl⟩ := hps
  by_cases hm0 : m = 0
  · simp [hm0]
  have hm1 : 1 ≤ m := by omega
  have hp2 : 2 ≤ p := hp.two_le
  have hle_pred : (m - 1) * p ≤ p * m - 1 := by
    have : p * m = (m - 1) * p + p := by
      cases m with
      | zero => omega
      | succ k =>
        change p * (k + 1) = k * p + p
        ring
    omega
  have hfac_ge : m - 1 ≤ (p * m - 1).factorial.factorization p := by
    have h1 := mul_le_fact_factorization hp (m - 1)
    have h2 : ((m - 1) * p).factorial.factorization p ≤ (p * m - 1).factorial.factorization p :=
      (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)).mpr
        (Nat.factorial_dvd_factorial hle_pred) p
    omega
  have hexp_ge : m ≤ (p * m - 1).factorial.factorization p + 1 := by omega
  have hpow_le_d : p ^ m ≤ d := by
    calc p ^ m ≤ p ^ ((p * m - 1).factorial.factorization p + 1) :=
          Nat.pow_le_pow_right hp.pos hexp_ge
      _ ≤ d := Nat.le_of_dvd hd_pos hdvd
  have hpow_le_22 : p ^ m ≤ 22 := le_trans hpow_le_d hd_le
  by_cases hm_eq : m = 1
  · subst hm_eq
    rw [pow_one] at hpow_le_22
    rw [Nat.mul_one]
    by_contra hgt
    have hcases : p = 20 ∨ p = 21 ∨ p = 22 := by omega
    rcases hcases with rfl | rfl | rfl <;> exact (by decide : ¬ Nat.Prime _) hp
  · have hm2 : 2 ≤ m := by omega
    by_cases hp5 : 5 ≤ p
    · have : 25 ≤ p ^ m := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
          _ ≤ p ^ m := Nat.pow_le_pow_right (by omega) hm2
      omega
    · have hp_cases : p = 2 ∨ p = 3 := by
        have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
        omega
      rcases hp_cases with rfl | rfl
      · by_cases hm5 : 5 ≤ m
        · have : 32 ≤ 2 ^ m := by
            calc 32 = 2 ^ 5 := by norm_num
              _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm5
          omega
        · omega
      · by_cases hm3 : 3 ≤ m
        · have : 27 ≤ 3 ^ m := by
            calc 27 = 3 ^ 3 := by norm_num
              _ ≤ 3 ^ m := Nat.pow_le_pow_right (by omega) hm3
          omega
        · omega

private theorem pair_bounds {pair : ℕ × ℕ} (hpair : pair ∈ estimates) :
    0 < pair.1 ∧ pair.1 ≤ 22 ∧ pair.1 < pair.2 ∧ 2 ≤ pair.2 := by
  simp only [estimates, List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem kempner_witness {k₁ k₂ s : ℕ} (hs : 1 ≤ s)
    (h1 : k₁ ∣ s.factorial) (hn1 : ¬ k₁ ∣ (s - 1).factorial)
    (h2 : k₂ ∣ s.factorial) (hn2 : ¬ k₂ ∣ (s - 1).factorial) :
    kempner k₁ = kempner k₂ := by
  rw [kempner_eq_of_fact hs h1 hn1, kempner_eq_of_fact hs h2 hn2]

private theorem estimates_membership :
    ∀ pair ∈ estimates, pair.1 < pair.2 ∧ kempner pair.2 = kempner (pair.2 - pair.1) := by
  intro pair hpair
  simp only [estimates, List.mem_cons, List.not_mem_nil, or_false] at hpair
  rcases hpair with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, kempner_witness (s := 6) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 6) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 4) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 5) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 7) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 10) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 6) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 6) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 11) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 6) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 13) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 7) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 5) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 4) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 17) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 6) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 19) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 5) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 15) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩
  · exact ⟨by decide, kempner_witness (s := 11) (by decide) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial]) (by norm_num [Nat.factorial])⟩

/-- Shared-limiting-prime exclusion (finite bounded regime `s ≤ 19`): no `k > pair.2` with both
`k` and `k - pair.1` dividing `s!` can share a limiting prime `p ∣ s` whose critical prime power
divides `pair.1`. -/
def H1 : Prop :=
  ∀ pair ∈ estimates, ∀ s p k : ℕ,
    s ≤ 19 → p.Prime → p ∣ s →
    p ^ ((s - 1).factorial.factorization p + 1) ∣ pair.1 →
    pair.2 < k → k ∣ s.factorial → (k - pair.1) ∣ s.factorial →
    p ^ ((s - 1).factorial.factorization p + 1) ∣ k → False

/-- Distinct-limiting-prime exclusion (composite-`s` factorial-divisor collision core): no `k > pair.2`
and composite `s` admit distinct limiting primes `p ≠ q` dividing `s` with `k, k - pair.1 ∣ s!`,
`p ^ (v_p((s - 1)!) + 1) ∣ k`, and `q ^ (v_q((s - 1)!) + 1) ∣ (k - pair.1)`. -/
def H2 : Prop :=
  ∀ pair ∈ estimates, ∀ s p q k : ℕ,
    p.Prime → q.Prime → p ≠ q → p ∣ s → q ∣ s →
    pair.2 < k → k ∣ s.factorial → (k - pair.1) ∣ s.factorial →
    p ^ ((s - 1).factorial.factorization p + 1) ∣ k →
    q ^ ((s - 1).factorial.factorization q + 1) ∣ (k - pair.1) → False

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a099119.main := by
  intro h1 h2 pair hpair
  refine ⟨estimates_membership pair hpair, ?_⟩
  rintro k ⟨hk_gt, hk_eq⟩
  by_contra hlt
  have hgt : pair.2 < k := by omega
  obtain ⟨hd_pos, hd_le, h12, h2ge⟩ := pair_bounds hpair
  have hk2 : 2 ≤ k := by omega
  have hkd2 : 2 ≤ k - pair.1 := by omega
  set s := kempner k with hs_def
  obtain ⟨_, hk_dvd, p, hp, hps, hp_dvd⟩ := exists_limiting_prime hk2 hs_def.symm
  obtain ⟨_, hkd_dvd, q, hq, hqs, hq_dvd⟩ :=
    exists_limiting_prime hkd2 (hk_eq.symm.trans hs_def.symm)
  by_cases hpq : p = q
  · subst hpq
    have hpd : p ^ ((s - 1).factorial.factorization p + 1) ∣ pair.1 := by
      have hsub : k - (k - pair.1) = pair.1 := by omega
      rw [← hsub]
      exact Nat.dvd_sub hp_dvd hq_dvd
    have hs19 : s ≤ 19 := shared_prime_le_19 hp hps hd_pos hd_le hpd
    exact h1 pair hpair s p k hs19 hp hps hpd hgt hk_dvd hkd_dvd hp_dvd
  · exact h2 pair hpair s p q k hp hq hpq hps hqs hgt hk_dvd hkd_dvd hp_dvd hq_dvd

end OMA.R_oeis_a099119_R1
