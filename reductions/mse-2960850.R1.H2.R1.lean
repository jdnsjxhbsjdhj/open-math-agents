import OMAReductions.R_mse_2960850_R1

-- Reduction mse-2960850.R1.H2.R1 of step mse-2960850.R1.H2
-- Credit: @ywb10150011

/-!
# Reduction `mse-2960850.R1.H2.R1`: Euler structure, forced divisors, and prime-count bounds for a Fermat special prime

Target: `OMA.R_mse_2960850_R1.H2` — no Fermat prime `F = 2^(2^n) + 1` divides an odd perfect
number `N` to an odd power.

In this reduction we prove unconditionally:
1. **Euler's odd perfect number structure theorem**: if a prime `q` divides an odd perfect
   number `N` to an odd power `k = N.factorization q`, then `q % 4 = 1`, `k % 4 = 1`, and
   `N = q ^ k * m ^ 2` with `Odd m`, `0 < m`, `Nat.Coprime q m`, and
   `σ(q ^ k) * σ(m ^ 2) = 2 * q ^ k * m ^ 2`.
2. **Elimination of `n = 0` (`F = 3`)**: since `3 % 4 = 3 ≠ 1`, `F = 3` cannot be the special
   prime of an odd perfect number, leaving `1 ≤ n`.
3. **Forced divisors of `m^2` and `m`**: for every `n ≥ 1`, `(2 ^ (2 ^ n - 1) + 1) ∣ m ^ 2`,
   and since `2 ^ n - 1` is odd, `3 ∣ (2 ^ (2 ^ n - 1) + 1)`, forcing `3 ∣ m`.
4. **Sharp abundancy and Euler-product bounds**:
   `2 * (F - 1) * m ^ 2 < F * σ(m ^ 2)` and
   `(∏ p ∈ m.primeFactors, (p - 1)) * σ(m ^ 2) < (∏ p ∈ m.primeFactors, p) * m ^ 2`.
5. **Prime-factor count lower bounds**:
   * for `n = 1` (`F = 5`), `2 ≤ m.primeFactors.card` (ruling out `m = 3^a`);
   * for `n ≥ 2` (`F ≥ 17`), `3 ≤ m.primeFactors.card` (ruling out `m = 3^a * p^b` via the
     sharp abundancy contradiction `256 < 255`).

This splits `mse-2960850.R1.H2` cleanly into:
* `H1`: `F = 5` (`n = 1`) cannot be the special prime (`2 ≤ m.primeFactors.card`, `3 ∣ m`,
  `8 * m ^ 2 < 5 * σ(m ^ 2)`).
* `H2`: no Fermat prime `F = 2^(2^n) + 1` with `n ≥ 2` (`F ≥ 17`) can be the special prime
  (`3 ≤ m.primeFactors.card`, `(2 ^ (2 ^ n - 1) + 1) ∣ m ^ 2`, `3 ∣ m`,
  `2 * (2 ^ 2 ^ n) * m ^ 2 < (2 ^ 2 ^ n + 1) * σ(m ^ 2)`).
-/

namespace OMA.R_mse_2960850_R1_H2_R1

open scoped BigOperators

-- ============================================================================
-- Section 1: Prime-power σ(p^a) identities, parity, and mod-4 divisibility
-- ============================================================================

private lemma sigma_prime_pow_sum {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ a) = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_apply, Nat.divisors_prime_pow hp, Finset.sum_map]
  simp

private lemma sigma_prime_pow_geom {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ a) + 1 = p ^ (a + 1) := by
  rw [sigma_prime_pow_sum hp a]
  have hp1 : 1 ≤ p := hp.one_le
  induction a with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one]
    omega
  | succ a ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    have hstep : p ^ (a + 1) + (p - 1) * p ^ (a + 1) = p * p ^ (a + 1) := by
      have : 1 + (p - 1) = p := by omega
      calc p ^ (a + 1) + (p - 1) * p ^ (a + 1)
          = (1 + (p - 1)) * p ^ (a + 1) := by ring
        _ = p * p ^ (a + 1) := by rw [this]
    rw [hstep, ← pow_succ']

private lemma sigma_prime_pow_lt {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * ArithmeticFunction.sigma 1 (p ^ a) < p * p ^ a := by
  have h := sigma_prime_pow_geom hp a
  rw [pow_succ'] at h
  omega

private lemma sigma_prime_pow_pos {p : ℕ} (hp : p.Prime) (a : ℕ) :
    0 < ArithmeticFunction.sigma 1 (p ^ a) := by
  rw [sigma_prime_pow_sum hp a]
  have h0 : 0 ∈ Finset.range (a + 1) := Finset.mem_range.mpr (Nat.succ_pos a)
  have hle : p ^ 0 ≤ ∑ i ∈ Finset.range (a + 1), p ^ i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa using hle)

private lemma sigma_prime_pow_coprime {p : ℕ} (hp : p.Prime) (a : ℕ) :
    Nat.Coprime (ArithmeticFunction.sigma 1 (p ^ a)) p := by
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have h1 : p ∣ (p - 1) * ArithmeticFunction.sigma 1 (p ^ a) := dvd_mul_of_dvd_right hdvd (p - 1)
  have h2 : p ∣ p ^ (a + 1) := dvd_pow_self p (Nat.succ_ne_zero a)
  have hgeom := sigma_prime_pow_geom hp a
  rw [← hgeom] at h2
  have h3 : p ∣ 1 := (Nat.dvd_add_right h1).mp h2
  exact hp.not_dvd_one h3

private lemma sigma_prime_pow_odd_factor {p : ℕ} (hp : p.Prime) (t : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ (2 * t + 1)) =
      (p + 1) * ∑ j ∈ Finset.range (t + 1), p ^ (2 * j) := by
  rw [sigma_prime_pow_sum hp (2 * t + 1)]
  induction t with
  | zero =>
    simp [Finset.sum_range_succ]
    ring
  | succ t ih =>
    have hr : 2 * (t + 1) + 1 + 1 = (2 * t + 1 + 1) + 1 + 1 := by omega
    rw [hr, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ (n := t + 1), mul_add]
    have hpow : p ^ (2 * t + 1 + 1) + p ^ (2 * t + 1 + 1 + 1) = (p + 1) * p ^ (2 * (t + 1)) := by
      have e1 : 2 * t + 1 + 1 = 2 * (t + 1) := by omega
      rw [e1, pow_succ']
      ring
    linarith

private lemma two_dvd_sigma_prime_pow_of_odd {p : ℕ} (hp : p.Prime) (hodd_p : Odd p)
    {a : ℕ} (hodd_a : Odd a) : 2 ∣ ArithmeticFunction.sigma 1 (p ^ a) := by
  obtain ⟨t, rfl⟩ := hodd_a
  rw [sigma_prime_pow_odd_factor hp t]
  have h2 : 2 ∣ p + 1 := by obtain ⟨u, rfl⟩ := hodd_p; exact ⟨u + 1, by ring⟩
  exact dvd_mul_of_dvd_left h2 _

private lemma sum_even_pow_mod_two {p : ℕ} (hodd_p : Odd p) (k : ℕ) :
    (∑ j ∈ Finset.range k, p ^ (2 * j)) % 2 = k % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih]
    have hp2 : p ^ (2 * k) % 2 = 1 := by
      have hodd : Odd (p ^ (2 * k)) := hodd_p.pow
      exact Nat.odd_iff.mp hodd
    rw [hp2]
    omega

private lemma four_dvd_sigma_prime_pow_of_mod4 {p : ℕ} (hp : p.Prime) (hodd_p : Odd p)
    {a : ℕ} (hodd_a : Odd a) (hmod : p % 4 = 3 ∨ a % 4 = 3) :
    4 ∣ ArithmeticFunction.sigma 1 (p ^ a) := by
  obtain ⟨t, rfl⟩ := hodd_a
  rw [sigma_prime_pow_odd_factor hp t]
  rcases hmod with hp3 | ha3
  · have h4 : 4 ∣ p + 1 := by omega
    exact dvd_mul_of_dvd_left h4 _
  · have h2a : 2 ∣ p + 1 := by obtain ⟨u, rfl⟩ := hodd_p; exact ⟨u + 1, by ring⟩
    have h2b : 2 ∣ ∑ j ∈ Finset.range (t + 1), p ^ (2 * j) := by
      rw [Nat.dvd_iff_mod_eq_zero, sum_even_pow_mod_two hodd_p (t + 1)]
      omega
    obtain ⟨u, hu⟩ := h2a
    obtain ⟨v, hv⟩ := h2b
    refine ⟨u * v, ?_⟩
    rw [hu, hv]
    ring

-- ============================================================================
-- Section 2: Multiplicativity of σ and Euler's OPN structure theorem
-- ============================================================================

private lemma prod_primeFactors_pow {N : ℕ} (hN : N ≠ 0) :
    ∏ p ∈ N.primeFactors, p ^ N.factorization p = N := by
  have h := Nat.prod_factorization_pow_eq_self hN
  rw [Finsupp.prod, Nat.support_factorization] at h
  exact h

private lemma sigma_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) (e : ℕ → ℕ) :
    ArithmeticFunction.sigma 1 (∏ p ∈ s, p ^ e p) =
      ∏ p ∈ s, ArithmeticFunction.sigma 1 (p ^ e p) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp
  | cons p s hp_not_mem ih =>
    have hp : p.Prime := hs p (Finset.mem_cons_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_cons_of_mem hq)
    rw [Finset.prod_cons, Finset.prod_cons]
    have hcop : Nat.Coprime (p ^ e p) (∏ q ∈ s, q ^ e q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hp_not_mem (heq ▸ hq)
      exact ((Nat.coprime_primes hp (hs' q hq)).mpr hne).pow (e p) (e q)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs']

private lemma sigma_prod_primeFactors {N : ℕ} (hN : 0 < N) :
    ArithmeticFunction.sigma 1 N =
      ∏ p ∈ N.primeFactors, ArithmeticFunction.sigma 1 (p ^ N.factorization p) := by
  conv_lhs => rw [← prod_primeFactors_pow hN.ne']
  exact sigma_prod_primes (fun p hp => Nat.prime_of_mem_primeFactors hp) N.factorization

private lemma euler_opn_structure {N q : ℕ} (hodd : Odd N) (hpos : 0 < N)
    (hperf : ArithmeticFunction.sigma 1 N = 2 * N)
    (hq : q.Prime) (hqN : q ∣ N) (hq_odd : Odd (N.factorization q)) :
    ∃ m : ℕ,
      let k := N.factorization q
      q % 4 = 1 ∧ k % 4 = 1 ∧ N = q ^ k * m ^ 2 ∧ Odd m ∧ 0 < m ∧
      Nat.Coprime q m ∧
      ArithmeticFunction.sigma 1 (q ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) =
        2 * q ^ k * m ^ 2 := by
  let k := N.factorization q
  have hq_mem : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqN, hpos.ne'⟩
  have hq_odd_val : Odd q := hodd.of_dvd_nat hqN
  have hnot4 : ¬ 4 ∣ ArithmeticFunction.sigma 1 N := by
    rw [hperf]
    intro ⟨c, hc⟩
    have h2N : 2 ∣ N := ⟨c, by omega⟩
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2N)
  have hsig_q_dvd : ArithmeticFunction.sigma 1 (q ^ k) ∣ ArithmeticFunction.sigma 1 N := by
    rw [sigma_prod_primeFactors hpos]
    exact Finset.dvd_prod_of_mem _ hq_mem
  have hq_mod4 : q % 4 = 1 := by
    have hq2 : q % 2 = 1 := Nat.odd_iff.mp hq_odd_val
    by_contra hne
    have hq3 : q % 4 = 3 := by omega
    exact hnot4 ((four_dvd_sigma_prime_pow_of_mod4 hq hq_odd_val hq_odd (Or.inl hq3)).trans hsig_q_dvd)
  have hk_mod4 : k % 4 = 1 := by
    have hk2 : k % 2 = 1 := Nat.odd_iff.mp hq_odd
    by_contra hne
    have hk3 : k % 4 = 3 := by omega
    exact hnot4 ((four_dvd_sigma_prime_pow_of_mod4 hq hq_odd_val hq_odd (Or.inr hk3)).trans hsig_q_dvd)
  have heven_rest : ∀ p ∈ N.primeFactors.erase q, Even (N.factorization p) := by
    intro p hp_erase
    obtain ⟨hpq, hp_mem⟩ := Finset.mem_erase.mp hp_erase
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_odd : Odd p := hodd.of_dvd_nat hpN
    by_contra hnot_even
    have hp_exp_odd : Odd (N.factorization p) := Nat.not_even_iff_odd.mp hnot_even
    have h2q : 2 ∣ ArithmeticFunction.sigma 1 (q ^ k) :=
      two_dvd_sigma_prime_pow_of_odd hq hq_odd_val hq_odd
    have h2p : 2 ∣ ArithmeticFunction.sigma 1 (p ^ N.factorization p) :=
      two_dvd_sigma_prime_pow_of_odd hp hp_odd hp_exp_odd
    have hprod_dvd : ArithmeticFunction.sigma 1 (q ^ k) *
        ArithmeticFunction.sigma 1 (p ^ N.factorization p) ∣ ArithmeticFunction.sigma 1 N := by
      rw [sigma_prod_primeFactors hpos, ← Finset.mul_prod_erase _ _ hq_mem,
        ← Finset.mul_prod_erase _ _ hp_erase, ← mul_assoc]
      exact dvd_mul_right _ _
    obtain ⟨u, hu⟩ := h2q
    obtain ⟨v, hv⟩ := h2p
    have h4 : 4 ∣ ArithmeticFunction.sigma 1 (q ^ k) *
        ArithmeticFunction.sigma 1 (p ^ N.factorization p) := ⟨u * v, by rw [hu, hv]; ring⟩
    exact hnot4 (h4.trans hprod_dvd)
  let m : ℕ := ∏ p ∈ N.primeFactors.erase q, p ^ (N.factorization p / 2)
  have hm_sq : m ^ 2 = ∏ p ∈ N.primeFactors.erase q, p ^ N.factorization p := by
    dsimp only [m]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [← pow_mul]
    obtain ⟨t, ht⟩ := heven_rest p hp
    have heq : N.factorization p / 2 * 2 = N.factorization p := by omega
    rw [heq]
  have hN_eq : N = q ^ k * m ^ 2 := by
    dsimp only [k]
    rw [hm_sq, Finset.mul_prod_erase N.primeFactors (fun p => p ^ N.factorization p) hq_mem]
    exact (prod_primeFactors_pow hpos.ne').symm
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0] at hN_eq
    simp at hN_eq
    omega
  have hm_odd : Odd m := by
    have hm_dvd : m ∣ N := ⟨q ^ k * m, by rw [hN_eq]; ring⟩
    exact hodd.of_dvd_nat hm_dvd
  have hcop : Nat.Coprime q m := by
    dsimp only [m]
    refine Nat.Coprime.prod_right fun p hp => ?_
    obtain ⟨hpq, hp_mem⟩ := Finset.mem_erase.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    exact ((Nat.coprime_primes hq hp_prime).mpr hpq.symm).pow_right _
  have hsig_eq : ArithmeticFunction.sigma 1 (q ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) =
      2 * q ^ k * m ^ 2 := by
    have hcop_pow : Nat.Coprime (q ^ k) (m ^ 2) := (hcop.pow_left k).pow_right 2
    rw [← ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop_pow,
      ← hN_eq, hperf, hN_eq, mul_assoc]
  exact ⟨m, hq_mod4, hk_mod4, hN_eq, hm_odd, hm_pos, hcop, hsig_eq⟩

-- ============================================================================
-- Section 3: Fermat special prime consequences
-- ============================================================================

private lemma fermat_n_ge_one {n : ℕ} (hmod : (2 ^ 2 ^ n + 1) % 4 = 1) : 1 ≤ n := by
  by_contra h
  have hn0 : n = 0 := by omega
  subst hn0
  norm_num at hmod

private lemma fermat_half_succ_dvd_m_sq {n k m : ℕ} (_hn : 1 ≤ n)
    (hF : (2 ^ 2 ^ n + 1).Prime) (hk : k % 4 = 1)
    (hperf : ArithmeticFunction.sigma 1 ((2 ^ 2 ^ n + 1) ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) =
      2 * (2 ^ 2 ^ n + 1) ^ k * m ^ 2) :
    (2 ^ (2 ^ n - 1) + 1) ∣ m ^ 2 := by
  let F := 2 ^ 2 ^ n + 1
  let h := 2 ^ (2 ^ n - 1) + 1
  have h2n_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
  have hF_succ : F + 1 = 2 * h := by
    dsimp only [F, h]
    have hpow : 2 ^ 2 ^ n = 2 * 2 ^ (2 ^ n - 1) := by
      conv_lhs => rw [show 2 ^ n = (2 ^ n - 1) + 1 by omega, pow_succ']
    omega
  have hk_odd : k = 2 * (k / 2) + 1 := by omega
  have hsig_fac : ArithmeticFunction.sigma 1 (F ^ k) =
      2 * (h * ∑ j ∈ Finset.range (k / 2 + 1), F ^ (2 * j)) := by
    conv_lhs => rw [hk_odd]
    rw [sigma_prime_pow_odd_factor hF (k / 2), hF_succ, mul_assoc]
  have hmul : (h * ∑ j ∈ Finset.range (k / 2 + 1), F ^ (2 * j)) *
      ArithmeticFunction.sigma 1 (m ^ 2) = F ^ k * m ^ 2 := by
    have h2 : 2 * ((h * ∑ j ∈ Finset.range (k / 2 + 1), F ^ (2 * j)) *
        ArithmeticFunction.sigma 1 (m ^ 2)) = 2 * (F ^ k * m ^ 2) := by
      calc 2 * ((h * ∑ j ∈ Finset.range (k / 2 + 1), F ^ (2 * j)) *
              ArithmeticFunction.sigma 1 (m ^ 2))
          = ArithmeticFunction.sigma 1 (F ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) := by
            rw [hsig_fac]; ring
        _ = 2 * F ^ k * m ^ 2 := hperf
        _ = 2 * (F ^ k * m ^ 2) := by ring
    omega
  have hdvd_prod : h ∣ F ^ k * m ^ 2 :=
    ⟨(∑ j ∈ Finset.range (k / 2 + 1), F ^ (2 * j)) * ArithmeticFunction.sigma 1 (m ^ 2), by
      rw [← hmul]; ring⟩
  have hcop_hF : Nat.Coprime h F := by
    rw [Nat.coprime_comm, hF.coprime_iff_not_dvd]
    intro hFh
    have hF2h : F ∣ 2 * h := dvd_mul_of_dvd_right hFh 2
    rw [← hF_succ] at hF2h
    have hF1 : F ∣ 1 := (Nat.dvd_add_right (dvd_refl F)).mp hF2h
    exact hF.not_dvd_one hF1
  exact (hcop_hF.pow_right k).dvd_of_dvd_mul_left hdvd_prod

private lemma two_pow_odd_mod_three (j : ℕ) : 2 ^ (2 * j + 1) % 3 = 2 := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    have heq : 2 ^ (2 * (j + 1) + 1) = 4 * 2 ^ (2 * j + 1) := by
      have : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
      rw [this, pow_add]
      ring
    rw [heq, Nat.mul_mod, ih]

private lemma three_dvd_fermat_half_succ {n : ℕ} (hn : 1 ≤ n) :
    3 ∣ (2 ^ (2 ^ n - 1) + 1) := by
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have hpos : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by norm_num)
  have hodd : 2 ^ n - 1 = 2 * (2 ^ (n - 1) - 1) + 1 := by omega
  rw [hodd, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, two_pow_odd_mod_three]

private lemma sigma_pos_of_pos {a : ℕ} (ha : 0 < a) :
    0 < ArithmeticFunction.sigma 1 a := by
  rw [ArithmeticFunction.sigma_apply]
  have h1 : 1 ∈ a.divisors := Nat.one_mem_divisors.mpr ha.ne'
  have hle : 1 ^ 1 ≤ ∑ d ∈ a.divisors, d ^ 1 :=
    Finset.single_le_sum (f := fun d => d ^ 1) (fun _ _ => Nat.zero_le _) h1
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa using hle)

private lemma abundancy_lower_bound {F k m : ℕ} (hF : F.Prime) (hm : 0 < m)
    (hperf : ArithmeticFunction.sigma 1 (F ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) =
      2 * F ^ k * m ^ 2) :
    2 * (F - 1) * m ^ 2 < F * ArithmeticFunction.sigma 1 (m ^ 2) := by
  have hsig_pos : 0 < ArithmeticFunction.sigma 1 (m ^ 2) := sigma_pos_of_pos (by positivity)
  have hFk_pos : 0 < F ^ k := pow_pos hF.pos k
  have hlt : (F - 1) * ArithmeticFunction.sigma 1 (F ^ k) < F * F ^ k := sigma_prime_pow_lt hF k
  have hmul : F ^ k * (2 * (F - 1) * m ^ 2) < F ^ k * (F * ArithmeticFunction.sigma 1 (m ^ 2)) := by
    calc F ^ k * (2 * (F - 1) * m ^ 2)
        = (F - 1) * (2 * F ^ k * m ^ 2) := by ring
      _ = (F - 1) * (ArithmeticFunction.sigma 1 (F ^ k) * ArithmeticFunction.sigma 1 (m ^ 2)) := by
          rw [hperf]
      _ = ((F - 1) * ArithmeticFunction.sigma 1 (F ^ k)) * ArithmeticFunction.sigma 1 (m ^ 2) := by
          ring
      _ < (F * F ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) :=
          Nat.mul_lt_mul_of_pos_right hlt hsig_pos
      _ = F ^ k * (F * ArithmeticFunction.sigma 1 (m ^ 2)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hmul

private lemma prod_lt_prod_of_pos {s : Finset ℕ} (hs : s.Nonempty) (f g : ℕ → ℕ)
    (hf : ∀ x ∈ s, 0 < f x) (hfg : ∀ x ∈ s, f x < g x) :
    ∏ x ∈ s, f x < ∏ x ∈ s, g x := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hfa : 0 < f a := hf a (Finset.mem_cons_self a s)
    have hlt_a : f a < g a := hfg a (Finset.mem_cons_self a s)
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · simpa using hlt_a
    · have hih := ih hs_ne
        (fun x hx => hf x (Finset.mem_cons_of_mem hx))
        (fun x hx => hfg x (Finset.mem_cons_of_mem hx))
      have hprod_pos : 0 < ∏ x ∈ s, f x :=
        Finset.prod_pos fun x hx => hf x (Finset.mem_cons_of_mem hx)
      exact mul_lt_mul'' hlt_a hih (Nat.zero_le _) (Nat.zero_le _)

private lemma sigma_sq_euler_prod_bound {m : ℕ} (hm1 : 1 < m) :
    (∏ p ∈ m.primeFactors, (p - 1)) * ArithmeticFunction.sigma 1 (m ^ 2) <
      (∏ p ∈ m.primeFactors, p) * m ^ 2 := by
  have hm_pos : 0 < m := by omega
  have hm2_pos : 0 < m ^ 2 := by positivity
  have hpf_eq : (m ^ 2).primeFactors = m.primeFactors := Nat.primeFactors_pow m (by norm_num)
  have hfac_eq : ∀ p, (m ^ 2).factorization p = 2 * m.factorization p := fun p => by
    rw [Nat.factorization_pow]; simp
  have hlhs : (∏ p ∈ m.primeFactors, (p - 1)) * ArithmeticFunction.sigma 1 (m ^ 2) =
      ∏ p ∈ m.primeFactors, ((p - 1) * ArithmeticFunction.sigma 1 (p ^ (2 * m.factorization p))) := by
    rw [sigma_prod_primeFactors hm2_pos, hpf_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by rw [hfac_eq p]
  have hrhs : (∏ p ∈ m.primeFactors, p) * m ^ 2 =
      ∏ p ∈ m.primeFactors, (p * p ^ (2 * m.factorization p)) := by
    conv_lhs => rw [← prod_primeFactors_pow hm2_pos.ne', hpf_eq]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => by rw [hfac_eq p]
  rw [hlhs, hrhs]
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hm1
  refine prod_lt_prod_of_pos hne _ _ (fun p hp => ?_) (fun p hp => ?_)
  · have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact Nat.mul_pos (Nat.sub_pos_of_lt hpp.one_lt) (sigma_prime_pow_pos hpp _)
  · exact sigma_prime_pow_lt (Nat.prime_of_mem_primeFactors hp) _

private lemma card_primeFactors_ge_two {m : ℕ} (hm : 0 < m) (h3 : 3 ∣ m)
    (hab : 8 * m ^ 2 < 5 * ArithmeticFunction.sigma 1 (m ^ 2)) :
    2 ≤ m.primeFactors.card := by
  have h3_mem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hm.ne'⟩
  have hm1 : 1 < m := by
    have := Nat.le_of_dvd hm h3
    omega
  by_contra hlt
  have hle1 : m.primeFactors.card ≤ 1 := by omega
  have hsing : m.primeFactors = {3} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨h3_mem, fun p hp => Finset.card_le_one.mp hle1 p hp 3 h3_mem⟩
  have hbd := sigma_sq_euler_prod_bound hm1
  rw [hsing] at hbd
  simp only [Finset.prod_singleton] at hbd
  omega

private lemma card_primeFactors_ge_three {F m : ℕ} (hF17 : 17 ≤ F) (hodd : Odd m) (hm : 0 < m)
    (h3 : 3 ∣ m) (hab : 2 * (F - 1) * m ^ 2 < F * ArithmeticFunction.sigma 1 (m ^ 2)) :
    3 ≤ m.primeFactors.card := by
  have h32 : 32 * m ^ 2 < 17 * ArithmeticFunction.sigma 1 (m ^ 2) := by
    have h1 : F * (32 * m ^ 2) ≤ 17 * (2 * (F - 1) * m ^ 2) := by
      have hcoef : 32 * F ≤ 34 * (F - 1) := by omega
      calc F * (32 * m ^ 2) = (32 * F) * m ^ 2 := by ring
        _ ≤ (34 * (F - 1)) * m ^ 2 := Nat.mul_le_mul_right _ hcoef
        _ = 17 * (2 * (F - 1) * m ^ 2) := by ring
    have h2 : 17 * (2 * (F - 1) * m ^ 2) < F * (17 * ArithmeticFunction.sigma 1 (m ^ 2)) := by
      calc 17 * (2 * (F - 1) * m ^ 2)
          < 17 * (F * ArithmeticFunction.sigma 1 (m ^ 2)) :=
            Nat.mul_lt_mul_of_pos_left hab (by norm_num)
        _ = F * (17 * ArithmeticFunction.sigma 1 (m ^ 2)) := by ring
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
  have hge2 : 2 ≤ m.primeFactors.card :=
    card_primeFactors_ge_two hm h3 (by omega)
  by_contra hlt
  have hcard2 : m.primeFactors.card = 2 := by omega
  have h3_mem : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, hm.ne'⟩
  have herase_card : (m.primeFactors.erase 3).card = 1 := by
    rw [Finset.card_erase_of_mem h3_mem, hcard2]
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp herase_card
  have hp_in_erase : p ∈ m.primeFactors.erase 3 := by rw [hp_eq]; exact Finset.mem_singleton_self p
  obtain ⟨hp_ne3, hp_mem⟩ := Finset.mem_erase.mp hp_in_erase
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_odd : Odd p := hodd.of_dvd_nat hp_dvd
  have hp_ge5 : 5 ≤ p := by
    have h2 : p ≠ 2 := fun h => by subst h; exact absurd hp_odd (by decide)
    have hge2' : 2 ≤ p := hp_prime.two_le
    have h4 : p ≠ 4 := fun h => by subst h; exact absurd hp_odd (by decide)
    omega
  have hpf_pair : m.primeFactors = {3, p} := by
    rw [← Finset.insert_erase h3_mem, hp_eq]
  have hm1 : 1 < m := by
    have := Nat.le_of_dvd hm h3
    omega
  have hbd := sigma_sq_euler_prod_bound hm1
  rw [hpf_pair, Finset.prod_pair hp_ne3.symm, Finset.prod_pair hp_ne3.symm] at hbd
  have h8_lt_15 : 8 * ArithmeticFunction.sigma 1 (m ^ 2) < 15 * m ^ 2 := by
    have hcoef : 4 * p ≤ 5 * (p - 1) := by omega
    have h1 : p * (8 * ArithmeticFunction.sigma 1 (m ^ 2)) ≤
        5 * (2 * (p - 1) * ArithmeticFunction.sigma 1 (m ^ 2)) := by
      calc p * (8 * ArithmeticFunction.sigma 1 (m ^ 2))
          = (4 * p) * (2 * ArithmeticFunction.sigma 1 (m ^ 2)) := by ring
        _ ≤ (5 * (p - 1)) * (2 * ArithmeticFunction.sigma 1 (m ^ 2)) :=
            Nat.mul_le_mul_right _ hcoef
        _ = 5 * (2 * (p - 1) * ArithmeticFunction.sigma 1 (m ^ 2)) := by ring
    have h2 : 5 * (2 * (p - 1) * ArithmeticFunction.sigma 1 (m ^ 2)) < p * (15 * m ^ 2) := by
      have hbd' : 2 * (p - 1) * ArithmeticFunction.sigma 1 (m ^ 2) < 3 * p * m ^ 2 := by
        simpa [Nat.sub_add_cancel] using hbd
      calc 5 * (2 * (p - 1) * ArithmeticFunction.sigma 1 (m ^ 2))
          < 5 * (3 * p * m ^ 2) := Nat.mul_lt_mul_of_pos_left hbd' (by norm_num)
        _ = p * (15 * m ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt h1 h2)
  omega

-- ============================================================================
-- Section 4: Reduction subgoals H1, H2, and assembly theorem main
-- ============================================================================

/-- Case `n = 1` (`F = 5`): no odd perfect number `N = 5 ^ k * m ^ 2` has `5` as its
special prime. -/
def H1 : Prop :=
  ∀ k m : ℕ, k % 4 = 1 → Odd m → 0 < m → ¬ 5 ∣ m → 3 ∣ m →
    2 ≤ m.primeFactors.card →
    8 * m ^ 2 < 5 * ArithmeticFunction.sigma 1 (m ^ 2) →
    ArithmeticFunction.sigma 1 (5 ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) ≠
      2 * 5 ^ k * m ^ 2

/-- Case `n ≥ 2` (`F = 2 ^ 2 ^ n + 1 ≥ 17`): no odd perfect number `N = F ^ k * m ^ 2`
has a Fermat prime `F ≥ 17` as its special prime. -/
def H2 : Prop :=
  ∀ n k m : ℕ, 2 ≤ n → (2 ^ 2 ^ n + 1).Prime → k % 4 = 1 → Odd m → 0 < m →
    ¬ (2 ^ 2 ^ n + 1) ∣ m → (2 ^ (2 ^ n - 1) + 1) ∣ m ^ 2 → 3 ∣ m →
    3 ≤ m.primeFactors.card →
    2 * (2 ^ 2 ^ n) * m ^ 2 < (2 ^ 2 ^ n + 1) * ArithmeticFunction.sigma 1 (m ^ 2) →
    ArithmeticFunction.sigma 1 ((2 ^ 2 ^ n + 1) ^ k) * ArithmeticFunction.sigma 1 (m ^ 2) ≠
      2 * (2 ^ 2 ^ n + 1) ^ k * m ^ 2

theorem main : H1 → H2 → OMA.R_mse_2960850_R1.H2 := by
  intro h1 h2 n N hF hodd hpos hperf hodd_exp hdvd
  obtain ⟨m, hF_mod4, hk_mod4, _, hm_odd, hm_pos, hcop, hsig_eq⟩ :=
    euler_opn_structure hodd hpos hperf hF hdvd hodd_exp
  have hn1 : 1 ≤ n := fermat_n_ge_one hF_mod4
  have hhalf_dvd : (2 ^ (2 ^ n - 1) + 1) ∣ m ^ 2 :=
    fermat_half_succ_dvd_m_sq hn1 hF hk_mod4 hsig_eq
  have h3_dvd_sq : 3 ∣ m ^ 2 := (three_dvd_fermat_half_succ hn1).trans hhalf_dvd
  have h3_dvd_m : 3 ∣ m := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3_dvd_sq
  have hnot_F_dvd_m : ¬ (2 ^ 2 ^ n + 1) ∣ m := hF.coprime_iff_not_dvd.mp hcop
  have hab : 2 * (2 ^ 2 ^ n) * m ^ 2 < (2 ^ 2 ^ n + 1) * ArithmeticFunction.sigma 1 (m ^ 2) := by
    simpa [Nat.add_sub_cancel] using abundancy_lower_bound hF hm_pos hsig_eq
  by_cases hn_eq1 : n = 1
  · subst hn_eq1
    norm_num at hnot_F_dvd_m hab hsig_eq
    have hcard2 : 2 ≤ m.primeFactors.card := card_primeFactors_ge_two hm_pos h3_dvd_m hab
    exact h1 (N.factorization 5) m hk_mod4 hm_odd hm_pos hnot_F_dvd_m h3_dvd_m hcard2 hab hsig_eq
  · have hn2 : 2 ≤ n := by omega
    have hF17 : 17 ≤ 2 ^ 2 ^ n + 1 := by
      have h2n4 : 4 ≤ 2 ^ n := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
      have h22n : 16 ≤ 2 ^ 2 ^ n := by
        calc 16 = 2 ^ 4 := by norm_num
          _ ≤ 2 ^ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h2n4
      omega
    have hab' : 2 * ((2 ^ 2 ^ n + 1) - 1) * m ^ 2 <
        (2 ^ 2 ^ n + 1) * ArithmeticFunction.sigma 1 (m ^ 2) := by
      simpa [Nat.add_sub_cancel] using hab
    have hcard3 : 3 ≤ m.primeFactors.card :=
      card_primeFactors_ge_three hF17 hm_odd hm_pos h3_dvd_m hab'
    exact h2 n (N.factorization (2 ^ 2 ^ n + 1)) m hn2 hF hk_mod4 hm_odd hm_pos
      hnot_F_dvd_m hhalf_dvd h3_dvd_m hcard3 hab hsig_eq

end OMA.R_mse_2960850_R1_H2_R1
