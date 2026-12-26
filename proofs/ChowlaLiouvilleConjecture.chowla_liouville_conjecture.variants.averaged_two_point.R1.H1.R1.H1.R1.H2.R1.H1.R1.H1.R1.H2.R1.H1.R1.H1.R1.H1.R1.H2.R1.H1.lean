import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Integers in [X, 2X] with no prime factor in [P, Q], bounded without a sieve weight.

Write G for the integers up to N = floor (2X) with no prime factor in [P, Q]. The set G is
closed under divisors. The identity log n = sum over d | n of the von Mangoldt function and the
Chebyshev bound psi (y) <= c y give: sum over G of log n <= c N * (sum over G of 1 / m).
The reciprocal sum is at most the Euler product over the primes up to N outside [P, Q]. The
Mertens bounds (upper for N and P, lower for Q) make this at most a constant times
log N * log P / log Q. Division by log X completes the proof.

The Euler product estimates (sum_log_prime_divisors_le_log to eulerProduct_one_le) are
excerpted from OpenAI LongGapsBetweenPrimes, Apache License, Version 2.0
(http://www.apache.org/licenses/LICENSE-2.0), through the accepted proof of
Green46.green_46.variants.lower.R3.H2.R1.H2, which holds a full copy of the license text. That
excerpt is used here as it stands. The lemma log_le_eulerProduct_floor is a modified version of
log_le_eulerProduct_one from the same source.
-/

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1

noncomputable section

/-- The logarithms of distinct prime divisors sum to at most `log n`. -/
lemma sum_log_prime_divisors_le_log {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (∑ p ∈ N.primesLE, if p ∣ n then Real.log p else 0) ≤ Real.log n := by
  have hfilter : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2, h.2, hn.ne'⟩,
      fun h => ⟨⟨(Nat.le_of_dvd hn h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
  rw [← Finset.sum_filter, hfilter, ← Real.log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  apply Real.log_le_log
  · exact Finset.prod_pos fun p hp =>
      Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

/-- An elementary upper bound for the logarithmically weighted prime harmonic sum. -/
theorem sum_prime_log_div_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ N.primesLE, Real.log p / p) ≤ Real.log N + Real.log 4 := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcount (p : ℕ) (_hp : p ∈ N.primesLE) :
      (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
    simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
      (Nat.sub_one_lt_floor ((N : ℝ) / p)).le
  have hsum : (∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) * Real.log p) ≤
      (N : ℝ) * Real.log N := by
    calc
      _ = ∑ p ∈ N.primesLE, ∑ n ∈ Finset.range N,
          if p ∣ n + 1 then Real.log p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Nat.card_multiples N p, ← Finset.sum_boole]
        simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ = ∑ n ∈ Finset.range N, ∑ p ∈ N.primesLE,
          if p ∣ n + 1 then Real.log p else 0 := Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.range N, Real.log N := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN : n + 1 ≤ N := by simpa using Finset.mem_range.mp hn
        exact (sum_log_prime_divisors_le_log (by omega : 0 < n + 1) hnN).trans
          (Real.log_le_log (by positivity) (by exact_mod_cast hnN))
      _ = (N : ℝ) * Real.log N := by simp
  have hlower : (N : ℝ) * (∑ p ∈ N.primesLE, Real.log p / p) -
      Chebyshev.theta N ≤ (N : ℝ) * Real.log N := by
    apply le_trans _ hsum
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have h := mul_le_mul_of_nonneg_right (hcount p hp)
      (Nat.mem_primesLE.mp hp).2.log_pos.le
    calc
      (N : ℝ) * (Real.log p / p) - Real.log p =
        ((N : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ _ := h
  have htheta := Chebyshev.theta_le_log4_mul_x hNr.le
  apply (mul_le_mul_iff_right₀ hNr).mp
  nlinarith

/-- The finite Euler product over primes at most N. -/
def eulerProduct (N : ℕ) (σ : ℝ) : ℝ :=
  ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-σ))⁻¹

/-- The multiplicative weight `n ↦ n ^ (-σ)`. -/
def natPowerHom (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' a b := by
    simp only [Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The weighted sum over smooth numbers is bounded by the finite Euler product. -/
lemma sum_smooth_le_eulerProduct {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ∈ (N + 1).smoothNumbers) :
    (∑ n ∈ S, (n : ℝ) ^ (-σ)) ≤ eulerProduct N σ := by
  classical
  have hprime {p : ℕ} (hp : p.Prime) : ‖natPowerHom σ p‖ < 1 := by
    change ‖(p : ℝ) ^ (-σ)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hσ)
  have hsum :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := natPowerHom σ) hprime (N + 1)).2
  rw [← Finset.sum_subtype_of_mem _ hS]
  exact sum_le_hasSum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hsum

/-- The elementary zeta-function bound obtained by integrating t^(-σ). -/
theorem tsum_succ_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hexp : -σ < -1 := neg_lt_neg hσ
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Ici 1) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have htail := AntitoneOn.tsum_comp_add_le_integral 1 (by simpa using hanti)
    (integrableOn_Ioi_rpow_of_lt hexp (by norm_num))
    (fun x hx => Real.rpow_nonneg (le_of_lt (lt_trans (by norm_num) hx)) _)
  rw [integral_Ioi_rpow_of_lt hexp (by norm_num), Nat.cast_one, Real.one_rpow,
    show -σ + 1 = -(σ - 1) by ring, neg_div_neg_eq] at htail
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hexp)
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]
  apply add_le_add le_rfl
  simpa only [Nat.cast_add, Nat.cast_one] using htail

/-- For `σ > 1`, the finite Euler product is at most `1 + 1 / (σ - 1)`. -/
lemma eulerProduct_le_zeta_bound {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    eulerProduct N σ ≤ 1 + 1 / (σ - 1) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have ht := Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ (-σ))
    ((N + 1).smoothNumbers) (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) hs
  have hseries := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := natPowerHom σ) (fun {p} hp => by
      change ‖(p : ℝ) ^ (-σ)‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
        (by linarith)) (N + 1)).2
  change HasSum (fun n : (N + 1).smoothNumbers => (n.val : ℝ) ^ (-σ))
    (eulerProduct N σ) at hseries
  rw [hseries.tsum_eq] at ht
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith : -σ ≠ 0), zero_add] at ht
  simp only [Nat.cast_add, Nat.cast_one] at ht
  exact ht.trans (tsum_succ_rpow_le hσ)

/-- Compare an Euler factor at exponent one with its shift by `r`. -/
lemma euler_factor_comparison {p r : ℝ} (hp : 2 ≤ p) (hr : 0 ≤ r) :
    (1 - p ^ (-(1 : ℝ)))⁻¹ ≤
      (1 - p ^ (-(1 + r)))⁻¹ * Real.exp (2 * r * Real.log p / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hden : 0 < 1 - p ^ (-(1 + r)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  have hlog : 0 ≤ r * Real.log p := mul_nonneg hr (Real.log_pos hp1).le
  have hpow : 1 - p ^ (-r) ≤ r * Real.log p := by
    rw [Real.rpow_def_of_pos hp0]
    have h := Real.add_one_le_exp (Real.log p * -r)
    nlinarith
  rw [Real.rpow_neg_one, ← div_eq_inv_mul]
  apply (le_div_iff₀ hden).mpr
  rw [← div_eq_inv_mul]
  calc
    (1 - p ^ (-(1 + r))) / (1 - p⁻¹) =
        1 + (1 - p ^ (-r)) / (p - 1) := by
      rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one]
      field_simp
      ring
    _ ≤ 1 + (r * Real.log p) / (p - 1) :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hpow hpm.le)
    _ ≤ 1 + 2 * r * Real.log p / p := by
      apply add_le_add le_rfl
      apply (div_le_div_iff₀ hpm hp0).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) hlog]
    _ ≤ Real.exp (2 * r * Real.log p / p) := by
      simpa [add_comm] using Real.add_one_le_exp (2 * r * Real.log p / p)

/-- Moving the Euler product to the right of its pole has bounded cost. -/
theorem eulerProduct_comparison (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    eulerProduct N 1 ≤ eulerProduct N (1 + r) *
      Real.exp (2 * r * ∑ p ∈ N.primesLE, Real.log p / p) := by
  unfold eulerProduct
  calc
    _ ≤ ∏ p ∈ N.primesLE,
        (1 - (p : ℝ) ^ (-(1 + r)))⁻¹ * Real.exp (2 * r * Real.log p / p) := by
      apply Finset.prod_le_prod
      · intro p hp
        apply inv_nonneg.mpr
        apply sub_nonneg.mpr
        exact (Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt)
          (by norm_num : -(1 : ℝ) < 0)).le
      · intro p hp
        exact euler_factor_comparison
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le) hr
    _ = _ := by
      simp_rw [mul_div_assoc]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]

/-- An explicit weak Mertens upper bound, sufficient throughout the proof. -/
theorem eulerProduct_one_le {N : ℕ} (hN : 2 ≤ N) :
    eulerProduct N 1 ≤ Real.exp 6 * (1 + Real.log N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog4 : Real.log 4 ≤ 2 * Real.log N := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by norm_num : (0 : ℝ) < 4)
        (show (4 : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith)
  have hsum : (∑ p ∈ N.primesLE, Real.log p / p) ≤ 3 * Real.log N := by
    linarith [sum_prime_log_div_le (by omega : 1 ≤ N)]
  have hcost : 2 * (Real.log N)⁻¹ * (∑ p ∈ N.primesLE, Real.log p / p) ≤ 6 := by
    calc
      _ ≤ 2 * (Real.log N)⁻¹ * (3 * Real.log N) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 6 := by field_simp; norm_num
  have hzeta : eulerProduct N (1 + (Real.log N)⁻¹) ≤ 1 + Real.log N := by
    simpa using eulerProduct_le_zeta_bound
      (lt_add_of_pos_right 1 (inv_pos.mpr hlog)) N
  calc
    _ ≤ eulerProduct N (1 + (Real.log N)⁻¹) *
        Real.exp (2 * (Real.log N)⁻¹ * ∑ p ∈ N.primesLE, Real.log p / p) :=
      eulerProduct_comparison N (inv_nonneg.mpr hlog.le)
    _ ≤ (1 + Real.log N) * Real.exp 6 :=
      mul_le_mul hzeta (Real.exp_le_exp.mpr hcost) (Real.exp_nonneg _) (by positivity)
    _ = _ := mul_comm _ _

/-- The finite Euler product at exponent one is at least the logarithm. -/
theorem log_le_eulerProduct_floor (Q : ℝ) (hQ : 0 ≤ Q) : Real.log Q ≤ eulerProduct ⌊Q⌋₊ 1 := by
  have h := sum_smooth_le_eulerProduct (N := ⌊Q⌋₊) (by norm_num : (0 : ℝ) < 1)
    (Finset.Icc 1 ⌊Q⌋₊) (fun n hn => Nat.mem_smoothNumbers_of_lt
      (by have := Finset.mem_Icc.mp hn; omega)
      (by have := Finset.mem_Icc.mp hn; omega))
  have hlog := log_le_harmonic_floor Q hQ
  rw [harmonic_eq_sum_Icc] at hlog
  simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hlog
  simp only [Real.rpow_neg_one] at h
  exact hlog.trans h

/-- Euler product at exponent one over a finite set. -/
def W (s : Finset ℕ) : ℝ := ∏ p ∈ s, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹

lemma factor_ge_one {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ := by
  have h2 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h3 : (p : ℝ) ^ (-(1 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h2 (by norm_num)
  have h4 : 0 ≤ (p : ℝ) ^ (-(1 : ℝ)) := by positivity
  exact (one_le_inv₀ (by linarith)).mpr (by linarith)

lemma W_ge_one {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) : 1 ≤ W s := by
  unfold W
  exact Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
    (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    (fun p hp => factor_ge_one (hs p hp))

lemma W_mono {s t : Finset ℕ} (hst : s ⊆ t) (ht : ∀ p ∈ t, p.Prime) : W s ≤ W t := by
  have h1 : W (t \ s) * W s = W t := Finset.prod_sdiff hst
  have h2 : 1 ≤ W (t \ s) := W_ge_one fun p hp => ht p (Finset.mem_sdiff.mp hp).1
  have h3 : 1 ≤ W s := W_ge_one fun p hp => ht p (hst hp)
  nlinarith

/-- Reciprocal sum over integers whose prime factors lie in s. -/
lemma sum_inv_le_W (s S : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hS : ∀ n ∈ S, n ∈ Nat.factoredNumbers s) :
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤ W s := by
  classical
  have hprime {p : ℕ} (hp : p.Prime) : ‖natPowerHom 1 p‖ < 1 := by
    change ‖(p : ℝ) ^ (-(1 : ℝ))‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by norm_num)
  have hsum := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f := natPowerHom 1) hprime s).2
  rw [Finset.filter_true_of_mem hs] at hsum
  have h1 : (∑ n ∈ S, (n : ℝ)⁻¹) = ∑ n ∈ S, natPowerHom 1 n := by
    refine Finset.sum_congr rfl fun n _ => ?_
    change _ = (n : ℝ) ^ (-(1 : ℝ))
    rw [Real.rpow_neg_one]
  rw [h1, ← Finset.sum_subtype_of_mem _ hS]
  exact sum_le_hasSum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hsum

open ArithmeticFunction in
/-- Weighted count: for a set of integers up to N closed under divisors, the sum of the
logarithms is at most a constant times N times the sum of the reciprocals. -/
lemma sum_log_le (N : ℕ) (G : Finset ℕ) (hG : G ⊆ Finset.Icc 1 N)
    (hdiv : ∀ n ∈ G, ∀ m, m ∣ n → m ∈ G) :
    ∑ n ∈ G, Real.log n ≤ (Real.log 4 + 4) * N * ∑ m ∈ G, (m : ℝ)⁻¹ := by
  classical
  have h1 : ∀ n ∈ G, Real.log n = ∑ m ∈ G, if m ∣ n then Λ (n / m) else 0 := by
    intro n hn
    have hn0 : n ≠ 0 := by have := Finset.mem_Icc.mp (hG hn); omega
    rw [← Finset.sum_filter]
    have h2 : G.filter (fun m => m ∣ n) = n.divisors := by
      ext m
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2, hn0⟩, fun h => ⟨hdiv n hn m h.1, h.1⟩⟩
    rw [h2, Nat.sum_div_divisors n (fun d => Λ d), vonMangoldt_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm0 : 0 < m := (Finset.mem_Icc.mp (hG hm)).1
  rw [← Finset.sum_filter]
  have h3 : ∑ n ∈ G.filter (fun n => m ∣ n), Λ (n / m) ≤ Chebyshev.psi ((N / m : ℕ) : ℝ) := by
    unfold Chebyshev.psi
    rw [Nat.floor_natCast]
    rw [← Finset.sum_image (s := G.filter (fun n => m ∣ n)) (g := fun n => n / m)
      (f := fun d => Λ d)]
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => vonMangoldt_nonneg)
      intro d hd
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hnG, hmn⟩ := Finset.mem_filter.mp hn
      have hnI := Finset.mem_Icc.mp (hG hnG)
      exact Finset.mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hmn) hm0,
        Nat.div_le_div_right hnI.2⟩
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have hab' : a / m = b / m := hab
      rw [← Nat.div_mul_cancel ha', ← Nat.div_mul_cancel hb', hab']
  refine h3.trans ((Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)).trans ?_)
  have h4 : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := Nat.cast_div_le
  have h5 : 0 ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  calc (Real.log 4 + 4) * ((N / m : ℕ) : ℝ) ≤ (Real.log 4 + 4) * ((N : ℝ) / m) :=
        mul_le_mul_of_nonneg_left h4 h5
    _ = _ := by rw [div_eq_mul_inv]; ring

/-- Upper bound for the Euler product that skips the primes in [P, Q]. -/
lemma W_skip_le (N : ℕ) (P Q : ℝ) (hP : 2 ≤ P) (hPQ : P ≤ Q) (hQN : ⌊Q⌋₊ ≤ N) :
    W (N.primesLE.filter (fun p : ℕ => ¬ (P ≤ p ∧ (p : ℝ) ≤ Q))) * Real.log Q ≤
      Real.exp 6 * (1 + Real.log N) * (Real.exp 6 * (1 + Real.log P)) := by
  classical
  set s := N.primesLE.filter (fun p : ℕ => ¬ (P ≤ p ∧ (p : ℝ) ≤ Q)) with hs
  set mid := N.primesLE.filter (fun p : ℕ => P ≤ p ∧ (p : ℝ) ≤ Q) with hmid
  have hpr : ∀ (M : ℕ), ∀ p ∈ M.primesLE, p.Prime := fun M p hp => (Nat.mem_primesLE.mp hp).2
  have hP2 : 2 ≤ ⌊P⌋₊ := Nat.le_floor (by exact_mod_cast hP)
  have hPQf : ⌊P⌋₊ ≤ ⌊Q⌋₊ := Nat.floor_le_floor hPQ
  have hN2 : 2 ≤ N := by omega
  have h1 : W mid * W s = W N.primesLE := Finset.prod_filter_mul_prod_filter_not _ _ _
  have hs1 : 1 ≤ W s := W_ge_one fun p hp => hpr N p (Finset.mem_filter.mp hp).1
  have hm1 : 1 ≤ W mid := W_ge_one fun p hp => hpr N p (Finset.mem_filter.mp hp).1
  have hP1 : 1 ≤ W ⌊P⌋₊.primesLE := W_ge_one (hpr _)
  have hN1 : 1 ≤ W N.primesLE := W_ge_one (hpr _)
  have h2 : W ⌊Q⌋₊.primesLE ≤ W mid * W ⌊P⌋₊.primesLE := by
    have h3 : W (⌊Q⌋₊.primesLE.filter (fun p : ℕ => P ≤ p)) *
        W (⌊Q⌋₊.primesLE.filter (fun p : ℕ => ¬ P ≤ p)) = W ⌊Q⌋₊.primesLE :=
      Finset.prod_filter_mul_prod_filter_not _ _ _
    rw [← h3]
    refine mul_le_mul (W_mono ?_ ?_) (W_mono ?_ (hpr _)) ?_ (by linarith)
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp3, hp4⟩ := Nat.mem_primesLE.mp hp1
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hp3.trans hQN, hp4⟩, hp2,
        (Nat.le_floor_iff (by linarith)).mp hp3⟩
    · exact fun p hp => hpr N p (Finset.mem_filter.mp hp).1
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (not_le.mp hp2).le, (Nat.mem_primesLE.mp hp1).2⟩
    · have := W_ge_one (s := ⌊Q⌋₊.primesLE.filter (fun p : ℕ => ¬ P ≤ p))
        fun p hp => hpr _ p (Finset.mem_filter.mp hp).1
      linarith
  have h4 : Real.log Q ≤ W ⌊Q⌋₊.primesLE := log_le_eulerProduct_floor Q (by linarith)
  have h5 : W N.primesLE ≤ Real.exp 6 * (1 + Real.log N) := eulerProduct_one_le hN2
  have h6 : W ⌊P⌋₊.primesLE ≤ Real.exp 6 * (1 + Real.log P) := by
    refine (eulerProduct_one_le hP2).trans ?_
    have : Real.log (⌊P⌋₊ : ℝ) ≤ Real.log P :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊P⌋₊)) (Nat.floor_le (by linarith))
    have h7 := Real.exp_pos 6
    nlinarith
  calc W s * Real.log Q ≤ W s * (W mid * W ⌊P⌋₊.primesLE) :=
        mul_le_mul_of_nonneg_left (h4.trans h2) (by linarith)
    _ = W N.primesLE * W ⌊P⌋₊.primesLE := by rw [← h1]; ring
    _ ≤ _ := mul_le_mul h5 h6 (by linarith) (by linarith)

/-- Elementary upper bound for the integers in [X, 2X] without a prime factor in [P, Q]. -/
theorem sieve_core (X P Q : ℝ) (hX : 3 ≤ X) (hP : 2 ≤ P) (hPQ : P ≤ Q)
    (hQ : Q ≤ Real.exp (Real.sqrt (Real.log X))) (T : Finset ℕ)
    (hT : ∀ n ∈ T, X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧ ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ p ∧ (p : ℝ) ≤ Q) :
    (T.card : ℝ) ≤ (18 * (Real.log 4 + 4) * Real.exp 6 * Real.exp 6) * X *
      (Real.log P / Real.log Q) := by
  classical
  have hL1 : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hQX : Q ≤ X := by
    refine hQ.trans ?_
    calc Real.exp (Real.sqrt (Real.log X)) ≤ Real.exp (Real.log X) := by
          apply Real.exp_le_exp.mpr
          rw [Real.sqrt_le_left (by linarith)]
          nlinarith
      _ = X := Real.exp_log (by linarith)
  set N := ⌊2 * X⌋₊ with hN
  have hN2 : (N : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have hQN : ⌊Q⌋₊ ≤ N := Nat.floor_le_floor (by linarith)
  set G := (Finset.Icc 1 N).filter
    (fun n : ℕ => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ p ∧ (p : ℝ) ≤ Q) with hG
  have hTG : T ⊆ G := by
    intro n hn
    obtain ⟨h1, h2, h3⟩ := hT n hn
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, Nat.le_floor h2⟩, h3⟩
    have : (0 : ℝ) < n := by linarith
    exact_mod_cast this
  have hdiv : ∀ n ∈ G, ∀ m, m ∣ n → m ∈ G := by
    intro n hn m hm
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
    have h3 := Finset.mem_Icc.mp h1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_dvd_of_pos hm h3.1, (Nat.le_of_dvd h3.1 hm).trans h3.2⟩, ?_⟩
    rintro ⟨p, hp, hpm, hp2⟩
    exact h2 ⟨p, hp, hpm.trans hm, hp2⟩
  have hstep := sum_log_le N G (Finset.filter_subset _ _) hdiv
  set s := N.primesLE.filter (fun p : ℕ => ¬ (P ≤ p ∧ (p : ℝ) ≤ Q)) with hs
  have hinv : ∑ m ∈ G, (m : ℝ)⁻¹ ≤ W s := by
    refine sum_inv_le_W s G (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2) ?_
    intro n hn
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
    have h3 := Finset.mem_Icc.mp h1
    refine Nat.mem_factoredNumbers_iff_forall_le.mpr ⟨by omega, fun p hpn hp hpd => ?_⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpn.trans h3.2, hp⟩,
      fun h => h2 ⟨p, hp, hpd, h⟩⟩
  have hlow : (T.card : ℝ) * Real.log X ≤ ∑ n ∈ G, Real.log n := by
    calc (T.card : ℝ) * Real.log X = ∑ n ∈ T, Real.log X := by simp
      _ ≤ ∑ n ∈ T, Real.log n := Finset.sum_le_sum fun n hn =>
          Real.log_le_log (by linarith) (hT n hn).1
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hTG
          (fun n _ _ => Real.log_natCast_nonneg n)
  have hW := W_skip_le N P Q hP hPQ hQN
  have hl2 := Real.log_two_gt_d9
  have hlP : 1 / 2 ≤ Real.log P := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hP
    linarith
  have hlQ : 0 < Real.log Q := by
    have := Real.log_le_log (by linarith : 0 < P) hPQ
    linarith
  have hlN : 1 + Real.log N ≤ 3 * Real.log X := by
    have h1 : Real.log N ≤ Real.log (2 * X) := by
      refine Real.log_le_log ?_ hN2
      have : 1 ≤ N := Nat.le_floor (by push_cast; linarith)
      exact_mod_cast this
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    linarith [Real.log_two_lt_d9]
  set c := Real.log 4 + 4 with hc
  have hc0 : 0 < c := by
    have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    linarith
  set E := Real.exp 6 with hE
  have hE0 : 0 < E := Real.exp_pos 6
  have hW2 : W s * Real.log Q ≤ E * (3 * Real.log X) * (E * (3 * Real.log P)) := by
    refine hW.trans ?_
    have hN0 : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
    gcongr
    linarith
  have hS0 : 0 ≤ ∑ m ∈ G, (m : ℝ)⁻¹ := Finset.sum_nonneg fun _ _ => by positivity
  have h1 : (T.card : ℝ) * Real.log X ≤ c * (2 * X) * W s := by
    refine (hlow.trans hstep).trans ?_
    gcongr
  have h2 : ((T.card : ℝ) * Real.log Q) * Real.log X ≤
      (18 * c * E * E * X * Real.log P) * Real.log X := by
    calc ((T.card : ℝ) * Real.log Q) * Real.log X = ((T.card : ℝ) * Real.log X) * Real.log Q := by
          ring
      _ ≤ (c * (2 * X) * W s) * Real.log Q := mul_le_mul_of_nonneg_right h1 hlQ.le
      _ = c * (2 * X) * (W s * Real.log Q) := by ring
      _ ≤ c * (2 * X) * (E * (3 * Real.log X) * (E * (3 * Real.log P))) :=
          mul_le_mul_of_nonneg_left hW2 (by positivity)
      _ = _ := by ring
  have h3 := le_of_mul_le_mul_right h2 (by linarith)
  rw [← mul_div_assoc, le_div_iff₀ hlQ]
  exact h3

end

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  refine ⟨18 * (Real.log 4 + 4) * Real.exp 6 * Real.exp 6, ?_, 3, ?_⟩
  · have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    positivity
  intro X P Q hX hP hPQ hQ
  refine OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1.sieve_core X P Q hX hP hPQ hQ _ ?_
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hn
  obtain ⟨h3, h4⟩ := Finset.mem_Icc.mp h1
  exact ⟨Nat.ceil_le.mp h3, (Nat.le_floor_iff (by linarith)).mp h4, h2⟩
