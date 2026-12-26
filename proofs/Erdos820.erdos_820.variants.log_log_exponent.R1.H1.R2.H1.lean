import OMAReductions.R_Erdos820_erdos_820_variants_log_log_exponent_R1_H1_R2

-- Adapted from @bennybuoy's #285190. Keeping 0.68 in the prime-count
-- lower bound and log 4 < 1.39 allows a = 1/36 rather than 1/1000.
open Filter Finset Real

private theorem count_subproducts (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    (hk : 0 < ∏ p ∈ s, p) :
    2 ^ s.card ≤ (∏ p ∈ s, p).divisors.card := by
  rw [← card_powerset]
  apply card_le_card_of_injOn (fun t : Finset ℕ => ∏ p ∈ t, p)
  · intro t ht
    exact Nat.mem_divisors.mpr ⟨prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp ht), hk.ne'⟩
  · intro t ht u hu h
    have he := congrArg Nat.primeFactors h
    exact (Nat.primeFactors_prod (s := t) (fun p hp => hs p (mem_powerset.mp ht hp))).symm.trans
      (he.trans (Nat.primeFactors_prod (s := u) (fun p hp => hs p (mem_powerset.mp hu hp))))

private theorem small_logs (B : ℕ) :
    ∀ᶠ n : ℕ in atTop, (1000 + 1000 * B) * (log n)^2 ≤ (n : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < (1000 + 1000 * (B : ℝ))⁻¹ by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  simp only [rpow_two, rpow_one, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log (n : ℝ))),
    abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at hn
  exact (le_inv_mul_iff₀ (by positivity : (0 : ℝ) < 1000 + 1000 * B)).mp hn

theorem OMA.solution : OMA.R_Erdos820_erdos_820_variants_log_log_exponent_R1_H1_R2.H1 := by
  intro B
  refine ⟨1/36, by norm_num, frequently_atTop.mpr ?_⟩
  intro N
  obtain ⟨n, hn, hnN, hsmall⟩ := ((eventually_ge_atTop 4).and
    ((eventually_ge_atTop N).and (small_logs B))).exists
  refine ⟨4^n, hnN.trans (Nat.lt_pow_self (by decide : 1 < 4) (n := n)).le, ?_⟩
  intro E hB he
  let s := Nat.primesLE n \ E.image Nat.minFac
  have hs : ∀ p ∈ s, p.Prime := fun _ hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  let k := ∏ p ∈ s, p
  have hk : 0 < k := prod_pos fun p hp => (hs p hp).pos
  have hd : k ∣ primorial n := prod_dvd_prod_of_subset _ (Nat.primesLE n) _ sdiff_subset
  refine ⟨k, hk, (Nat.le_of_dvd (primorial_pos n) hd).trans (primorial_le_four_pow n), ?_, ?_⟩
  · intro e hem hed
    have hm : e.minFac ∈ k.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.minFac_prime (by have := he e hem; omega), dvd_trans (Nat.minFac_dvd e) hed, hk.ne'⟩
    rw [show k.primeFactors = s from Nat.primeFactors_prod hs] at hm
    exact (mem_sdiff.mp hm).2 (mem_image_of_mem _ hem)
  have hcard : (Nat.primeCounting n : ℝ) ≤ s.card + (B : ℝ) := by
    exact_mod_cast (show Nat.primeCounting n ≤ s.card + B by
      rw [← Nat.primesLE_card_eq_primeCounting]
      exact card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_image_le.trans hB) _))
  refine lt_of_lt_of_le ?_ (Nat.cast_le.mpr (count_subproducts s hs hk))
  push_cast
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl : 1 < log n := (lt_log_iff_exp_lt hn0).mpr (by linarith [exp_one_lt_three])
  have h4 : log 4 = 2 * log 2 := by convert log_pow (2 : ℝ) 2 using 1 <;> norm_num
  have hx : log ((4 : ℝ)^n) = n * log 4 := log_pow _ _
  have hxl : (n : ℝ) ≤ log ((4 : ℝ)^n) := by
    rw [hx]; nlinarith [log_two_gt_d9]
  have hxpos : 0 < log ((4 : ℝ)^n) := hn0.trans_le hxl
  have hll := log_le_log hn0 hxl
  have hlu : log (log ((4 : ℝ)^n)) ≤ 2 * log n := by
    rw [← show log ((n : ℝ)^2) = 2 * log n by simp [log_pow]]
    apply log_le_log hxpos
    rw [hx]
    nlinarith [log_two_lt_d9]
  apply (log_lt_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_pow _ 12, log_pow _ 2, log_pow _ s.card]
  push_cast
  have hl0 : 0 < log n := by linarith
  have hplus : log ((n : ℝ) + 1) ≤ 2 * log n := by
    rw [← show log ((n : ℝ)^2) = 2 * log n by simp [log_pow]]
    apply log_le_log (by positivity)
    nlinarith
  have hp := (Chebyshev.psi_ge n).trans (Chebyshev.psi_le_primeCounting_mul_log n)
  have hsq : log n ≤ (log n)^2 := by nlinarith
  have hc : (0.68 : ℝ) * n ≤ s.card * log n := by
    linarith only [hp, hplus, hsmall, hsq, hl0, hn0,
      mul_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B) (sq_nonneg (log n)),
      mul_le_mul_of_nonneg_right hcard hl0.le,
      mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg B : (0 : ℝ) ≤ B),
      mul_lt_mul_of_pos_left log_two_gt_d9 hn0]
  have hterm : 1 / 36 / log (log ((4 : ℝ)^n)) * (12 * log ((4 : ℝ)^n)) *
      log n ≤ 1.39 * (n : ℝ) / 3 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (hl0.trans_le hll)]
    have hu : log ((4 : ℝ)^n) ≤ 1.39 * n := by rw [hx]; nlinarith [log_two_lt_d9]
    linarith only [mul_le_mul_of_nonneg_right hu hl0.le,
      mul_le_mul_of_nonneg_left hll hn0.le, mul_pos hn0 hl0]
  apply lt_of_mul_lt_mul_right _ hl0.le
  have hf : log 4 ≤ 2 := by linarith [log_two_lt_d9]
  linarith only [hterm, hsq, hsmall, hn0, hc,
    mul_le_mul_of_nonneg_right hf hl0.le, mul_le_mul_of_nonneg_right hlu hl0.le,
    mul_nonneg (Nat.cast_nonneg B : (0 : ℝ) ≤ B) (sq_nonneg (log n)),
    mul_lt_mul_of_pos_left log_two_gt_d9 (show 0 < (s.card : ℝ) * log n by linarith)]
