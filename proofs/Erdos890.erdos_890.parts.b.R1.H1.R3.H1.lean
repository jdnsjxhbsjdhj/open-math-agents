import OMAReductions.R_Erdos890_erdos_890_parts_b_R1_H1_R3

open Filter Finset Real
open scoped Topology

-- Adapted from @bennybuoy's #285190. The output exponent can be arbitrarily
-- small independently of the saving d, and the factors need not be prime.
private theorem product_bound (k B : ℕ) (d ε : ℝ) (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 ⌊log (2 * (n : ℝ)) ^ B⌋₊ →
      (∏ p ∈ S, (1 + exp ((1 - d) * log (log n)) / (p : ℝ)) ^ k) ≤ exp (ε * log n) := by
  have ht : Tendsto (fun n : ℕ => log (log (n : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun t : ℝ => ((k : ℝ) * (1 + B * 2)) *
      (t * exp (-d * t))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 d hd).const_mul
      ((k : ℝ) * (1 + B * 2))
  filter_upwards [ht.eventually (hlim.eventually (gt_mem_nhds hε)),
    ht.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 : ℝ)), eventually_ge_atTop (1 : ℕ)] with n hsmall ht1 hl hn
  intro S hS
  let t := log (log (n : ℝ))
  let z := exp ((1 - d) * t)
  let y := log (2 * (n : ℝ)) ^ B
  change 2 ≤ log (n : ℝ) at hl
  change 1 ≤ t at ht1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hlow : 1 ≤ log (2 * (n : ℝ)) := by
    rw [log_mul (by norm_num) hn']
    linarith [log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]
  have hu : log (log (2 * (n : ℝ))) ≤ 2 * t := by
    have h : log (2 * (n : ℝ)) ≤ log (n : ℝ) ^ 2 := by
      rw [log_mul (by norm_num) hn']
      nlinarith [log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
    have hh := log_le_log (by linarith : 0 < log (2 * (n : ℝ))) h
    rw [log_pow] at hh
    norm_num at hh
    exact hh
  have hs : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ (1 + B * 2) * t := by
    have hh := harmonic_floor_le_one_add_log y (one_le_pow₀ hlow)
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at hh
    simp only [Rat.cast_inv, Rat.cast_natCast] at hh
    refine le_trans (sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)) (hh.trans ?_)
    · unfold y
      rw [log_pow]
      nlinarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) B)]
  calc
    _ ≤ ∏ p ∈ S, exp ((k : ℝ) * (z * (p : ℝ)⁻¹)) := by
      refine prod_le_prod (by intros; positivity) ?_
      intro p _
      rw [exp_nat_mul, ← div_eq_mul_inv]
      apply pow_le_pow_left₀ (by positivity)
      rw [add_comm]
      exact add_one_le_exp _
    _ = exp ((k : ℝ) * (z * ∑ p ∈ S, (p : ℝ)⁻¹)) := by
      rw [← exp_sum, mul_sum, mul_sum]
    _ ≤ exp ((k : ℝ) * (z * ((1 + B * 2) * t))) := by
      have hz : 0 < z := exp_pos _
      gcongr
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have he : z = exp (-d * t) * log n := by
        rw [show log (n : ℝ) = exp t from (exp_log (by linarith : 0 < log (n : ℝ))).symm,
          ← exp_add]
        unfold z
        congr 1
        ring
      rw [he]
      change (k : ℝ) * (1 + B * 2) * (t * exp (-d * t)) < ε at hsmall
      linarith only [mul_le_mul_of_nonneg_right hsmall.le (by linarith : 0 ≤ log (n : ℝ))]

theorem OMA.solution : OMA.R_Erdos890_erdos_890_parts_b_R1_H1_R3.H1 := by
  intro k B d hd _
  filter_upwards [product_bound k B d d hd hd] with n hn
  apply hn
  intro p hp
  exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, Nat.le_of_mem_primesLE hp⟩
