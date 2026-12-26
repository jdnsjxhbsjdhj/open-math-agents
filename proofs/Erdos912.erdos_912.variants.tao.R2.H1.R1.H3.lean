import OMAReductions.R_Erdos912_erdos_912_variants_tao_R2_H1_R1

/-! Bound the sum by integrating a count of positive integers against a Gaussian density. -/

open MeasureTheory Finset Filter

private lemma gaussian_count (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    (∑ k ∈ Icc 1 n, (1 - Real.exp (-1 * (a / k) ^ 2))) ≤ a * Real.sqrt Real.pi := by
  classical
  let g := fun x : ℝ => 2 * x * Real.exp (-1 * x ^ 2)
  let f := fun k : ℕ => (Set.Ioc 0 (a / k)).indicator g
  have cg : Continuous g := by unfold g; fun_prop
  have hi (k : ℕ) : IntegrableOn (f k) (Set.Ioi 0) := by
    have h : Integrable (f k) := (integrable_indicator_iff measurableSet_Ioc).2
      (cg.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    exact h.integrableOn
  have he (k : ℕ) : (∫ x in Set.Ioi 0, f k x) = 1 - Real.exp (-1 * (a / k) ^ 2) := by
    unfold f
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right
      Set.Ioc_subset_Ioi_self, ← intervalIntegral.integral_of_le (by positivity : 0 ≤ a / k)]
    have hd (x : ℝ) : HasDerivAt (fun y : ℝ => -Real.exp (-1 * y ^ 2)) (g x) x := by
      convert ((((hasDerivAt_id' x).pow 2).const_mul (-1)).exp.neg) using 1 <;> try rfl
      unfold g
      simp only [Pi.pow_apply]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      (cg.intervalIntegrable _ _)]
    simp
    <;> ring
  simp_rw [← he]
  rw [← integral_finsetSum _ (fun k _ => hi k)]
  calc
    _ ≤ ∫ x in Set.Ioi (0 : ℝ), (2 * a) * Real.exp (-1 * x ^ 2) := by
      apply setIntegral_mono_on (integrable_finsetSum _ (fun k _ => hi k))
        (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul (2 * a)).integrableOn)
        measurableSet_Ioi
      intro x hx
      change 0 < x at hx
      let s := (Icc 1 n).filter fun k : ℕ => x ∈ Set.Ioc 0 (a / k)
      have hs : s ⊆ Icc 1 ⌊a / x⌋₊ := by
        intro k hk
        obtain ⟨hk, h⟩ := mem_filter.mp hk
        have hk1 := (mem_Icc.mp hk).1
        refine mem_Icc.mpr ⟨hk1, Nat.le_floor ((le_div_iff₀ hx).2 ?_)⟩
        rw [mul_comm]
        exact (le_div_iff₀ (by exact_mod_cast hk1 : (0 : ℝ) < k)).1 h.2
      have hc : (s.card : ℝ) ≤ a / x := by
        have h := card_le_card hs
        simp [Nat.card_Icc] at h
        exact le_trans (by exact_mod_cast h) (Nat.floor_le (by positivity : 0 ≤ a / x))
      have hsum : (∑ k ∈ Icc 1 n, f k x) = ∑ _k ∈ s, g x := by
        rw [← sum_subset (show s ⊆ Icc 1 n from filter_subset _ _) (by
          intro k hk hks
          exact Set.indicator_of_notMem (fun h => hks (mem_filter.mpr ⟨hk, h⟩)) g)]
        exact sum_congr rfl fun k hk => Set.indicator_of_mem (mem_filter.mp hk).2 g
      rw [hsum, sum_const, nsmul_eq_mul]
      change (s.card : ℝ) * g x ≤ _
      unfold g
      nlinarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hx).1 hc)
        (Real.exp_pos (-1 * x ^ 2)).le]
    _ = _ := by rw [integral_const_mul, integral_gaussian_Ioi, div_one]; ring

theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R2_H1_R1.H3 := by
  intro δ hδ
  filter_upwards [eventually_gt_atTop 1] with n hn
  have hl := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast hn)
  let t := (n : ℝ) / Real.log n
  have ht : 0 ≤ t := by unfold t; positivity
  have h := gaussian_count n (Real.sqrt 2 * Real.sqrt t) (by positivity)
  have he (k : ℕ) : -1 * (Real.sqrt 2 * Real.sqrt t / k) ^ 2 =
      -(2 * (n : ℝ)) / (Real.log n * (k : ℝ)^2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt ht]
    unfold t
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  simp_rw [he] at h
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc] at h
  simp only [Nat.add_sub_cancel] at h
  rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply h.trans
  change _ ≤ _ * Real.sqrt t
  nlinarith [mul_nonneg hδ.le (Real.sqrt_nonneg t)]
