import OMAStatements.S_mo_291186

-- Credit: @pankajarm

namespace OMA.P_mo_291186

open OMA.S_mo_291186
open Finset MeasureTheory Set
open scoped BigOperators Interval

private lemma log_two_half : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma log_two_pos : 0 < Real.log 2 := by linarith [log_two_half]

private lemma log_pos_of_two_le {t : ℝ} (ht : 2 ≤ t) : 0 < Real.log t :=
  log_two_pos.trans_le (Real.log_le_log (by norm_num) ht)

private lemma liTerm_nonneg (n : ℕ) : 0 ≤ liTerm n := by
  unfold liTerm
  positivity

private lemma liTerm_summable : Summable liTerm := by
  refine Summable.of_nonneg_of_le liTerm_nonneg ?_
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (Real.log 2)))
  intro n
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfac : (0 : ℝ) < ((n + 1).factorial : ℕ) := by exact_mod_cast Nat.factorial_pos _
  simp only [liTerm, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  apply div_le_div_of_nonneg_left (pow_nonneg log_two_pos.le _) hfac
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hn hfac.le

private lemma li_two_gt_log_two : Real.log 2 < li 2 := by
  have hsum := liTerm_summable.sum_le_tsum {0} (fun n _ => liTerm_nonneg n)
  simp only [sum_singleton] at hsum
  have hzero : liTerm 0 = Real.log 2 := by norm_num [liTerm]
  rw [hzero] at hsum
  have hl : -(1 / 2 : ℝ) < Real.log (Real.log 2) := by
    have hInv : (Real.log 2)⁻¹ < 3 / 2 := by
      rw [inv_eq_one_div, div_lt_iff₀ log_two_pos]
      linarith [Real.log_two_gt_d9]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr log_two_pos)
    rw [Real.log_inv] at hlog
    linarith
  unfold li
  rw [intervalIntegral.integral_same, add_zero]
  linarith [Real.one_half_lt_eulerMascheroniConstant]

private lemma logInvContinuous {a b : ℝ} (ha : 2 ≤ a) :
    ContinuousOn (fun t : ℝ => (Real.log t)⁻¹) (Set.Icc a b) := by
  apply ContinuousOn.inv₀
  · exact Real.continuousOn_log.mono (fun t ht => by
      have h := ht.1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith)
  · exact fun t ht => (log_pos_of_two_le (ha.trans ht.1)).ne'

private lemma logInv_integrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact logInvContinuous ha

private lemma li_difference {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    li b - li a = ∫ t in a..b, (Real.log t)⁻¹ := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (logInv_integrable le_rfl ha) (logInv_integrable ha hab)
  unfold li
  linarith

private lemma li_strictMono : StrictMonoOn li (Set.Ici 2) := by
  intro a ha b hb hab
  have hadd := li_difference ha hab.le
  have hp := intervalIntegral.integral_pos hab (logInvContinuous ha)
    (fun t ht => inv_nonneg.mpr (log_pos_of_two_le (ha.trans ht.1.le)).le)
    ⟨a, ⟨le_rfl, hab.le⟩, inv_pos.mpr (log_pos_of_two_le ha)⟩
  linarith

private lemma li_pos {x : ℝ} (hx : 2 ≤ x) : 0 < li x :=
  (log_two_pos.trans li_two_gt_log_two).trans_le (li_strictMono.monotoneOn (Set.mem_Ici.mpr (le_rfl : (2 : ℝ) ≤ 2)) hx hx)

private lemma tail_bounds {t : ℝ} (ht : 2 ≤ t) :
    0 ≤ tail t ∧ tail t ≤ (3 : ℝ) * t ^ (-3 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hsq : (3 / 4 : ℝ) * t ^ 2 ≤ t ^ 2 - 1 := by nlinarith
  have hlog := log_two_half.trans_le (Real.log_le_log (by norm_num) ht)
  have hp : 0 < t * (t ^ 2 - 1) * Real.log t := by
    apply mul_pos (mul_pos ht0 (by nlinarith)) (by linarith)
  refine ⟨inv_nonneg.mpr hp.le, ?_⟩
  rw [tail, show (-3 : ℝ) = -(3 : ℝ) by norm_num, Real.rpow_neg ht0.le,
    Real.rpow_ofNat]
  have h1 : t ^ 2 * (3 / 4) * (1 / 2) ≤ (t ^ 2 - 1) * Real.log t := by
    apply mul_le_mul _ hlog.le (by positivity) (by nlinarith)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 ht0.le
  simp only [inv_eq_one_div, mul_one_div]
  rw [div_le_div_iff₀ hp (pow_pos ht0 _)]
  nlinarith

private lemma tailMeasurable : Measurable tail := by
  unfold tail
  fun_prop

private lemma power_integrable {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t : ℝ => (3 : ℝ) * t ^ (-3 : ℝ)) (Set.Ioi x) :=
  (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1)
    (by linarith : 0 < x)).const_mul 3

private lemma tail_integrable {x : ℝ} (hx : 2 ≤ x) : IntegrableOn tail (Set.Ioi x) := by
  apply (power_integrable hx).mono' tailMeasurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rcases tail_bounds (hx.trans ht.le) with ⟨h₀, h₁⟩
  simpa [Real.norm_eq_abs, abs_of_nonneg h₀] using h₁

private lemma trivialTerm_antitone : AntitoneOn trivialTerm (Set.Ici 2) := by
  intro a ha b _ hab
  apply sub_le_sub_right
  apply setIntegral_mono_set (tail_integrable ha)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (tail_bounds (ha.trans ht.le)).1
  · exact Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hab)

private lemma trivialTerm_neg {x : ℝ} (hx : 2 ≤ x) : trivialTerm x < 0 := by
  apply lt_of_le_of_lt (trivialTerm_antitone (Set.mem_Ici.mpr (le_rfl : (2 : ℝ) ≤ 2)) hx hx)
  have h := setIntegral_mono_of_nonneg (s := Set.Ioi (2 : ℝ))
    (fun t ht => (tail_bounds ht.le).1)
    (fun t ht => (tail_bounds ht.le).2) (power_integrable le_rfl)
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1)
    (by norm_num : (0 : ℝ) < 2)] at h
  rw [show (-3 : ℝ) + 1 = -(2 : ℝ) by norm_num, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_ofNat] at h
  norm_num at h
  unfold trivialTerm
  linarith [log_two_half]

private lemma li_add_trivial_mono : MonotoneOn (fun x => li x + trivialTerm x) (Set.Ici 2) := by
  intro a ha b hb hab
  have ha' : 2 ≤ a := ha
  have ht := intervalIntegral.integral_Ioi_sub_Ioi (tail_integrable ha') hab
  have hint : IntervalIntegrable tail volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((tail_integrable ha').mono_set Set.Ioc_subset_Ioi_self)
  have hle := intervalIntegral.integral_mono_on hab hint (logInv_integrable ha' hab)
    (fun t ht => by
      have h₂ : 2 ≤ t := ha'.trans ht.1
      have h₀ : 0 < Real.log t := log_pos_of_two_le h₂
      have h₁ : (1 : ℝ) ≤ t * (t ^ 2 - 1) := by
        have hsq : (3 : ℝ) ≤ t ^ 2 - 1 := by nlinarith
        have := mul_le_mul h₂ hsq (by norm_num : (0 : ℝ) ≤ 3) (by linarith : 0 ≤ t)
        norm_num at this
        linarith
      unfold tail
      apply inv_anti₀ h₀
      simpa using mul_le_mul_of_nonneg_right h₁ h₀.le)
  have hd := li_difference ha' hab
  unfold trivialTerm
  linarith

private lemma li_add_trivial_pos {x : ℝ} (hx : 2 ≤ x) : 0 < li x + trivialTerm x := by
  have hi : 0 ≤ ∫ t in Set.Ioi x, tail t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (tail_bounds (hx.trans ht.le)).1
  have hl := li_two_gt_log_two.trans_le
    (li_strictMono.monotoneOn (Set.mem_Ici.mpr (le_rfl : (2 : ℝ) ≤ 2)) hx hx)
  unfold trivialTerm
  linarith

-- Count each positive multiple of a divisor in two orders.
private lemma moebius_div_sum {k : ℕ} (hk : 1 ≤ k) :
    (∑ n ∈ range (k + 1), (ArithmeticFunction.moebius n : ℝ) * (k / n : ℕ)) = 1 := by
  classical
  let f (m n : ℕ) : ℝ :=
    if m ≠ 0 ∧ n ∣ m then (ArithmeticFunction.moebius n : ℝ) else 0
  have hrow (m : ℕ) (hm : m ∈ range (k + 1)) :
      ∑ n ∈ range (k + 1), f m n = if m = 1 then 1 else 0 := by
    have heq : (range (k + 1)).filter (fun n => m ≠ 0 ∧ n ∣ m) = m.divisors := by
      ext d
      simp only [mem_filter, Finset.mem_range, Nat.mem_divisors]
      have hmle := Finset.mem_range.mp hm
      constructor
      · exact fun h => ⟨h.2.2, h.2.1⟩
      · rintro ⟨hd, hm0⟩
        exact ⟨by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd; omega, hm0, hd⟩
    simp only [f, ← sum_filter, heq]
    have h := congrArg (fun g : ArithmeticFunction ℝ => g m)
      ArithmeticFunction.coe_moebius_mul_coe_zeta
    simpa only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.intCoe_apply,
      ArithmeticFunction.one_apply] using h
  have hcol (n : ℕ) :
      ∑ m ∈ range (k + 1), f m n = (ArithmeticFunction.moebius n : ℝ) * (k / n : ℕ) := by
    simp only [f, ← sum_filter, sum_const, Nat.card_multiples', nsmul_eq_mul, mul_comm]
  calc
    _ = ∑ n ∈ range (k + 1), ∑ m ∈ range (k + 1), f m n := sum_congr rfl fun n _ => (hcol n).symm
    _ = ∑ m ∈ range (k + 1), ∑ n ∈ range (k + 1), f m n := sum_comm
    _ = 1 := by
      rw [sum_congr rfl hrow]
      have h1 : 1 ∈ range (k + 1) := Finset.mem_range.mpr (by omega)
      simp [h1]

private lemma moebius_weightSum_nonneg (k : ℕ) :
    0 ≤ ∑ n ∈ Ico 2 (k + 1), -muWeight n := by
  by_cases hk : 1 ≤ k
  · have hdiv := moebius_div_sum hk
    rw [Finset.range_eq_Ico,
      sum_eq_sum_Ico_succ_bot (show 0 < k + 1 by omega),
      sum_eq_sum_Ico_succ_bot (show 1 < k + 1 by omega)] at hdiv
    norm_num at hdiv
    have hfloor (n : ℕ) (hn : 2 ≤ n) :
        0 ≤ (k : ℝ) / n - (k / n : ℕ) ∧ (k : ℝ) / n - (k / n : ℕ) ≤ 1 := by
      have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      refine ⟨sub_nonneg.mpr Nat.cast_div_le, ?_⟩
      have h := Nat.mod_add_div k n
      have hcast : (k % n : ℕ) + (n : ℝ) * (k / n : ℕ) = (k : ℝ) := by exact_mod_cast h
      have hmod : ((k % n : ℕ) : ℝ) ≤ n := by
        exact_mod_cast (Nat.mod_lt k (show 0 < n by omega)).le
      apply sub_le_iff_le_add.mpr
      apply (div_le_iff₀ hn').mpr
      nlinarith
    have hsum : (∑ n ∈ Ico 2 (k + 1),
        (ArithmeticFunction.moebius n : ℝ) * ((k : ℝ) / n - (k / n : ℕ))) ≤ (k : ℝ) - 1 := by
      calc
        _ ≤ ∑ n ∈ Ico 2 (k + 1), (1 : ℝ) := by
          apply sum_le_sum
          intro n hn
          obtain ⟨h₀, h₁⟩ := hfloor n (mem_Ico.mp hn).1
          have hm : (ArithmeticFunction.moebius n : ℝ) ≤ 1 := by
            exact_mod_cast (abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := n))).2
          exact (mul_le_mul_of_nonneg_right hm h₀).trans (by simpa using h₁)
        _ = (k : ℝ) - 1 := by
          rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico]
          have hnat : k + 1 - 2 = k - 1 := by omega
          rw [hnat, Nat.cast_sub hk]
          norm_num
    have hsum' : (k : ℝ) * (∑ n ∈ Ico 2 (k + 1), muWeight n) ≤ 0 := by
      simp only [mul_sub, sum_sub_distrib] at hsum
      have heq : (∑ n ∈ Ico 2 (k + 1), (ArithmeticFunction.moebius n : ℝ) *
          ((k : ℝ) / n)) = (k : ℝ) * (∑ n ∈ Ico 2 (k + 1), muWeight n) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        unfold muWeight
        ring
      rw [heq] at hsum
      linarith
    have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    rw [sum_neg_distrib, neg_nonneg]
    exact nonpos_of_mul_nonpos_right hsum' hk'
  · have hempty : Finset.Ico 2 (k + 1) = ∅ := Finset.Ico_eq_empty (by omega)
    simp [hempty]

private noncomputable def weightSum (k : ℕ) : ℝ :=
  ∑ n ∈ Ico 2 (k + 1), -muWeight n

private lemma weight_two : -muWeight 2 = 1 / 2 := by
  norm_num [muWeight, ArithmeticFunction.moebius_apply_prime Nat.prime_two]

private lemma weightSum_two : weightSum 2 = 1 / 2 := by
  have h : Finset.Ico (2 : ℕ) 3 = {2} := by decide
  simpa [weightSum, h] using weight_two

-- Summation by parts transfers the sign of the weight sums to decreasing factors.
private lemma weighted_parts (w : ℕ → ℝ) (k : ℕ) (hk : 2 ≤ k) :
    ∑ n ∈ Ico 2 (k + 1), -muWeight n * w n =
      weightSum k * w k + ∑ n ∈ Ico 2 k, weightSum n * (w n - w (n + 1)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h : Finset.Ico (2 : ℕ) 3 = {2} := by decide
    simp [weightSum, h]
  | succ k hk ih =>
    rw [sum_Ico_succ_top (by omega : 2 ≤ k + 1), ih, sum_Ico_succ_top hk]
    have hp : weightSum (k + 1) = weightSum k - muWeight (k + 1) := by
      unfold weightSum
      rw [sum_Ico_succ_top (by omega : 2 ≤ k + 1)]
      ring
    rw [hp]
    ring

private lemma weighted_nonneg (w : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (hw : 0 ≤ w k) (hm : ∀ i, 2 ≤ i → i < k → w (i + 1) ≤ w i) :
    0 ≤ ∑ n ∈ Ico 2 (k + 1), -muWeight n * w n := by
  rw [weighted_parts w k hk]
  apply add_nonneg (mul_nonneg (moebius_weightSum_nonneg k) hw)
  exact sum_nonneg fun i hi =>
    mul_nonneg (moebius_weightSum_nonneg i) (sub_nonneg.mpr (hm i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2))

private lemma weighted_pos (w : ℕ → ℝ) {k : ℕ} (hk : 2 ≤ k)
    (hw : 0 < w k) (hm : ∀ i, 2 ≤ i → i < k → w (i + 1) < w i) :
    0 < ∑ n ∈ Ico 2 (k + 1), -muWeight n * w n := by
  rw [weighted_parts w k hk]
  rcases eq_or_lt_of_le hk with rfl | h
  · simp only [Ico_self, sum_empty, add_zero, weightSum_two]
    positivity
  · apply add_pos_of_nonneg_of_pos (mul_nonneg (moebius_weightSum_nonneg k) hw.le)
    apply sum_pos'
    · exact fun i hi => mul_nonneg (moebius_weightSum_nonneg i)
        (sub_nonneg.mpr (hm i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2).le)
    · exact ⟨2, mem_Ico.mpr ⟨le_rfl, h⟩,
        mul_pos (by rw [weightSum_two]; norm_num) (sub_pos.mpr (hm 2 le_rfl h))⟩

private lemma root_two_le {x : ℝ} (hx : 1 < x) {n : ℕ}
    (hn : 1 ≤ n) (hcut : n ≤ cutoff x) : 2 ≤ root x n := by
  have hp : 0 < x := zero_lt_one.trans hx
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : (n : ℝ) ≤ Real.log x / Real.log 2 := by
    exact (Nat.le_floor_iff' (by omega : n ≠ 0)).mp hcut
  have hprod := (le_div_iff₀ log_two_pos).mp hlog
  have hpos : 0 < root x n := Real.rpow_pos_of_pos hp _
  apply (Real.log_le_log_iff (by norm_num) hpos).mp
  rw [root, Real.log_rpow hp, inv_mul_eq_div]
  apply (le_div_iff₀ hn').mpr
  linarith [mul_comm (Real.log 2) (n : ℝ)]

private lemma root_strict_decrease {x : ℝ} (hx : 1 < x) {i : ℕ} (hi : 1 ≤ i) :
    root x (i + 1) < root x i := by
  unfold root
  apply Real.rpow_lt_rpow_of_exponent_lt hx
  have hi' : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  rw [Nat.cast_add, Nat.cast_one]
  exact inv_strictAnti₀ hi' (by linarith)

private lemma root_eq_sqrt (x : ℝ) : root x 2 = Real.sqrt x := by
  rw [root, Real.sqrt_eq_rpow, one_div]
  norm_num

private lemma primePowerTerm_pos {x : ℝ} (hx : 1 < x) (hk : 2 ≤ cutoff x) :
    0 < primePowerTerm x := by
  apply weighted_pos (fun i => li (root x i)) hk
  · exact li_pos (root_two_le hx (by omega) le_rfl)
  · intro i hi hik
    have h₁ := root_two_le hx (n := i) (by omega) hik.le
    have h₂ := root_two_le hx (n := i + 1) (by omega) (by omega)
    exact li_strictMono h₂ h₁ (root_strict_decrease hx (by omega))

private lemma correction_lt_primePowerTerm {x : ℝ} (hx : 1 < x) (hk : 2 ≤ cutoff x) :
    correction x < primePowerTerm x := by
  have hx2 : 2 ≤ x := by
    have h := root_two_le hx (n := 1) le_rfl (by omega)
    simpa [root] using h
  let w (i : ℕ) := li (root x i) + trivialTerm (root x i)
  have hw : 0 ≤ w (cutoff x) := by
    have h := root_two_le hx (n := cutoff x) (by omega) le_rfl
    exact (li_add_trivial_pos h).le
  have hm : ∀ i, 2 ≤ i → i < cutoff x → w (i + 1) ≤ w i := by
    intro i hi hik
    have h₁ := root_two_le hx (n := i) (by omega) hik.le
    have h₂ := root_two_le hx (n := i + 1) (by omega) (by omega)
    have hr := (root_strict_decrease hx (i := i) (by omega)).le
    exact li_add_trivial_mono h₂ h₁ hr
  have h := weighted_nonneg w hk hw hm
  have hsum : (∑ i ∈ Ico 2 (cutoff x + 1), muWeight i * trivialTerm (root x i)) ≤
      primePowerTerm x := by
    simp only [w, mul_add, sum_add_distrib, neg_mul, sum_neg_distrib] at h
    simp only [primePowerTerm, neg_mul, sum_neg_distrib]
    linarith only [h]
  have hweight : muWeight 1 = 1 := by simp [muWeight]
  have hroot : root x 1 = x := by simp [root]
  unfold correction
  rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < cutoff x + 1), hweight, hroot, one_mul]
  exact (add_lt_of_neg_left _ (trivialTerm_neg hx2)).trans_le hsum

lemma no_opposite_signs : ¬ (∃ x : ℝ, 1 < x ∧ li x - piCount x ≠ 0 ∧
    primePowerTerm x ≠ 0 ∧ F x < 0 ∧ 0 < V x) := by
  rintro ⟨x, hx, _, hR, hF, hV⟩
  have hk : 2 ≤ cutoff x := by
    by_contra! h
    apply hR
    unfold primePowerTerm
    rw [Finset.Ico_eq_empty (by omega), sum_empty]
  have hli : 0 < li (Real.sqrt x) := by
    rw [← root_eq_sqrt]
    exact li_pos (root_two_le hx (by omega) hk)
  have hD : li x - piCount x < 0 := by
    by_contra! h
    exact hF.not_ge (div_nonneg hli.le h)
  have hRp := primePowerTerm_pos hx hk
  have hC := correction_lt_primePowerTerm hx hk
  unfold V at hV
  have hV' := (lt_div_iff₀ hRp).mp (by linarith : 1 < (li x - piCount x + correction x) / primePowerTerm x)
  linarith

end OMA.P_mo_291186

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291186.main) :=
  OMA.P_mo_291186.no_opposite_signs
