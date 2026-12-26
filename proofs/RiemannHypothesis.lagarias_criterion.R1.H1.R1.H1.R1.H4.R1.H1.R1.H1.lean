import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open Real Finset MeasureTheory

theorem OMA.solution : OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
  intro H hH
  have hHpos : (0 : ℝ) < H := by linarith
  have hlogH : 0 < log H := Real.log_pos (by linarith)
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hderiv : ∀ t : ℝ, 1 < t →
      HasDerivAt (fun t : ℝ => (t * log t)⁻¹)
        (-((log t + 1) / (t ^ 2 * (log t) ^ 2))) t := by
    intro t ht
    have ht0 : t ≠ 0 := by positivity
    have hl : log t ≠ 0 := (Real.log_pos ht).ne'
    have h1 : HasDerivAt (fun t : ℝ => t * log t) (1 * log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
    have h2 := h1.inv (mul_ne_zero ht0 hl)
    refine h2.congr_deriv ?_
    field_simp
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) H, DifferentiableAt ℝ (fun t : ℝ => (t * log t)⁻¹) t :=
    fun t ht => (hderiv t (by linarith [ht.1])).differentiableAt
  have hKcont : ContinuousOn (fun t : ℝ => (log t + 1) / (t ^ 2 * (log t) ^ 2)) (Set.Icc 2 H) := by
    intro t ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by positivity
    have hl : log t ≠ 0 := (Real.log_pos ht1).ne'
    have : t ^ 2 * (log t) ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 ht0) (pow_ne_zero 2 hl)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hint : IntegrableOn (deriv fun t : ℝ => (t * log t)⁻¹) (Set.Icc 2 H) := by
    refine (hKcont.neg.integrableOn_Icc).congr_fun (fun t ht => ?_) measurableSet_Icc
    exact (hderiv t (by linarith [ht.1])).deriv.symm
  have key := sum_mul_eq_sub_sub_integral_mul
    (fun n : ℕ => if n.Prime then log (n : ℝ) else 0) (by norm_num : (0 : ℝ) ≤ 2) hH hdiff hint
  have hθ : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, (if k.Prime then log (k : ℝ) else 0) = Chebyshev.theta t := by
    intro t
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  simp only [hθ] at key
  have hfloor2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have h2mem : 2 ∈ Nat.primesLE ⌊H⌋₊ := by
    rw [Nat.mem_primesLE]
    exact ⟨Nat.le_floor (by exact_mod_cast hH), Nat.prime_two⟩
  have hprimes_split : (Ioc ⌊(2 : ℝ)⌋₊ ⌊H⌋₊).filter Nat.Prime = (Nat.primesLE ⌊H⌋₊).erase 2 := by
    ext p
    rw [hfloor2]
    by_cases hp : p.Prime
    · have hp2 : 2 ≤ p := hp.two_le
      simp only [mem_filter, mem_Ioc, mem_erase, Nat.mem_primesLE, hp, and_true]
      omega
    · simp [Nat.mem_primesLE, hp]
  have hsum : ∑ k ∈ Ioc ⌊(2 : ℝ)⌋₊ ⌊H⌋₊, ((k : ℝ) * log (k : ℝ))⁻¹ * (if k.Prime then log (k : ℝ) else 0) =
      (∑ p ∈ Nat.primesLE ⌊H⌋₊, 1 / (p : ℝ)) - 1 / 2 := by
    have h1 : ∑ k ∈ Ioc ⌊(2 : ℝ)⌋₊ ⌊H⌋₊, ((k : ℝ) * log (k : ℝ))⁻¹ * (if k.Prime then log (k : ℝ) else 0) =
        ∑ p ∈ (Ioc ⌊(2 : ℝ)⌋₊ ⌊H⌋₊).filter Nat.Prime, 1 / (p : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · have hk1 : (1 : ℝ) < k := by exact_mod_cast hk.one_lt
        have hl : log (k : ℝ) ≠ 0 := (Real.log_pos hk1).ne'
        have hk0 : (k : ℝ) ≠ 0 := by positivity
        field_simp
      · simp
    rw [h1, hprimes_split]
    have her := Finset.add_sum_erase (Nat.primesLE ⌊H⌋₊) (fun p : ℕ => 1 / (p : ℝ)) h2mem
    simp only [Nat.cast_ofNat] at her
    linarith
  have hθ2 : Chebyshev.theta 2 = log 2 := by
    rw [Chebyshev.theta_eq_sum_primesLE]
    have hset : Nat.primesLE ⌊(2 : ℝ)⌋₊ = {2} := by
      rw [hfloor2]
      ext p
      simp only [Nat.mem_primesLE, mem_singleton]
      constructor
      · rintro ⟨hle, hp⟩
        have := hp.two_le
        omega
      · rintro rfl
        exact ⟨le_rfl, Nat.prime_two⟩
    rw [hset, Finset.sum_singleton]
    norm_num
  have hbd2 : ((2 : ℝ) * log 2)⁻¹ * Chebyshev.theta 2 = 1 / 2 := by
    rw [hθ2]
    field_simp [hlog2.ne']
  have hI_theta : ∫ t in Set.Ioc (2 : ℝ) H, deriv (fun t : ℝ => (t * log t)⁻¹) t * Chebyshev.theta t =
      -∫ t in Set.Ioc (2 : ℝ) H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * Chebyshev.theta t := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have := (hderiv t (by linarith [ht.1])).deriv
    simp only [this]
    ring
  rw [hsum, hbd2, hI_theta] at key
  have habel_theta : (∑ p ∈ Nat.primesLE ⌊H⌋₊, 1 / (p : ℝ)) =
      Chebyshev.theta H / (H * log H) +
        ∫ t in Set.Ioc (2 : ℝ) H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * Chebyshev.theta t := by
    rw [div_eq_inv_mul]
    linarith
  have hderiv_prim : ∀ t ∈ Set.uIcc (2 : ℝ) H,
      HasDerivAt (fun t : ℝ => log (log t) - (log t)⁻¹)
        (((log t + 1) / (t ^ 2 * (log t) ^ 2)) * t) t := by
    intro t ht
    rw [Set.uIcc_of_le hH] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by positivity
    have hl : log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 : HasDerivAt (fun t : ℝ => log (log t)) (t⁻¹ / log t) t :=
      (Real.hasDerivAt_log hl).comp t (Real.hasDerivAt_log ht0) |> fun h =>
        h.congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => (log t)⁻¹) (-(t⁻¹ / (log t) ^ 2)) t :=
      ((Real.hasDerivAt_log ht0).inv hl).congr_deriv (by ring)
    refine (h1.sub h2).congr_deriv ?_
    field_simp [ht0, hl]
    ring
  have hKt_cont : ContinuousOn (fun t : ℝ => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * t) (Set.Icc 2 H) :=
    hKcont.mul continuousOn_id
  have hI_t : ∫ t in Set.Ioc (2 : ℝ) H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * t =
      (log (log H) - (log H)⁻¹) - (log (log 2) - (log 2)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hH]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prim
      (by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hH]
        exact hKt_cont.integrableOn_Icc)
  have hint_theta : IntegrableOn
      (fun t : ℝ => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * Chebyshev.theta t) (Set.Ioc 2 H) := by
    have hbound : ∀ t ∈ Set.Ioc (2 : ℝ) H,
        ‖((log t + 1) / (t ^ 2 * (log t) ^ 2)) * Chebyshev.theta t‖ ≤
          ‖((log t + 1) / (t ^ 2 * (log t) ^ 2)) * t‖ * log 4 := by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hl : 0 < log t := Real.log_pos (by linarith [ht.1])
      have hK0 : 0 ≤ (log t + 1) / (t ^ 2 * (log t) ^ 2) := by positivity
      have hθ0 := Chebyshev.theta_nonneg t
      have hθle := Chebyshev.theta_le_log4_mul_x ht0.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 hθ0),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 ht0.le)]
      calc ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * Chebyshev.theta t
          ≤ ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (log 4 * t) :=
            mul_le_mul_of_nonneg_left hθle hK0
        _ = ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * t * log 4 := by ring
    refine ((hKt_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).norm.mul_const (log 4)).mono' ?_ ?_
    · have hmeas : Measurable (fun t : ℝ => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * Chebyshev.theta t) := by
        have := Chebyshev.theta_mono.measurable
        fun_prop
      exact hmeas.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hbound t ht
  have hint_t : IntegrableOn
      (fun t : ℝ => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * t) (Set.Ioc 2 H) :=
    hKt_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hI_diff : ∫ t in Set.Ioc (2 : ℝ) H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.theta t - t) =
      (∫ t in Set.Ioc (2 : ℝ) H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * Chebyshev.theta t) -
      (∫ t in Set.Ioc (2 : ℝ) H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * t) := by
    rw [← integral_sub hint_theta hint_t]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
    ring
  have hsum_sub : (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - log p / (H * log H))) =
      (∑ p ∈ Nat.primesLE ⌊H⌋₊, 1 / (p : ℝ)) - Chebyshev.theta H / (H * log H) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Chebyshev.theta_eq_sum_primesLE]
  have hHdiv : H / (H * log H) = (log H)⁻¹ := by
    field_simp [hHpos.ne', hlogH.ne']
  rw [hsum_sub, hHdiv, habel_theta, hI_diff, hI_t]
  ring
