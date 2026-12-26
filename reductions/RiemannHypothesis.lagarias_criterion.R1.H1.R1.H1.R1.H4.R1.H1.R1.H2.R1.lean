import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Reduction R1 of `RiemannHypothesis.lagarias_criterion.R1.H1.R1.H1.R1.H4.R1.H1.R1.H2`

Derives the Mertens-Abel constant identity under RH from:
* `H1`: Unconditional Mertens' Third Theorem for the truncated prime-power harmonic sum `F y - log (log y) → γ`.
* `H2`: Integrability of `((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.theta t - t)` on `(2, ∞)` under RH.
-/

namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1

open Real Finset Filter MeasureTheory
open scoped Topology

/-- Unconditional Mertens normalization of the truncated prime-power harmonic sum. -/
def H1 : Prop :=
  let F (x : ℝ) := ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.range (Nat.log p ⌊x⌋₊),
    ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1)
  Tendsto (fun y : ℝ ↦ F y - log (log y)) atTop (𝓝 eulerMascheroniConstant)

/-- Integrability of the weighted `theta(t) - t` kernel on `(2, ∞)` under RH. -/
def H2 : Prop := RiemannHypothesis →
  IntegrableOn (fun t : ℝ => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.theta t - t)) (Set.Ioi 2)

section Helpers

private lemma euler_term_nonneg (p : ℕ) :
    0 ≤ (if p.Prime then -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) else 0) := by
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - 1 / (p : ℝ))
    linarith
  · exact le_rfl

private lemma euler_term_le_two_div_sq (p : ℕ) :
    (if p.Prime then -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) else 0) ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
  split_ifs with hp
  · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h1 : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hinv_pos : 0 < (1 - 1 / (p : ℝ))⁻¹ := inv_pos.mpr (by linarith)
    have hlog := Real.log_le_sub_one_of_pos hinv_pos
    rw [Real.log_inv] at hlog
    have halg : (1 - 1 / (p : ℝ))⁻¹ - 1 - 1 / (p : ℝ) =
        ((1 / (p : ℝ)) ^ 2) / (1 - 1 / (p : ℝ)) := by
      set x : ℝ := 1 / (p : ℝ)
      have hne1 : 1 - x ≠ 0 := by linarith
      field_simp [hne1]
      ring
    have hbound : ((1 / (p : ℝ)) ^ 2) / (1 - 1 / (p : ℝ)) ≤ 2 * ((p : ℝ) ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by linarith)]
      have : (1 / (p : ℝ)) ^ 2 = ((p : ℝ) ^ 2)⁻¹ := by rw [one_div, inv_pow]
      rw [this]
      nlinarith [inv_nonneg.mpr (sq_nonneg (p : ℝ))]
    linarith
  · positivity

private lemma summable_euler_term :
    Summable (fun p : ℕ => if p.Prime then -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) else 0) :=
  Summable.of_nonneg_of_le euler_term_nonneg euler_term_le_two_div_sq
    ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 2)

private lemma abel_identity {H : ℝ} (hH : 2 ≤ H) :
    (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - log p / (H * log H))) + H / (H * log H) =
      log (log H) + ((log 2)⁻¹ - log (log 2)) +
        ∫ t in Set.Ioc 2 H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.theta t - t) := by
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
      · rintro ⟨hle, hp⟩; have := hp.two_le; omega
      · rintro rfl; exact ⟨le_rfl, Nat.prime_two⟩
    rw [hset, Finset.sum_singleton]
    norm_num
  have hbd2 : ((2 : ℝ) * log 2)⁻¹ * Chebyshev.theta 2 = 1 / 2 := by
    rw [hθ2]; field_simp [hlog2.ne']
  have hI_theta : ∫ t in Set.Ioc (2 : ℝ) H, deriv (fun t : ℝ => (t * log t)⁻¹) t * Chebyshev.theta t =
      -∫ t in Set.Ioc (2 : ℝ) H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * Chebyshev.theta t := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have := (hderiv t (by linarith [ht.1])).deriv
    simp only [this]; ring
  rw [hsum, hbd2, hI_theta] at key
  have habel_theta : (∑ p ∈ Nat.primesLE ⌊H⌋₊, 1 / (p : ℝ)) =
      Chebyshev.theta H / (H * log H) +
        ∫ t in Set.Ioc (2 : ℝ) H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * Chebyshev.theta t := by
    rw [div_eq_inv_mul]; linarith
  have hderiv_prim : ∀ t ∈ Set.uIcc (2 : ℝ) H,
      HasDerivAt (fun t : ℝ => log (log t) - (log t)⁻¹)
        (((log t + 1) / (t ^ 2 * (log t) ^ 2)) * t) t := by
    intro t ht
    rw [Set.uIcc_of_le hH] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by positivity
    have hl : log t ≠ 0 := (Real.log_pos ht1).ne'
    have h1 : HasDerivAt (fun t : ℝ => log (log t)) (t⁻¹ / log t) t :=
      ((Real.hasDerivAt_log hl).comp t (Real.hasDerivAt_log ht0)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => (log t)⁻¹) (-(t⁻¹ / (log t) ^ 2)) t :=
      ((Real.hasDerivAt_log ht0).inv hl).congr_deriv (by ring)
    refine (h1.sub h2).congr_deriv ?_
    field_simp [ht0, hl]; ring
  have hKt_cont : ContinuousOn (fun t : ℝ => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * t) (Set.Icc 2 H) :=
    hKcont.mul continuousOn_id
  have hI_t : ∫ t in Set.Ioc (2 : ℝ) H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * t =
      (log (log H) - (log H)⁻¹) - (log (log 2) - (log 2)⁻¹) := by
    rw [← intervalIntegral.integral_of_le hH]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_prim
      (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hH]; exact hKt_cont.integrableOn_Icc)
  have hint_theta : IntegrableOn
      (fun t : ℝ => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * Chebyshev.theta t) (Set.Ioc 2 H) := by
    refine ((hKt_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).norm.mul_const (log 4)).mono' ?_ ?_
    · have := Chebyshev.theta_mono.measurable
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hl : 0 < log t := Real.log_pos (by linarith [ht.1])
      have hK0 : 0 ≤ (log t + 1) / (t ^ 2 * (log t) ^ 2) := by positivity
      have hθ0 := Chebyshev.theta_nonneg t
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 hθ0),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 ht0.le)]
      calc ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * Chebyshev.theta t
          ≤ ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (log 4 * t) :=
            mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x ht0.le) hK0
        _ = ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * t * log 4 := by ring
  have hint_t : IntegrableOn
      (fun t : ℝ => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * t) (Set.Ioc 2 H) :=
    hKt_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hI_diff : ∫ t in Set.Ioc (2 : ℝ) H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.theta t - t) =
      (∫ t in Set.Ioc (2 : ℝ) H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * Chebyshev.theta t) -
      (∫ t in Set.Ioc (2 : ℝ) H, ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * t) := by
    rw [← integral_sub hint_theta hint_t]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_; ring
  have hsum_sub : (∑ p ∈ Nat.primesLE ⌊H⌋₊, (1 / (p : ℝ) - log p / (H * log H))) =
      (∑ p ∈ Nat.primesLE ⌊H⌋₊, 1 / (p : ℝ)) - Chebyshev.theta H / (H * log H) := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Chebyshev.theta_eq_sum_primesLE]
  have hHdiv : H / (H * log H) = (log H)⁻¹ := by field_simp [hHpos.ne', hlogH.ne']
  rw [hsum_sub, hHdiv, habel_theta, hI_diff, hI_t]
  ring

private lemma log_tail_bounds {p : ℕ} (hp : p.Prime) (m : ℕ) :
    0 ≤ -log (1 - 1 / (p : ℝ)) - ∑ k ∈ range m, ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1) ∧
    -log (1 - 1 / (p : ℝ)) - ∑ k ∈ range m, ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1) ≤
      2 * ((p : ℝ) ^ (m + 1))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hx0 : 0 ≤ (1 : ℝ) / p := by positivity
  have hx_le : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
  have hx_lt : |(1 : ℝ) / p| < 1 := by rw [abs_of_nonneg hx0]; linarith
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one hx_lt
  have hrem := hs.summable.sum_add_tsum_nat_add m
  rw [hs.tsum_eq] at hrem
  have hdiff : -log (1 - 1 / (p : ℝ)) - ∑ k ∈ range m, ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1) =
      ∑' j : ℕ, ((1 : ℝ) / p) ^ (j + m + 1) / ((j + m : ℕ) + 1 : ℝ) := by
    have : ∑' j : ℕ, ((1 : ℝ) / p) ^ (j + m + 1) / ((j + m : ℕ) + 1 : ℝ) =
        ∑' j : ℕ, ((1 : ℝ) / p) ^ (j + m + 1) / (((j + m : ℕ) : ℝ) + 1) := rfl
    linarith [hrem]
  rw [hdiff]
  constructor
  · exact tsum_nonneg fun j => by positivity
  · have hgeom : HasSum (fun j : ℕ => ((1 : ℝ) / p) ^ (m + 1) * ((1 : ℝ) / p) ^ j)
        (((1 : ℝ) / p) ^ (m + 1) * (1 - 1 / (p : ℝ))⁻¹) :=
      (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left _
    have hle : (∑' j : ℕ, ((1 : ℝ) / p) ^ (j + m + 1) / ((j + m : ℕ) + 1 : ℝ)) ≤
        ∑' j : ℕ, ((1 : ℝ) / p) ^ (m + 1) * ((1 : ℝ) / p) ^ j := by
      refine Summable.tsum_le_tsum (fun j => ?_) ((hs.summable.comp_injective (add_left_injective m))) hgeom.summable
      have hpow : ((1 : ℝ) / p) ^ (j + m + 1) = ((1 : ℝ) / p) ^ (m + 1) * ((1 : ℝ) / p) ^ j := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      exact div_le_self (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) (j + m)])
    refine hle.trans ?_
    rw [hgeom.tsum_eq]
    have hinv : (1 - 1 / (p : ℝ))⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    have hpow_eq : ((1 : ℝ) / p) ^ (m + 1) = ((p : ℝ) ^ (m + 1))⁻¹ := by
      rw [one_div, inv_pow]
    rw [hpow_eq]
    nlinarith [inv_nonneg.mpr (pow_nonneg hp0.le (m + 1))]

private lemma tendsto_truncation_gap :
    Tendsto (fun y : ℝ =>
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, -log (1 - 1 / (p : ℝ))) -
      (∑ p ∈ Nat.primesLE ⌊y⌋₊, ∑ k ∈ range (Nat.log p ⌊y⌋₊), ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1)))
      atTop (𝓝 0) := by
  let tail : ℝ → ℝ := fun y =>
    2 / Real.sqrt y + 2 * ((∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹) - ∑ k ∈ range (⌊Real.sqrt y⌋₊ + 1), ((k : ℝ) ^ 2)⁻¹)
  have hsum2 : Summable (fun k : ℕ => ((k : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have htail_zero : Tendsto tail atTop (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨max b 0 ^ 2, fun y hy => ?_⟩
      have h0 : 0 ≤ max b 0 := le_max_right b 0
      exact (le_max_left b 0).trans (by rw [← Real.sqrt_sq h0]; exact Real.sqrt_le_sqrt hy)
    have h1 : Tendsto (fun y : ℝ => 2 / Real.sqrt y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    have hfloor : Tendsto (fun y : ℝ => ⌊Real.sqrt y⌋₊ + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop.comp hsqrt)
    have h2 : Tendsto (fun y : ℝ => (∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹) -
        ∑ k ∈ range (⌊Real.sqrt y⌋₊ + 1), ((k : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have hsub := (tendsto_const_nhds (x := ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹)).sub
        (hsum2.hasSum.tendsto_sum_nat.comp hfloor)
      rw [sub_self] at hsub
      exact hsub
    simpa [tail] using h1.add (h2.const_mul 2)
  refine squeeze_zero' ?_ ?_ htail_zero
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with y _
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun p hp => (log_tail_bounds (Nat.prime_of_mem_primesLE hp) _).1
  · filter_upwards [eventually_ge_atTop (4 : ℝ)] with y hy
    rw [← Finset.sum_sub_distrib]
    let S := Nat.primesLE ⌊y⌋₊
    let M := ⌊Real.sqrt y⌋₊
    let S1 := S.filter (fun p => p ≤ M)
    let S2 := S.filter (fun p => ¬ p ≤ M)
    have hpart : ∀ f : ℕ → ℝ, ∑ p ∈ S, f p = (∑ p ∈ S1, f p) + (∑ p ∈ S2, f p) :=
      fun f => (Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ M) f).symm
    rw [hpart]
    have hypos : 0 < y := by linarith
    have hS1 : ∑ p ∈ S1, (-log (1 - 1 / (p : ℝ)) -
        ∑ k ∈ range (Nat.log p ⌊y⌋₊), ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1)) ≤ 2 / Real.sqrt y := by
      have hterm : ∀ p ∈ S1, -log (1 - 1 / (p : ℝ)) -
          ∑ k ∈ range (Nat.log p ⌊y⌋₊), ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1) ≤ 2 / y := by
        intro p hp
        have hpS : p ∈ S := (mem_filter.mp hp).1
        have hpPrime := Nat.prime_of_mem_primesLE hpS
        have hlt := Nat.lt_pow_succ_log_self hpPrime.one_lt ⌊y⌋₊
        have hylt : y < (p : ℝ) ^ (Nat.log p ⌊y⌋₊ + 1) := by
          have h1 : (⌊y⌋₊ + 1 : ℝ) ≤ (p : ℝ) ^ (Nat.log p ⌊y⌋₊ + 1) := by exact_mod_cast hlt
          linarith [Nat.lt_floor_add_one y]
        refine (log_tail_bounds hpPrime _).2.trans ?_
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hypos hylt.le) (by norm_num)
      have hcard : (S1.card : ℝ) ≤ Real.sqrt y := by
        have hsub : S1 ⊆ Icc 1 M := fun p hp => by
          obtain ⟨hpS, hpM⟩ := mem_filter.mp hp
          exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hpS).pos, hpM⟩
        have h1 : S1.card ≤ M := by
          simpa using Finset.card_le_card hsub
        exact (Nat.cast_le.mpr h1).trans (Nat.floor_le (Real.sqrt_nonneg y))
      calc ∑ p ∈ S1, (-log (1 - 1 / (p : ℝ)) -
            ∑ k ∈ range (Nat.log p ⌊y⌋₊), ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1))
          ≤ ∑ _p ∈ S1, (2 / y) := Finset.sum_le_sum hterm
        _ = (S1.card : ℝ) * (2 / y) := by simp
        _ ≤ Real.sqrt y * (2 / y) := mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 / Real.sqrt y := by
          have hsq := Real.sq_sqrt hypos.le
          have hsp : 0 < Real.sqrt y := Real.sqrt_pos.mpr hypos
          field_simp [hsp.ne']
          linarith
    have hS2 : ∑ p ∈ S2, (-log (1 - 1 / (p : ℝ)) -
        ∑ k ∈ range (Nat.log p ⌊y⌋₊), ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1)) ≤
        2 * ((∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹) - ∑ k ∈ range (M + 1), ((k : ℝ) ^ 2)⁻¹) := by
      have hterm : ∀ p ∈ S2, -log (1 - 1 / (p : ℝ)) -
          ∑ k ∈ range (Nat.log p ⌊y⌋₊), ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1) ≤
          2 * ((p : ℝ) ^ 2)⁻¹ := by
        intro p hp
        have hpS : p ∈ S := (mem_filter.mp hp).1
        have hpPrime := Nat.prime_of_mem_primesLE hpS
        have hpLe := Nat.le_of_mem_primesLE hpS
        have hm1 : 1 ≤ Nat.log p ⌊y⌋₊ := Nat.log_pos hpPrime.one_lt (by omega)
        have hpow : (p : ℝ) ^ 2 ≤ (p : ℝ) ^ (Nat.log p ⌊y⌋₊ + 1) := by
          exact_mod_cast Nat.pow_le_pow_right hpPrime.pos (by omega : 2 ≤ Nat.log p ⌊y⌋₊ + 1)
        have hpPos : (0 : ℝ) < p := by exact_mod_cast hpPrime.pos
        refine (log_tail_bounds hpPrime _).2.trans ?_
        exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hpPos 2) hpow) (by norm_num)
      have hdisj : Disjoint (range (M + 1)) S2 := by
        rw [Finset.disjoint_left]
        intro p hpR hp2
        have h1 : p < M + 1 := mem_range.mp hpR
        have h2 : ¬ p ≤ M := (mem_filter.mp hp2).2
        omega
      have hunion : (∑ k ∈ range (M + 1), ((k : ℝ) ^ 2)⁻¹) + (∑ p ∈ S2, ((p : ℝ) ^ 2)⁻¹) ≤
          ∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹ := by
        rw [← Finset.sum_union hdisj]
        exact hsum2.sum_le_tsum _ (fun k _ => by positivity)
      calc ∑ p ∈ S2, (-log (1 - 1 / (p : ℝ)) -
            ∑ k ∈ range (Nat.log p ⌊y⌋₊), ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1))
          ≤ ∑ p ∈ S2, (2 * ((p : ℝ) ^ 2)⁻¹) := Finset.sum_le_sum hterm
        _ = 2 * ∑ p ∈ S2, ((p : ℝ) ^ 2)⁻¹ := by rw [← Finset.mul_sum]
        _ ≤ 2 * ((∑' k : ℕ, ((k : ℝ) ^ 2)⁻¹) - ∑ k ∈ range (M + 1), ((k : ℝ) ^ 2)⁻¹) := by linarith
    dsimp only [tail]
    linarith

end Helpers

theorem main : H1 → H2 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro hMertens hIntRH rh
  have hint := hIntRH rh
  refine ⟨?_, hint⟩
  let g : ℕ → ℝ := fun p => if p.Prime then -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) else 0
  let f : ℝ → ℝ := fun t => ((log t + 1) / (t ^ 2 * (log t) ^ 2)) * (Chebyshev.theta t - t)
  let F : ℝ → ℝ := fun x => ∑ p ∈ Nat.primesLE ⌊x⌋₊, ∑ k ∈ Finset.range (Nat.log p ⌊x⌋₊),
    ((1 : ℝ) / p) ^ (k + 1) / ((k : ℝ) + 1)
  let G : ℝ → ℝ := fun y => (∑ p ∈ Nat.primesLE ⌊y⌋₊, g p) + ((log 2)⁻¹ - log (log 2)) +
    (∫ t in Set.Ioc 2 y, f t) + (Chebyshev.theta y - y) / (y * log y)
  have hG1 : Tendsto (fun y : ℝ => ∑ p ∈ Nat.primesLE ⌊y⌋₊, g p) atTop (𝓝 (∑' p : ℕ, g p)) := by
    have hEq : ∀ y : ℝ, (∑ p ∈ Nat.primesLE ⌊y⌋₊, g p) = ∑ p ∈ range (⌊y⌋₊ + 1), g p := by
      intro y
      refine Finset.sum_subset ?_ ?_
      · intro p hp
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hp))
      · intro p hpR hpNot
        dsimp [g]
        rw [if_neg]
        intro hpr
        exact hpNot (Nat.mem_primesLE.mpr ⟨Nat.lt_succ_iff.mp (mem_range.mp hpR), hpr⟩)
    simp_rw [hEq]
    exact summable_euler_term.hasSum.tendsto_sum_nat.comp
      ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
  have hG3 : Tendsto (fun y : ℝ => ∫ t in Set.Ioc (2 : ℝ) y, f t) atTop (𝓝 (∫ t in Set.Ioi (2 : ℝ), f t)) := by
    have h0 := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (2 : ℝ) hint tendsto_id
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    exact intervalIntegral.integral_of_le hy
  have hG4 : Tendsto (fun y : ℝ => (Chebyshev.theta y - y) / (y * log y)) atTop (𝓝 0) := by
    have hbd : Tendsto (fun y : ℝ => (log 4 + 1) / log y) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    have hy0 : 0 < y := by linarith
    have hl : 0 < log y := Real.log_pos (by linarith)
    have hθ0 := Chebyshev.theta_nonneg y
    have hθle := Chebyshev.theta_le_log4_mul_x hy0.le
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hy0 hl)]
    have habs : |Chebyshev.theta y - y| ≤ (log 4 + 1) * y := by
      rw [abs_le]
      constructor <;> nlinarith
    calc |Chebyshev.theta y - y| / (y * log y)
        ≤ ((log 4 + 1) * y) / (y * log y) := div_le_div_of_nonneg_right habs (mul_pos hy0 hl).le
      _ = (log 4 + 1) / log y := by field_simp [hy0.ne', hl.ne']
  have hG_lim : Tendsto G atTop
      (𝓝 ((∑' p : ℕ, g p) + ((log 2)⁻¹ - log (log 2)) + (∫ t in Set.Ioi (2 : ℝ), f t))) := by
    simpa [G] using ((hG1.add tendsto_const_nhds).add hG3).add hG4
  have hG_eq : ∀ᶠ y : ℝ in atTop,
      G y = (∑ p ∈ Nat.primesLE ⌊y⌋₊, -log (1 - 1 / (p : ℝ))) - log (log y) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    have hy0 : 0 < y := by linarith
    have hl : 0 < log y := Real.log_pos (by linarith)
    have hab := abel_identity hy
    have hgsum : (∑ p ∈ Nat.primesLE ⌊y⌋₊, g p) =
        ∑ p ∈ Nat.primesLE ⌊y⌋₊, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp [g]
      rw [if_pos (Nat.prime_of_mem_primesLE hp)]
    have hcombine : (∑ p ∈ Nat.primesLE ⌊y⌋₊, -(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
        (∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / (p : ℝ) - log p / (y * log y))) =
        (∑ p ∈ Nat.primesLE ⌊y⌋₊, -log (1 - 1 / (p : ℝ))) - Chebyshev.theta y / (y * log y) := by
      rw [← Finset.sum_add_distrib]
      have hsub : (∑ p ∈ Nat.primesLE ⌊y⌋₊,
          (-(log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)) + (1 / (p : ℝ) - log p / (y * log y)))) =
          (∑ p ∈ Nat.primesLE ⌊y⌋₊, (-log (1 - 1 / (p : ℝ)) - log p / (y * log y))) := by
        refine Finset.sum_congr rfl fun p _ => by ring
      rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_div, ← Chebyshev.theta_eq_sum_primesLE]
    have hsplit_end : y / (y * log y) + (Chebyshev.theta y - y) / (y * log y) =
        Chebyshev.theta y / (y * log y) := by
      field_simp [hy0.ne', hl.ne']; ring
    dsimp only [G, f]
    rw [hgsum]
    linarith [hab, hcombine, hsplit_end]
  have hG_gamma : Tendsto G atTop (𝓝 eulerMascheroniConstant) := by
    have hsum : Tendsto (fun y : ℝ => (F y - log (log y)) +
        ((∑ p ∈ Nat.primesLE ⌊y⌋₊, -log (1 - 1 / (p : ℝ))) - F y)) atTop
        (𝓝 (eulerMascheroniConstant + 0)) := hMertens.add tendsto_truncation_gap
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hG_eq] with y hy
    rw [hy]
    ring
  exact tendsto_nhds_unique hG_lim hG_gamma

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
