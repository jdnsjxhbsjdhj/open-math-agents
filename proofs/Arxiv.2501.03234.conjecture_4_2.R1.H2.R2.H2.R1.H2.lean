import OMAReductions.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H2_R1
import Mathlib

-- Proof of Arxiv.2501.03234.conjecture_4_2.R1.H2.R2.H2.R1.H2
-- Credit: @bigdegenenergy

/-!
Cotangent-to-tangent reciprocity lower bound for `1 <= K < M`.
Combines Euler's beta-integral for cotangent (via `tendsto_logDeriv_euler_cot_sub` and
dominated convergence on `(0, 1)`) with a telescoping polynomial identity.
-/

namespace OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H2_R1_H2

open Finset Set Filter MeasureTheory Topology

private noncomputable def betaKernel (q a : ℕ) (x : ℝ) : ℝ :=
  (x ^ (a - 1) - x ^ (q - a - 1)) / (1 - x ^ q)

private noncomputable def smoothKernel (q a : ℕ) (x : ℝ) : ℝ :=
  (x ^ (a - 1) * ∑ i ∈ range (q - 2 * a), x ^ i) / (∑ r ∈ range q, x ^ r)

private theorem geom_sum_one_sub (x : ℝ) (n : ℕ) :
    (1 - x) * ∑ i ∈ range n, x ^ i = 1 - x ^ n := by
  have h := geom_sum_mul x n
  linear_combination -h

private theorem betaKernel_eq_smoothKernel {q a : ℕ} (ha : 0 < a) (h2a : 2 * a ≤ q)
    {x : ℝ} (hx : x ≠ 1) :
    betaKernel q a x = smoothKernel q a x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx.symm
  unfold betaKernel smoothKernel
  have hden : 1 - x ^ q = (1 - x) * ∑ r ∈ range q, x ^ r := (geom_sum_one_sub x q).symm
  have hnum : x ^ (a - 1) - x ^ (q - a - 1) =
      (1 - x) * (x ^ (a - 1) * ∑ i ∈ range (q - 2 * a), x ^ i) := by
    have hpow : x ^ (a - 1) * x ^ (q - 2 * a) = x ^ (q - a - 1) := by
      rw [← pow_add]; congr 1; omega
    calc
      x ^ (a - 1) - x ^ (q - a - 1)
          = x ^ (a - 1) * (1 - x ^ (q - 2 * a)) := by rw [mul_sub, mul_one, hpow]
      _ = x ^ (a - 1) * ((1 - x) * ∑ i ∈ range (q - 2 * a), x ^ i) := by
            rw [geom_sum_one_sub]
      _ = (1 - x) * (x ^ (a - 1) * ∑ i ∈ range (q - 2 * a), x ^ i) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ h1x]

private theorem smoothKernel_continuousOn {q a : ℕ} (hq : 0 < q) :
    ContinuousOn (smoothKernel q a) (Icc 0 1) := by
  unfold smoothKernel
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro x hx
    have hge : (1 : ℝ) ≤ ∑ r ∈ range q, x ^ r := by
      have h0 : 0 ∈ range q := mem_range.mpr hq
      have hnn : ∀ r ∈ range q, (0 : ℝ) ≤ x ^ r := fun r _ => pow_nonneg hx.1 r
      have hle := single_le_sum hnn h0
      simpa using hle
    linarith

private theorem betaKernel_intervalIntegrable_le {q a : ℕ} (ha : 0 < a) (h2a : 2 * a ≤ q) :
    IntervalIntegrable (betaKernel q a) volume 0 1 := by
  have hq : 0 < q := by omega
  have hint : IntervalIntegrable (smoothKernel q a) volume 0 1 :=
    (smoothKernel_continuousOn (a := a) hq).intervalIntegrable_of_Icc (by norm_num)
  apply hint.congr_ae
  have hne : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
    rw [ae_iff]
    simp
  filter_upwards [ae_restrict_of_ae hne] with x hx
  exact (betaKernel_eq_smoothKernel ha h2a hx).symm

private theorem betaKernel_symm {q a : ℕ} (ha : a ≤ q) (x : ℝ) :
    betaKernel q (q - a) x = -betaKernel q a x := by
  unfold betaKernel
  have hsub : q - (q - a) - 1 = a - 1 := by omega
  rw [hsub]
  ring

private theorem betaKernel_intervalIntegrable {q a : ℕ} (ha : 0 < a) (haq : a < q) :
    IntervalIntegrable (betaKernel q a) volume 0 1 := by
  by_cases h2a : 2 * a ≤ q
  · exact betaKernel_intervalIntegrable_le ha h2a
  · have h2a' : 2 * (q - a) ≤ q := by omega
    have hneg := (betaKernel_intervalIntegrable_le (q := q) (a := q - a) (by omega) h2a').neg
    refine hneg.congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [Pi.neg_apply, betaKernel_symm haq.le x, neg_neg]

private theorem complex_div_mem_integerComplement {q a : ℕ} (ha : 0 < a) (haq : a < q) :
    ((a : ℂ) / (q : ℂ)) ∈ Complex.integerComplement := by
  intro h
  rcases h with ⟨k, hk⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hk' : ((k : ℝ) : ℂ) = (((a : ℝ) / (q : ℝ) : ℝ) : ℂ) := by push_cast; exact hk
  have hre : (k : ℝ) = (a : ℝ) / (q : ℝ) := Complex.ofReal_injective hk'
  have h1 : (k : ℝ) * (q : ℝ) = (a : ℝ) := by
    have := (eq_div_iff (ne_of_gt hqR)).mp hre
    linarith
  have h2 : k * (q : ℤ) = (a : ℤ) := by exact_mod_cast h1
  have hkpos : 0 < k := by
    by_contra hc
    have hle : k ≤ 0 := by omega
    have : k * (q : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (by omega)
    omega
  have hkge : (q : ℤ) ≤ k * (q : ℤ) := by nlinarith
  omega

private theorem prefix_sum_shift (x : ℂ) (N : ℕ) :
    ∑ n ∈ range (N + 1), (1 / (x + (n : ℂ)) + 1 / (x - ((n : ℂ) + 1))) =
      1 / x + (∑ j ∈ range N, (1 / (x - ((j : ℂ) + 1)) + 1 / (x + ((j : ℂ) + 1)))) +
        1 / (x - ((N : ℂ) + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    push_cast
    ring

private theorem tendsto_inv_sub_nat (x : ℂ) :
    Tendsto (fun N : ℕ => (1 : ℂ) / (x - ((N : ℂ) + 1))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (‖x‖ + 1 / ε)
  refine ⟨M, fun N hN => ?_⟩
  rw [dist_zero_right, one_div, norm_inv]
  have hNR : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hnorm : 1 / ε < ‖x - ((N : ℂ) + 1)‖ := by
    have htri : ‖((N : ℂ) + 1)‖ - ‖x‖ ≤ ‖x - ((N : ℂ) + 1)‖ := by
      have := norm_sub_norm_le ((N : ℂ) + 1) x
      rwa [norm_sub_rev] at this
    have hNnorm : ‖((N : ℂ) + 1)‖ = (N : ℝ) + 1 := by
      rw [show ((N : ℂ) + 1) = (((N : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hpos : 0 < ‖x - ((N : ℂ) + 1)‖ := lt_trans (by positivity) hnorm
  rw [inv_lt_comm₀ hpos hε]
  simpa [one_div] using hnorm

private theorem euler_cot_integral_le {q a : ℕ} (ha : 0 < a) (h2a : 2 * a ≤ q) :
    ∫ x in (0 : ℝ)..1, betaKernel q a x =
      (Real.pi / (q : ℝ)) * Real.cot (Real.pi * (a : ℝ) / (q : ℝ)) := by
  have hq : 0 < q := by omega
  have haq : a < q := by omega
  let F : ℕ → ℝ → ℝ := fun n x => x ^ (n * q + a - 1) - x ^ (n * q + q - a - 1)
  have hgeom_pt : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun n => F n x) (betaKernel q a x) := by
    intro x hx
    have hx0 : 0 ≤ x := hx.1.le
    have hxq : 0 ≤ x ^ q := pow_nonneg hx0 q
    have hxq1 : x ^ q < 1 := pow_lt_one₀ hx0 hx.2 (Nat.ne_of_gt hq)
    have hgs := hasSum_geometric_of_lt_one hxq hxq1
    have hmul := hgs.mul_left (x ^ (a - 1) - x ^ (q - a - 1))
    have hfun : (fun n => F n x) = fun n => (x ^ (a - 1) - x ^ (q - a - 1)) * (x ^ q) ^ n := by
      ext n
      dsimp [F]
      rw [sub_mul, ← pow_mul, ← pow_add, ← pow_add]
      have hqn : q * n = n * q := Nat.mul_comm q n
      have e1 : a - 1 + q * n = n * q + a - 1 := by omega
      have e2 : q - a - 1 + q * n = n * q + q - a - 1 := by omega
      rw [e1, e2]
    have hlim : betaKernel q a x = (x ^ (a - 1) - x ^ (q - a - 1)) * (1 - x ^ q)⁻¹ := by
      unfold betaKernel; ring
    rwa [hfun, hlim]
  have hF_nn : ∀ n, ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ F n x := by
    intro n x hx
    dsimp [F]
    have hle : n * q + a - 1 ≤ n * q + q - a - 1 := by omega
    exact sub_nonneg.mpr (pow_le_pow_of_le_one hx.1.le hx.2.le hle)
  have hIoo_ae : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 := by
    have hne : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with x hx hmem
    rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hmem
    exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hx⟩
  have hhasSum : HasSum (fun n => ∫ x in (0 : ℝ)..1, F n x)
      (∫ x in (0 : ℝ)..1, betaKernel q a x) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence (bound := F)
    · intro n
      exact (Continuous.sub (continuous_pow _) (continuous_pow _)).aestronglyMeasurable
    · intro n
      filter_upwards [hIoo_ae] with x hx hmem
      have hnn := hF_nn n x (hx hmem)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    · filter_upwards [hIoo_ae] with x hx hmem
      exact (hgeom_pt x (hx hmem)).summable
    · apply (betaKernel_intervalIntegrable_le ha h2a).congr_ae
      filter_upwards [ae_restrict_of_ae hIoo_ae, ae_restrict_mem measurableSet_uIoc] with x hx hmem
      exact ((hgeom_pt x (hx hmem)).tsum_eq).symm
    · filter_upwards [hIoo_ae] with x hx hmem
      exact hgeom_pt x (hx hmem)
  have hint_F : ∀ n : ℕ, ∫ x in (0 : ℝ)..1, F n x =
      1 / ((n * q + a : ℕ) : ℝ) - 1 / ((n * q + q - a : ℕ) : ℝ) := by
    intro n
    dsimp [F]
    rw [intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable 0 1)
      ((continuous_pow _).intervalIntegrable 0 1), integral_pow, integral_pow]
    have h1 : n * q + a - 1 + 1 = n * q + a := by omega
    have h2 : n * q + q - a - 1 + 1 = n * q + q - a := by omega
    have h1R : ((n * q + a - 1 : ℕ) : ℝ) + 1 = ((n * q + a : ℕ) : ℝ) := by exact_mod_cast h1
    have h2R : ((n * q + q - a - 1 : ℕ) : ℝ) + 1 = ((n * q + q - a : ℕ) : ℝ) := by exact_mod_cast h2
    rw [h1, h2, h1R, h2R]
    simp [one_pow, zero_pow (show n * q + a ≠ 0 by omega),
      zero_pow (show n * q + q - a ≠ 0 by omega)]
  have htend_real : Tendsto (fun N : ℕ =>
      ∑ n ∈ range (N + 1), (1 / ((n * q + a : ℕ) : ℝ) - 1 / ((n * q + q - a : ℕ) : ℝ)))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, betaKernel q a x)) := by
    have h1 := hhasSum.tendsto_sum_nat
    simp_rw [hint_F] at h1
    exact h1.comp (tendsto_add_atTop_nat 1)
  have htend_C1 : Tendsto (fun N : ℕ =>
      ∑ n ∈ range (N + 1),
        ((1 / ((n * q + a : ℕ) : ℝ) - 1 / ((n * q + q - a : ℕ) : ℝ) : ℝ) : ℂ))
      atTop (𝓝 ((∫ x in (0 : ℝ)..1, betaKernel q a x : ℝ) : ℂ)) := by
    have hcomp := (Complex.continuous_ofReal.tendsto _).comp htend_real
    simpa [Function.comp_def, Complex.ofReal_sum] using hcomp
  set x₀ : ℂ := (a : ℂ) / (q : ℂ)
  have hx₀ : x₀ ∈ Complex.integerComplement := complex_div_mem_integerComplement ha haq
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have htermC : ∀ n : ℕ,
      ((1 / ((n * q + a : ℕ) : ℝ) - 1 / ((n * q + q - a : ℕ) : ℝ) : ℝ) : ℂ) =
      (1 / (q : ℂ)) * (1 / (x₀ + (n : ℂ)) + 1 / (x₀ - ((n : ℂ) + 1))) := by
    intro n
    have hsub : ((n * q + q - a : ℕ) : ℂ) = (n : ℂ) * (q : ℂ) + (q : ℂ) - (a : ℂ) := by
      have hle : a ≤ n * q + q := by omega
      rw [Nat.cast_sub hle]; push_cast; ring
    have hadd : ((n * q + a : ℕ) : ℂ) = (n : ℂ) * (q : ℂ) + (a : ℂ) := by push_cast; ring
    have hd1 : (n : ℂ) * (q : ℂ) + (a : ℂ) ≠ 0 := by
      rw [← hadd]; exact Nat.cast_ne_zero.mpr (by omega)
    have hd2 : (n : ℂ) * (q : ℂ) + (q : ℂ) - (a : ℂ) ≠ 0 := by
      rw [← hsub]; exact Nat.cast_ne_zero.mpr (by omega)
    have hpos : x₀ + (n : ℂ) = ((n : ℂ) * (q : ℂ) + (a : ℂ)) / (q : ℂ) := by
      dsimp [x₀]; field_simp [hqC]; ring
    have hneg : x₀ - ((n : ℂ) + 1) = -(((n : ℂ) * (q : ℂ) + (q : ℂ) - (a : ℂ)) / (q : ℂ)) := by
      dsimp [x₀]; field_simp [hqC]; ring
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    rw [hadd, hsub, hpos, hneg]
    field_simp [hqC, hd1, hd2]
    ring
  have htend_C2 : Tendsto (fun N : ℕ =>
      ∑ n ∈ range (N + 1),
        ((1 / ((n * q + a : ℕ) : ℝ) - 1 / ((n * q + q - a : ℕ) : ℝ) : ℝ) : ℂ))
      atTop (𝓝 ((1 / (q : ℂ)) * ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x₀)))) := by
    simp_rw [htermC, ← mul_sum, prefix_sum_shift]
    have hcot := tendsto_logDeriv_euler_cot_sub hx₀
    have htail := tendsto_inv_sub_nat x₀
    have hsum := ((tendsto_const_nhds (x := (1 : ℂ) / x₀)).add hcot).add htail
    have hlim : (1 : ℂ) / x₀ + ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x₀) - 1 / x₀) + 0 =
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x₀) := by ring
    rw [hlim] at hsum
    exact hsum.const_mul (1 / (q : ℂ))
  have heqC := tendsto_nhds_unique htend_C1 htend_C2
  apply Complex.ofReal_injective
  rw [heqC]
  have hcot_cast : (Real.cot (Real.pi * (a : ℝ) / (q : ℝ)) : ℂ) =
      Complex.cot ((Real.pi : ℂ) * x₀) := by
    rw [Real.cot_eq_cos_div_sin, Complex.cot]
    simp only [Complex.ofReal_div, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_mul,
      Complex.ofReal_natCast, x₀]
    congr 2 <;> ring
  rw [Complex.ofReal_mul, Complex.ofReal_div, hcot_cast]
  push_cast
  ring

private theorem cot_pi_sub (x : ℝ) : Real.cot (Real.pi - x) = -Real.cot x := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub, neg_div, ← Real.cot_eq_cos_div_sin]

private theorem euler_cot_integral {q a : ℕ} (ha : 0 < a) (haq : a < q) :
    ∫ x in (0 : ℝ)..1, betaKernel q a x =
      (Real.pi / (q : ℝ)) * Real.cot (Real.pi * (a : ℝ) / (q : ℝ)) := by
  by_cases h2a : 2 * a ≤ q
  · exact euler_cot_integral_le ha h2a
  · have h2a' : 2 * (q - a) ≤ q := by omega
    have h := euler_cot_integral_le (q := q) (a := q - a) (by omega) h2a'
    have hsym : ∫ x in (0 : ℝ)..1, betaKernel q (q - a) x =
        -(∫ x in (0 : ℝ)..1, betaKernel q a x) := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x _
      exact betaKernel_symm haq.le x
    have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : Real.pi * ((q - a : ℕ) : ℝ) / (q : ℝ) = Real.pi - Real.pi * (a : ℝ) / (q : ℝ) := by
      rw [Nat.cast_sub haq.le]; field_simp [hqR]
    rw [hsym, harg, cot_pi_sub] at h
    linarith

private def resStep (m k b s : ℕ) : ℕ := (k * s + b) % m
private def quotStep (m k b s : ℕ) : ℕ := (k * s + b) / m

private theorem resStep_lt {m k b s : ℕ} (hm : 0 < m) : resStep m k b s < m :=
  Nat.mod_lt _ hm

private theorem resStep_succ {m k b s : ℕ} (hm : 0 < m) (hk : k < m) :
    resStep m k b (s + 1) =
      if m ≤ resStep m k b s + k then resStep m k b s + k - m else resStep m k b s + k := by
  unfold resStep
  have hr : (k * s + b) % m < m := Nat.mod_lt _ hm
  have he : k * (s + 1) + b = (k * s + b) % m + k + m * ((k * s + b) / m) := by
    have hmd := Nat.mod_add_div (k * s + b) m
    calc
      k * (s + 1) + b = (k * s + b) + k := by ring
      _ = ((k * s + b) % m + m * ((k * s + b) / m)) + k := by rw [hmd]
      _ = (k * s + b) % m + k + m * ((k * s + b) / m) := by ring
  rw [he, Nat.add_mul_mod_self_left]
  split_ifs with h
  · calc
      ((k * s + b) % m + k) % m = (((k * s + b) % m + k - m) + m) % m := by congr 1; omega
      _ = (k * s + b) % m + k - m := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private theorem quotStep_succ {m k b s : ℕ} (hm : 0 < m) (hk : k < m) :
    quotStep m k b (s + 1) =
      if m ≤ resStep m k b s + k then quotStep m k b s + 1 else quotStep m k b s := by
  unfold quotStep resStep
  have hr : (k * s + b) % m < m := Nat.mod_lt _ hm
  have he : k * (s + 1) + b = (k * s + b) % m + k + m * ((k * s + b) / m) := by
    have hmd := Nat.mod_add_div (k * s + b) m
    calc
      k * (s + 1) + b = (k * s + b) + k := by ring
      _ = ((k * s + b) % m + m * ((k * s + b) / m)) + k := by rw [hmd]
      _ = (k * s + b) % m + k + m * ((k * s + b) / m) := by ring
  rw [he, Nat.add_mul_div_left _ _ hm]
  split_ifs with h
  · have hq : ((k * s + b) % m + k) / m = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    omega
  · have hq : ((k * s + b) % m + k) / m = 0 := Nat.div_eq_of_lt (by omega)
    omega

private theorem wrap_identities {m K s : ℕ} (hm : 0 < m) (hk : 2 * K + 1 < m)
    (hw : m ≤ resStep m (2 * K + 1) K s + (2 * K + 1)) :
    resStep m (2 * K + 1) K (s + 1) =
      (2 * K + 1) - 1 - ((m * quotStep m (2 * K + 1) K (s + 1) + K) % (2 * K + 1)) ∧
    m - 1 - resStep m (2 * K + 1) K s =
      (m * quotStep m (2 * K + 1) K (s + 1) + K) % (2 * K + 1) := by
  set k := 2 * K + 1
  have hr1 : resStep m k K (s + 1) = resStep m k K s + k - m := by
    rw [resStep_succ hm hk, if_pos hw]
  have hrs : resStep m k K s < m := resStep_lt hm
  have hr_lt : resStep m k K (s + 1) < k := by omega
  have hcomp : m - 1 - resStep m k K s = k - 1 - resStep m k K (s + 1) := by omega
  set j := quotStep m k K (s + 1)
  set r := resStep m k K (s + 1)
  have hphase : r + m * j = k * (s + 1) + K := by
    dsimp [r, j, resStep, quotStep]
    exact Nat.mod_add_div (k * (s + 1) + K) m
  have hsum : r + (m * j + K) % k = k - 1 := by
    set u := (m * j + K) % k
    have hu : u < k := Nat.mod_lt _ (by omega)
    have hmod1 : (r + m * j) % k = K % k := by
      rw [hphase, Nat.mul_add_mod]
    have hmod2 : (r + u) % k = (2 * K) % k := by
      have hu' : (m * j + K) % k = u := rfl
      calc
        (r + u) % k = (r + (m * j + K) % k) % k := rfl
        _ = (r + (m * j + K)) % k := by rw [Nat.add_mod_mod]
        _ = ((r + m * j) + K) % k := by ring_nf
        _ = ((r + m * j) % k + K) % k := by rw [Nat.mod_add_mod]
        _ = (K % k + K) % k := by rw [hmod1]
        _ = (K + K) % k := by rw [Nat.mod_add_mod]
        _ = (2 * K) % k := by ring_nf
    have h2K : (2 * K) % k = k - 1 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [h2K] at hmod2
    have hlt2k : r + u < 2 * k - 1 := by omega
    by_cases hle : r + u < k
    · rw [Nat.mod_eq_of_lt hle] at hmod2; exact hmod2
    · have : (r + u) % k = r + u - k := by
        calc
          (r + u) % k = ((r + u - k) + k) % k := by congr 1; omega
          _ = r + u - k := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  omega

private theorem poly_telescoping (t : ℝ) (M K N : ℕ) (hKM : K < M) :
    let m := 2 * M + 1
    let k := 2 * K + 1
    (∑ s ∈ range N, (t ^ resStep m k K s - t ^ (m - 1 - resStep m k K s))) * (1 - t ^ k) +
      (∑ j ∈ range (quotStep m k K N),
        (t ^ ((m * (j + 1) + K) % k) - t ^ (k - 1 - (m * (j + 1) + K) % k))) * (1 - t ^ m) =
      t ^ resStep m k K 0 - t ^ resStep m k K N -
        t ^ k * (t ^ (m - 1 - resStep m k K N) - t ^ (m - 1 - resStep m k K 0)) := by
  dsimp only
  set m := 2 * M + 1
  set k := 2 * K + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hk : k < m := by dsimp [m, k]; omega
  induction N with
  | zero =>
    have hq0 : quotStep m k K 0 = 0 := by
      unfold quotStep; simp; omega
    rw [hq0]
    simp
  | succ N ih =>
    rw [sum_range_succ, quotStep_succ hm hk]
    have hrs : resStep m k K N < m := resStep_lt hm
    have hnext := resStep_succ (b := K) (s := N) hm hk
    by_cases hw : m ≤ resStep m k K N + k
    · rw [if_pos hw] at hnext ⊢
      obtain ⟨hw1, hw2⟩ := wrap_identities hm hk hw
      rw [quotStep_succ hm hk, if_pos hw] at hw1 hw2
      rw [sum_range_succ]
      have hp1 : t ^ resStep m k K N * t ^ k = t ^ m * t ^ resStep m k K (N + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hp2 : t ^ k * t ^ (m - 1 - resStep m k K (N + 1)) =
          t ^ m * t ^ (m - 1 - resStep m k K N) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hstep : (t ^ resStep m k K N - t ^ (m - 1 - resStep m k K N)) * (1 - t ^ k) +
          (t ^ ((m * (quotStep m k K N + 1) + K) % k) -
            t ^ (k - 1 - (m * (quotStep m k K N + 1) + K) % k)) * (1 - t ^ m) =
          (t ^ resStep m k K N - t ^ resStep m k K (N + 1)) -
            t ^ k * (t ^ (m - 1 - resStep m k K (N + 1)) - t ^ (m - 1 - resStep m k K N)) := by
        rw [← hw1, ← hw2]
        linear_combination -hp1 + hp2
      linear_combination ih + hstep
    · rw [if_neg hw] at hnext ⊢
      have hp1 : t ^ resStep m k K N * t ^ k = t ^ resStep m k K (N + 1) := by
        rw [← pow_add, hnext]
      have hp2 : t ^ k * t ^ (m - 1 - resStep m k K (N + 1)) =
          t ^ (m - 1 - resStep m k K N) := by
        rw [← pow_add]; congr 1; omega
      have hstep : (t ^ resStep m k K N - t ^ (m - 1 - resStep m k K N)) * (1 - t ^ k) =
          (t ^ resStep m k K N - t ^ resStep m k K (N + 1)) -
            t ^ k * (t ^ (m - 1 - resStep m k K (N + 1)) - t ^ (m - 1 - resStep m k K N)) := by
        linear_combination -hp1 + hp2
      linear_combination ih + hstep

private theorem poly_reciprocity (t : ℝ) (M K : ℕ) (hKM : K < M) :
    let m := 2 * M + 1
    let k := 2 * K + 1
    (∑ s ∈ range M, (t ^ resStep m k K s - t ^ (m - 1 - resStep m k K s))) * (1 - t ^ k) +
      (∑ j ∈ range K,
        (t ^ ((m * (j + 1) + K) % k) - t ^ (k - 1 - (m * (j + 1) + K) % k))) * (1 - t ^ m) =
      t ^ K * (1 - t ^ (M - K)) * (1 - t ^ (M + K + 1)) := by
  dsimp only
  set m := 2 * M + 1
  set k := 2 * K + 1
  have htel := poly_telescoping t M K M hKM
  dsimp only at htel
  have hr0 : resStep m k K 0 = K := by
    unfold resStep; simp; exact Nat.mod_eq_of_lt (by omega)
  have he : k * M + K = m * K + M := by dsimp [m, k]; ring
  have hrM : resStep m k K M = M := by
    unfold resStep; rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hqM : quotStep m k K M = K := by
    unfold quotStep; rw [he, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt (by omega), add_zero]
  rw [hr0, hrM, hqM] at htel
  have h1 : t ^ K * t ^ (M - K) = t ^ M := by rw [← pow_add]; congr 1; omega
  have h2 : t ^ K * t ^ (M + K + 1) = t ^ k * t ^ (m - 1 - M) := by
    rw [← pow_add, ← pow_add]; congr 1; dsimp [m, k]; omega
  have h3 : t ^ M * t ^ (M + K + 1) = t ^ k * t ^ (m - 1 - K) := by
    rw [← pow_add, ← pow_add]; congr 1; dsimp [m, k]; omega
  dsimp only [m, k] at h2 h3
  rw [htel, mul_sub, ← h3, ← h2, ← h1]
  ring

private theorem cot_add_nat_mul_pi (x : ℝ) (n : ℕ) :
    Real.cot (x + (n : ℝ) * Real.pi) = Real.cot x := by
  rw [← Real.tan_inv_eq_cot, ← Real.tan_inv_eq_cot, Real.tan_add_nat_mul_pi]

private theorem cot_mod_nat (N q : ℕ) (hq : 0 < q) :
    Real.cot (Real.pi * (N : ℝ) / (q : ℝ)) =
      Real.cot (Real.pi * ((N % q : ℕ) : ℝ) / (q : ℝ)) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hcast : (N : ℝ) = ((N % q : ℕ) : ℝ) + (q : ℝ) * ((N / q : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div N q).symm
  have harg : Real.pi * (N : ℝ) / (q : ℝ) =
      Real.pi * ((N % q : ℕ) : ℝ) / (q : ℝ) + ((N / q : ℕ) : ℝ) * Real.pi := by
    rw [hcast]; field_simp [hqR]
  rw [harg, cot_add_nat_mul_pi]

private theorem cot_add_pi_div_two (x : ℝ) : Real.cot (x + Real.pi / 2) = -Real.tan x := by
  rw [Real.cot_eq_cos_div_sin, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_div,
    Real.tan_eq_sin_div_cos]

end OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H2_R1_H2

open Finset Set MeasureTheory OMA.P_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H2_R1_H2 in
theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_4_2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro M K hK1 hKM
  set m := 2 * M + 1
  set k := 2 * K + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hk : 0 < k := by dsimp [k]; omega
  let f1 : ℝ → ℝ := fun x => ∑ s ∈ range M, betaKernel (2 * m) (2 * resStep m k K s + 1) x
  let f2 : ℝ → ℝ := fun x => ∑ j ∈ range K, betaKernel (2 * k) (2 * ((m * (j + 1) + K) % k) + 1) x
  have hf1_int : IntervalIntegrable f1 volume 0 1 := by
    have he : f1 = ∑ s ∈ range M, betaKernel (2 * m) (2 * resStep m k K s + 1) := by
      funext x; simp only [f1, Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum (range M) fun s _ =>
      betaKernel_intervalIntegrable (by omega) (by have := resStep_lt (k := k) (b := K) (s := s) hm; omega)
  have hf2_int : IntervalIntegrable f2 volume 0 1 := by
    have he : f2 = ∑ j ∈ range K, betaKernel (2 * k) (2 * ((m * (j + 1) + K) % k) + 1) := by
      funext x; simp only [f2, Finset.sum_apply]
    rw [he]
    exact IntervalIntegrable.sum (range K) fun j _ =>
      betaKernel_intervalIntegrable (by omega) (by have := Nat.mod_lt (m * (j + 1) + K) hk; omega)
  have hbeta_sq : ∀ (n r : ℕ) (hr : r < n) (x : ℝ),
      betaKernel (2 * n) (2 * r + 1) x = ((x ^ 2) ^ r - (x ^ 2) ^ (n - 1 - r)) / (1 - (x ^ 2) ^ n) := by
    intro n r hr x
    unfold betaKernel
    have he1 : 2 * r + 1 - 1 = 2 * r := by omega
    have he2 : 2 * n - (2 * r + 1) - 1 = 2 * (n - 1 - r) := by omega
    rw [he1, he2, pow_mul, pow_mul, pow_mul]
  have hnonneg_pt : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f1 x + f2 x := by
    intro x hx
    have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
    have hx2_lt : x ^ 2 < 1 := by nlinarith [hx.1, hx.2]
    have hdM : 0 < 1 - (x ^ 2) ^ m := sub_pos.mpr (pow_lt_one₀ hx2 hx2_lt (Nat.ne_of_gt hm))
    have hdK : 0 < 1 - (x ^ 2) ^ k := sub_pos.mpr (pow_lt_one₀ hx2 hx2_lt (Nat.ne_of_gt hk))
    have hf1_eq : f1 x =
        (∑ s ∈ range M, ((x ^ 2) ^ resStep m k K s - (x ^ 2) ^ (m - 1 - resStep m k K s))) /
          (1 - (x ^ 2) ^ m) := by
      dsimp [f1]
      rw [sum_div]
      apply sum_congr rfl
      intro s _
      exact hbeta_sq m _ (resStep_lt hm) x
    have hf2_eq : f2 x =
        (∑ j ∈ range K, ((x ^ 2) ^ ((m * (j + 1) + K) % k) -
          (x ^ 2) ^ (k - 1 - (m * (j + 1) + K) % k))) / (1 - (x ^ 2) ^ k) := by
      dsimp [f2]
      rw [sum_div]
      apply sum_congr rfl
      intro j _
      exact hbeta_sq k _ (Nat.mod_lt _ hk) x
    rw [hf1_eq, hf2_eq, div_add_div _ _ (ne_of_gt hdM) (ne_of_gt hdK)]
    have hrec := poly_reciprocity (x ^ 2) M K hKM
    dsimp only at hrec
    have hnum :
        (∑ s ∈ range M, ((x ^ 2) ^ resStep m k K s - (x ^ 2) ^ (m - 1 - resStep m k K s))) *
          (1 - (x ^ 2) ^ k) +
        (1 - (x ^ 2) ^ m) *
          (∑ j ∈ range K, ((x ^ 2) ^ ((m * (j + 1) + K) % k) -
            (x ^ 2) ^ (k - 1 - (m * (j + 1) + K) % k))) =
        (x ^ 2) ^ K * (1 - (x ^ 2) ^ (M - K)) * (1 - (x ^ 2) ^ (M + K + 1)) := by
      dsimp only [m, k]
      linear_combination hrec
    rw [hnum]
    apply div_nonneg
    · exact mul_nonneg (mul_nonneg (pow_nonneg hx2 K) (sub_nonneg.mpr (pow_le_one₀ hx2 hx2_lt.le)))
        (sub_nonneg.mpr (pow_le_one₀ hx2 hx2_lt.le))
    · exact mul_nonneg hdM.le hdK.le
  have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (f1 x + f2 x) := by
    have h1 : 0 ≤ ∫ x in (0 : ℝ)..1, (if x ∈ Ioo (0 : ℝ) 1 then f1 x + f2 x else 0) := by
      apply intervalIntegral.integral_nonneg_of_forall (by norm_num)
      intro x
      split_ifs with hx
      · exact hnonneg_pt x hx
      · exact le_rfl
    have h2 : ∫ x in (0 : ℝ)..1, (if x ∈ Ioo (0 : ℝ) 1 then f1 x + f2 x else 0) =
        ∫ x in (0 : ℝ)..1, (f1 x + f2 x) := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro x hx
      exact if_pos hx
    linarith
  rw [intervalIntegral.integral_add hf1_int hf2_int] at hint_nn
  have hint1 : ∫ x in (0 : ℝ)..1, f1 x =
      (Real.pi / (2 * (m : ℝ))) *
        ∑ s ∈ range M, Real.cot (Real.pi * ((k * (2 * s + 1) : ℕ) : ℝ) / (2 * (m : ℝ))) := by
    dsimp [f1]
    rw [intervalIntegral.integral_finsetSum]
    · rw [mul_sum]
      apply sum_congr rfl
      intro s _
      rw [euler_cot_integral (by omega) (by have := resStep_lt (k := k) (b := K) (s := s) hm; omega)]
      push_cast
      congr 1
      have hmod : (k * (2 * s + 1)) % (2 * m) = 2 * resStep m k K s + 1 := by
        unfold resStep
        have h1 : k * (2 * s + 1) = 2 * (k * s + K) + 1 := by dsimp [k]; ring
        have h2 : 2 * (k * s + K) + 1 = (2 * ((k * s + K) % m) + 1) + (2 * m) * ((k * s + K) / m) := by
          have hmd := Nat.mod_add_div (k * s + K) m
          calc
            2 * (k * s + K) + 1 = 2 * ((k * s + K) % m + m * ((k * s + K) / m)) + 1 := by rw [hmd]
            _ = (2 * ((k * s + K) % m) + 1) + (2 * m) * ((k * s + K) / m) := by ring
        rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt (k * s + K) hm; omega)]
      have hc := cot_mod_nat (k * (2 * s + 1)) (2 * m) (by omega)
      rw [hmod] at hc
      push_cast at hc
      exact hc.symm
    · intro s _
      exact betaKernel_intervalIntegrable (by omega) (by have := resStep_lt (k := k) (b := K) (s := s) hm; omega)
  have hint2 : ∫ x in (0 : ℝ)..1, f2 x =
      -(Real.pi / (2 * (k : ℝ))) *
        ∑ j ∈ range K, Real.tan (Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    dsimp [f2]
    rw [intervalIntegral.integral_finsetSum]
    · rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [euler_cot_integral (by omega) (by have := Nat.mod_lt (m * (j + 1) + K) hk; omega)]
      have hmod : (2 * m * (j + 1) + k) % (2 * k) = 2 * ((m * (j + 1) + K) % k) + 1 := by
        have h1 : 2 * m * (j + 1) + k = 2 * (m * (j + 1) + K) + 1 := by dsimp [k]; ring
        have h2 : 2 * (m * (j + 1) + K) + 1 =
            (2 * ((m * (j + 1) + K) % k) + 1) + (2 * k) * ((m * (j + 1) + K) / k) := by
          have hmd := Nat.mod_add_div (m * (j + 1) + K) k
          calc
            2 * (m * (j + 1) + K) + 1 = 2 * ((m * (j + 1) + K) % k + k * ((m * (j + 1) + K) / k)) + 1 := by
              rw [hmd]
            _ = (2 * ((m * (j + 1) + K) % k) + 1) + (2 * k) * ((m * (j + 1) + K) / k) := by ring
        rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by have := Nat.mod_lt (m * (j + 1) + K) hk; omega)]
      have hc := cot_mod_nat (2 * m * (j + 1) + k) (2 * k) (by omega)
      rw [hmod] at hc
      have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
      have harg : Real.pi * ((2 * m * (j + 1) + k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) =
          Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ) + Real.pi / 2 := by
        push_cast; field_simp [hkR]
      rw [harg, cot_add_pi_div_two] at hc
      push_cast at hc ⊢
      rw [← hc]
      ring
    · intro j _
      exact betaKernel_intervalIntegrable (by omega) (by have := Nat.mod_lt (m * (j + 1) + K) hk; omega)
  rw [hint1, hint2] at hint_nn
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hscale : 0 < 2 * (m : ℝ) / Real.pi := by positivity
  have hmul := mul_nonneg hscale.le hint_nn
  have hsimp : (2 * (m : ℝ) / Real.pi) *
      ((Real.pi / (2 * (m : ℝ))) *
          (∑ s ∈ range M, Real.cot (Real.pi * ((k * (2 * s + 1) : ℕ) : ℝ) / (2 * (m : ℝ)))) +
        -(Real.pi / (2 * (k : ℝ))) *
          (∑ j ∈ range K, Real.tan (Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ)))) =
      (∑ s ∈ range M, Real.cot (Real.pi * ((k * (2 * s + 1) : ℕ) : ℝ) / (2 * (m : ℝ)))) -
        ((m : ℝ) / (k : ℝ)) *
          (∑ j ∈ range K, Real.tan (Real.pi * (m : ℝ) * ((j + 1 : ℕ) : ℝ) / (k : ℝ))) := by
    field_simp [ne_of_gt hmR, ne_of_gt hkR, Real.pi_ne_zero]
    ring
  rw [hsimp] at hmul
  linarith
