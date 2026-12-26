import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Direct Cauchy rectangle contour-shift reduction for
  mo-365621.R1.H3.R1.H2.R1.H3.R1.H1.R1.H3.R1.H3.

We reduce the truncated Perron integral bound for -L'(s, chi) / L(s, chi) over primitive
Dirichlet characters chi of conductor 2 <= d <= floor(N^(1/8)) at c(N) = 1 + 1 / log(N + 2)
and T(N) = N^(1/2) with error O(N^(17/32)) to two hypotheses:
  H1: Generalized Riemann Hypothesis on Re(s) > 1/2 for primitive Dirichlet L-functions
      implies a uniform logarithmic vertical-strip bound on -L'(s, chi) / L(s, chi) for
      Re(s) >= 33/64 (unconditional);
  H2: Generalized Riemann Hypothesis on Re(s) > 1/2 for primitive Dirichlet L-functions
      of conductor d >= 2.

Inside this reduction we prove unconditionally:
  1. Holomorphy of (-L'(s, chi) / L(s, chi)) * y^s / s on Re(s) > 1/2 for primitive chi
     of conductor d >= 2 under H2 (no pole at s = 1 since chi != 1).
  2. Direct Cauchy-Goursat contour shift on [33/64, c(N)] x [-T(N), T(N)].
  3. Left vertical edge bound O(N^(33/64) (log(N + 2))^2) and horizontal edge bounds
     O(N^(1/2) log(N + 2)), both absorbed into O(N^(17/32)).
-/

namespace OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1

open Filter MeasureTheory Complex Set
open scoped BigOperators Topology Interval

/-- Hypothesis 1: GRH on Re(s) > 1/2 for primitive Dirichlet L-functions of conductor d >= 2
implies a uniform logarithmic bound on -L'(s, chi) / L(s, chi) in Re(s) >= 33/64. -/
def H1 : Prop :=
  (∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
    ∀ s : ℂ, (1 : ℝ) / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
  ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
      ∀ s : ℂ, (33 : ℝ) / 64 ≤ s.re →
        ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
          C * Real.log ((d : ℝ) * (|s.im| + 2))

/-- Hypothesis 2: Generalized Riemann Hypothesis on Re(s) > 1/2 for primitive Dirichlet
L-functions of conductor d >= 2. -/
def H2 : Prop :=
  ∀ (d : ℕ) [NeZero d], 2 ≤ d → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
    ∀ s : ℂ, (1 : ℝ) / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0

section Helpers

private noncomputable def perronF {d : ℕ} [NeZero d]
    (χ : DirichletCharacter ℂ d) (y : ℝ) (s : ℂ) : ℂ :=
  (-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) *
    ((y : ℂ) ^ s) / s

private lemma ne_one_of_isPrimitive {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h1
  have hc1 : χ.conductor = 1 :=
    (DirichletCharacter.eq_one_iff_conductor_eq_one (χ := χ)).mp h1
  have hcd : χ.conductor = d := hprim
  omega

private lemma differentiableOn_cpow_div {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (fun s : ℂ => ((y : ℂ) ^ s) / s) {s : ℂ | (1 : ℝ) / 2 < s.re} := by
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hpow : Differentiable ℂ (fun s : ℂ => (y : ℂ) ^ s) := by
    have heq : (fun s : ℂ => (y : ℂ) ^ s) = fun s : ℂ => cexp (Complex.log (y : ℂ) * s) :=
      funext fun s => Complex.cpow_def_of_ne_zero hyC s
    rw [heq]
    fun_prop
  refine hpow.differentiableOn.div differentiableOn_id fun s hs => ?_
  intro h0
  simp only [Set.mem_ofPred_eq] at hs
  rw [h0, Complex.zero_re] at hs
  linarith

private lemma differentiableOn_perronF {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive) (hGRH : H2)
    {y : ℝ} (hy : 0 < y) :
    DifferentiableOn ℂ (perronF χ y) {s : ℂ | (1 : ℝ) / 2 < s.re} := by
  have hne : χ ≠ 1 := ne_one_of_isPrimitive hd hprim
  have hL : Differentiable ℂ (DirichletCharacter.LFunction χ) :=
    DirichletCharacter.differentiable_LFunction hne
  have hL' : Differentiable ℂ (deriv (DirichletCharacter.LFunction χ)) := fun z =>
    (hL.analyticAt z).deriv.differentiableAt
  have hlogderiv : DifferentiableOn ℂ
      (fun s : ℂ => -deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)
      {s : ℂ | (1 : ℝ) / 2 < s.re} :=
    hL'.neg.differentiableOn.div hL.differentiableOn fun s hs => hGRH d hd χ hprim s hs
  have hprod := hlogderiv.fun_mul (differentiableOn_cpow_div hy)
  refine hprod.congr fun s _ => ?_
  unfold perronF
  ring

private lemma contour_shift_identity {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    {χ : DirichletCharacter ℂ d} (hprim : χ.IsPrimitive) (hGRH : H2)
    {y a b T : ℝ} (hy : 0 < y) (ha_lo : (1 : ℝ) / 2 < a) (hab : a ≤ b) :
    (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, perronF χ y ((b : ℂ) + (t : ℂ) * I)) =
      (1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, perronF χ y ((a : ℂ) + (t : ℂ) * I)) +
      (I / (2 * (Real.pi : ℂ))) * (∫ σ in a..b, perronF χ y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
      (I / (2 * (Real.pi : ℂ))) * (∫ σ in a..b, perronF χ y ((σ : ℂ) + (T : ℂ) * I)) := by
  set U : Set ℂ := {s : ℂ | (1 : ℝ) / 2 < s.re}
  have hF_diff : DifferentiableOn ℂ (perronF χ y) U :=
    differentiableOn_perronF hd hprim hGRH hy
  set z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * I
  set w : ℂ := (b : ℂ) + (T : ℂ) * I
  have hz_re : z.re = a := by simp [z]
  have hz_im : z.im = -T := by simp [z]
  have hw_re : w.re = b := by simp [w]
  have hw_im : w.im = T := by simp [w]
  have hrect_sub : ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ U := by
    intro s hs
    rw [hz_re, hw_re, Set.uIcc_of_le hab] at hs
    show (1 : ℝ) / 2 < s.re
    linarith [hs.1.1]
  have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (perronF χ y) z w
    (hF_diff.mono hrect_sub)
  rw [hz_re, hz_im, hw_re, hw_im] at hcauchy
  simp only [smul_eq_mul, Complex.ofReal_neg] at hcauchy
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero h2pi_ne hI_ne)
  have hmul_lhs : (2 * (Real.pi : ℂ) * I) *
      ((1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, perronF χ y ((b : ℂ) + (t : ℂ) * I))) =
      I * (∫ t in (-T)..T, perronF χ y ((b : ℂ) + (t : ℂ) * I)) := by
    field_simp [h2pi_ne]
  have hmul_rhs : (2 * (Real.pi : ℂ) * I) *
      ((1 / (2 * (Real.pi : ℂ))) * (∫ t in (-T)..T, perronF χ y ((a : ℂ) + (t : ℂ) * I)) +
        (I / (2 * (Real.pi : ℂ))) * (∫ σ in a..b, perronF χ y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (I / (2 * (Real.pi : ℂ))) * (∫ σ in a..b, perronF χ y ((σ : ℂ) + (T : ℂ) * I))) =
      I * (∫ t in (-T)..T, perronF χ y ((a : ℂ) + (t : ℂ) * I)) -
        (∫ σ in a..b, perronF χ y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)) +
        (∫ σ in a..b, perronF χ y ((σ : ℂ) + (T : ℂ) * I)) := by
    field_simp [h2pi_ne]
    ring_nf
    simp [I_sq]
    ring
  rw [hmul_lhs, hmul_rhs]
  simp only [Complex.ofReal_neg]
  linear_combination hcauchy

private lemma one_le_log_add_two {N : ℕ} (hN : 2 ≤ N) :
    1 ≤ Real.log ((N : ℝ) + 2) := by
  have h4 : (4 : ℝ) ≤ (N : ℝ) + 2 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hexp : Real.exp 1 ≤ (N : ℝ) + 2 := by
    have := Real.exp_one_lt_d9
    linarith
  have h := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at h

private lemma log_add_two_le_rpow {N : ℕ} (hN : 2 ≤ N) :
    Real.log ((N : ℝ) + 2) ≤ 256 * (N : ℝ) ^ ((1 : ℝ) / 128) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hle2N : (N : ℝ) + 2 ≤ 2 * (N : ℝ) := by linarith
  have hlog1 : Real.log ((N : ℝ) + 2) ≤ Real.log (2 * (N : ℝ)) :=
    Real.log_le_log (by linarith) hle2N
  have hlog2 : Real.log (2 * (N : ℝ)) ≤ (2 * (N : ℝ)) ^ ((1 : ℝ) / 128) / ((1 : ℝ) / 128) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have h2rpow : (2 : ℝ) ^ ((1 : ℝ) / 128) ≤ 2 := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 128)
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hsplit : (2 * (N : ℝ)) ^ ((1 : ℝ) / 128) / ((1 : ℝ) / 128) =
      128 * (2 : ℝ) ^ ((1 : ℝ) / 128) * (N : ℝ) ^ ((1 : ℝ) / 128) := by
    rw [Real.mul_rpow (by norm_num) hN_pos.le]
    ring
  rw [hsplit] at hlog2
  have hnrpow_nn : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 128) := Real.rpow_nonneg hN_pos.le _
  nlinarith

private lemma log_d_mul_le {N d : ℕ} (hN : 2 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N)
    {t : ℝ} (ht : |t| ≤ (N : ℝ)) :
    Real.log ((d : ℝ) * (|t| + 2)) ≤ 2 * Real.log ((N : ℝ) + 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_le : (d : ℝ) ≤ (N : ℝ) + 2 := by
    have : (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast hdN
    linarith
  have ht_le : |t| + 2 ≤ (N : ℝ) + 2 := by linarith
  have hprod : (d : ℝ) * (|t| + 2) ≤ ((N : ℝ) + 2) ^ 2 := by
    rw [sq]
    exact mul_le_mul hd_le ht_le (by linarith [abs_nonneg t]) (by positivity)
  have hlog := Real.log_le_log (mul_pos hd_pos (by linarith [abs_nonneg t])) hprod
  rwa [Real.log_pow] at hlog

private lemma integral_inv_abs_add_half {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (-T)..T, (|t| + 1 / 2)⁻¹ = 2 * Real.log (2 * T + 1) := by
  have hcont : Continuous (fun t : ℝ => (|t| + 1 / 2)⁻¹) := by
    refine Continuous.inv₀ (continuous_abs.add continuous_const) fun t => ?_
    linarith [abs_nonneg t]
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := -T) (b := 0) (c := T)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsplit]
  have hneg : ∫ t in (-T)..(0 : ℝ), (|t| + 1 / 2)⁻¹ = ∫ t in (0 : ℝ)..T, (|t| + 1 / 2)⁻¹ := by
    have h := intervalIntegral.integral_comp_neg (f := fun t : ℝ => (|t| + 1 / 2)⁻¹)
      (a := 0) (b := T)
    simp only [neg_zero, abs_neg] at h
    exact h.symm
  rw [hneg, ← two_mul]
  have hpos : ∫ t in (0 : ℝ)..T, (|t| + 1 / 2)⁻¹ = ∫ t in (0 : ℝ)..T, (t + 1 / 2)⁻¹ := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT] at ht
    rw [abs_of_nonneg ht.1]
  rw [hpos]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun u : ℝ => Real.log (u + 1 / 2)) (t + 1 / 2)⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have hne : t + 1 / 2 ≠ 0 := by linarith [ht.1]
    have h1 : HasDerivAt (fun u : ℝ => u + 1 / 2) 1 t := (hasDerivAt_id t).add_const (1 / 2)
    simpa using h1.log hne
  have hc_pos : ContinuousOn (fun t : ℝ => (t + 1 / 2)⁻¹) (Set.uIcc (0 : ℝ) T) := by
    rw [Set.uIcc_of_le hT]
    refine ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const) fun t ht => ?_
    linarith [ht.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc_pos.intervalIntegrable]
  rw [zero_add, ← Real.log_div (by linarith : T + 1 / 2 ≠ 0) (by norm_num : (1 : ℝ) / 2 ≠ 0)]
  congr 2
  ring

private lemma bound_left_edge {C₀ : ℝ} (hC₀ : 0 < C₀)
    {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hstrip : ∀ s : ℂ, (33 : ℝ) / 64 ≤ s.re →
      ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        C₀ * Real.log ((d : ℝ) * (|s.im| + 2)))
    {N x : ℕ} (hN : 2 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    ‖(1 / (2 * (Real.pi : ℂ))) *
        ∫ t in (-((N : ℝ) ^ ((1 : ℝ) / 2)))..((N : ℝ) ^ ((1 : ℝ) / 2)),
          perronF χ ((x : ℝ) + 1 / 2) ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      8 * C₀ * (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2 := by
  set y : ℝ := (x : ℝ) + 1 / 2
  set T : ℝ := (N : ℝ) ^ ((1 : ℝ) / 2)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hN_pos _
  have hT_le_N : T ≤ (N : ℝ) := by
    calc T = (N : ℝ) ^ ((1 : ℝ) / 2) := rfl
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hlog_ge1 : 1 ≤ Real.log ((N : ℝ) + 2) := one_le_log_add_two hN
  have hy_pos : 0 < y := by
    have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
    dsimp only [y]; linarith
  have hy_le : y ≤ 2 * (N : ℝ) := by
    have : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxN
    dsimp only [y]; linarith
  have hy_rpow : y ^ ((33 : ℝ) / 64) ≤ 2 * (N : ℝ) ^ ((33 : ℝ) / 64) := by
    have h1 : y ^ ((33 : ℝ) / 64) ≤ (2 * (N : ℝ)) ^ ((33 : ℝ) / 64) :=
      Real.rpow_le_rpow hy_pos.le hy_le (by norm_num)
    have h2 : (2 : ℝ) ^ ((33 : ℝ) / 64) ≤ 2 := by
      calc (2 : ℝ) ^ ((33 : ℝ) / 64)
          ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [Real.mul_rpow (by norm_num) hN_pos.le] at h1
    nlinarith [Real.rpow_nonneg hN_pos.le ((33 : ℝ) / 64)]
  have hpt : ∀ t ∈ Set.Icc (-T) T,
      ‖perronF χ y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        (8 * C₀ * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
          (|t| + 1 / 2)⁻¹ := by
    intro t ht
    set s : ℂ := (((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I
    have hs_re : s.re = 33 / 64 := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have h1 : ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        C₀ * Real.log ((d : ℝ) * (|t| + 2)) := by
      simpa [hs_im] using hstrip s (by linarith)
    have htN : |t| ≤ (N : ℝ) := le_trans (abs_le.mpr ht) hT_le_N
    have hlog_t : Real.log ((d : ℝ) * (|t| + 2)) ≤ 2 * Real.log ((N : ℝ) + 2) :=
      log_d_mul_le hN hd1 hdN htN
    have hlogderiv :
        ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
          2 * C₀ * Real.log ((N : ℝ) + 2) := by
      nlinarith
    have hsnorm : (|t| + 1 / 2) / 2 ≤ ‖s‖ := by
      have hre := Complex.abs_re_le_norm s
      have him := Complex.abs_im_le_norm s
      rw [hs_re, abs_of_pos (by norm_num : (0 : ℝ) < 33 / 64)] at hre
      rw [hs_im] at him
      linarith
    have hsinv : ‖s‖⁻¹ ≤ 2 * (|t| + 1 / 2)⁻¹ := by
      have hpos1 : 0 < (|t| + 1 / 2) / 2 := by linarith [abs_nonneg t]
      have h1' := inv_anti₀ hpos1 hsnorm
      have hrew : ((|t| + 1 / 2) / 2)⁻¹ = 2 * (|t| + 1 / 2)⁻¹ := by
        field_simp
      linarith
    unfold perronF
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hs_re, div_eq_mul_inv]
    have hprod :
        ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ *
          y ^ ((33 : ℝ) / 64) ≤
        2 * C₀ * Real.log ((N : ℝ) + 2) * (2 * (N : ℝ) ^ ((33 : ℝ) / 64)) :=
      mul_le_mul hlogderiv hy_rpow (Real.rpow_nonneg hy_pos.le _) (by positivity)
    calc ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ *
            y ^ ((33 : ℝ) / 64) * ‖s‖⁻¹
        ≤ (2 * C₀ * Real.log ((N : ℝ) + 2) * (2 * (N : ℝ) ^ ((33 : ℝ) / 64))) *
            (2 * (|t| + 1 / 2)⁻¹) :=
          mul_le_mul hprod hsinv (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = (8 * C₀ * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
            (|t| + 1 / 2)⁻¹ := by ring
  have hint_dom : IntervalIntegrable (fun t : ℝ =>
      (8 * C₀ * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
        (|t| + 1 / 2)⁻¹) volume (-T) T := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine continuous_const.mul (Continuous.inv₀ (continuous_abs.add continuous_const) fun t => ?_)
    linarith [abs_nonneg t]
  have hint_le : ‖∫ t in (-T)..T, perronF χ y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      ∫ t in (-T)..T,
        (8 * C₀ * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
          (|t| + 1 / 2)⁻¹ := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T) ?_ hint_dom
    filter_upwards with t ht
    exact hpt t ⟨ht.1.le, ht.2⟩
  have hint_val : ∫ t in (-T)..T,
      (8 * C₀ * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
        (|t| + 1 / 2)⁻¹ =
      (8 * C₀ * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
        (2 * Real.log (2 * T + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_abs_add_half hT_pos.le]
  have hlog2T : Real.log (2 * T + 1) ≤ 2 * Real.log ((N : ℝ) + 2) := by
    have hle : 2 * T + 1 ≤ ((N : ℝ) + 2) ^ 2 := by nlinarith
    have h := Real.log_le_log (by linarith) hle
    rwa [Real.log_pow] at h
  rw [norm_mul]
  have hbound_int : ‖∫ t in (-T)..T, perronF χ y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      32 * C₀ * (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2 := by
    rw [hint_val] at hint_le
    have hcoeff_nn : 0 ≤ 8 * C₀ * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64) := by
      positivity
    have hmul : (8 * C₀ * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
        (2 * Real.log (2 * T + 1)) ≤
        (8 * C₀ * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
          (4 * Real.log ((N : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn
    linarith [show (8 * C₀ * Real.log ((N : ℝ) + 2) * (N : ℝ) ^ ((33 : ℝ) / 64)) *
        (4 * Real.log ((N : ℝ) + 2)) =
        32 * C₀ * (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2 by ring]
  have hpi4 : (4 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hfactor4 : ‖(1 / (2 * (Real.pi : ℂ)))‖ ≤ 1 / 4 := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact one_div_le_one_div_of_le (by norm_num) hpi4
  have hfinal4 : ‖(1 / (2 * (Real.pi : ℂ)))‖ *
      ‖∫ t in (-T)..T, perronF χ y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (1 / 4) * (32 * C₀ * (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2) :=
    mul_le_mul hfactor4 hbound_int (norm_nonneg _) (by norm_num)
  linarith

private lemma bound_horiz_edge {C₀ : ℝ} (hC₀ : 0 < C₀)
    {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d}
    (hstrip : ∀ s : ℂ, (33 : ℝ) / 64 ≤ s.re →
      ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        C₀ * Real.log ((d : ℝ) * (|s.im| + 2)))
    {N x : ℕ} (hN : 2 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hx1 : 1 ≤ x) (hxN : x ≤ N)
    {τ : ℝ} (hτ_abs : |τ| = (N : ℝ) ^ ((1 : ℝ) / 2)) :
    ‖(I / (2 * (Real.pi : ℂ))) *
        ∫ σ in ((33 : ℝ) / 64)..(1 + 1 / Real.log ((N : ℝ) + 2)),
          perronF χ ((x : ℝ) + 1 / 2) ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      12 * C₀ * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) := by
  set y : ℝ := (x : ℝ) + 1 / 2
  set T : ℝ := (N : ℝ) ^ ((1 : ℝ) / 2)
  set c : ℝ := 1 + 1 / Real.log ((N : ℝ) + 2)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hN_pos _
  have hT_le_N : T ≤ (N : ℝ) := by
    calc T = (N : ℝ) ^ ((1 : ℝ) / 2) := rfl
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = (N : ℝ) := Real.rpow_one _
  have hlog_ge1 : 1 ≤ Real.log ((N : ℝ) + 2) := one_le_log_add_two hN
  have hlog_pos : 0 < Real.log ((N : ℝ) + 2) := by linarith
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlog_pos]
  have hc_le2 : c ≤ 2 := by
    dsimp only [c]
    have : 1 / Real.log ((N : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ hlog_ge1 hlog_pos.le
    linarith
  have hy_ge1 : 1 ≤ y := by
    have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
    dsimp only [y]; linarith
  have hy_pos : 0 < y := by linarith
  have hy_le_N2 : y ≤ (N : ℝ) + 2 := by
    have : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxN
    dsimp only [y]; linarith
  have hy_le_2N : y ≤ 2 * (N : ℝ) := by
    have : (x : ℝ) ≤ (N : ℝ) := by exact_mod_cast hxN
    dsimp only [y]; linarith
  have hyc_le : y ^ c ≤ 6 * (N : ℝ) := by
    have hsplit : y ^ c = y * y ^ (1 / Real.log ((N : ℝ) + 2)) := by
      dsimp only [c]
      rw [Real.rpow_add hy_pos, Real.rpow_one]
    have hpow_le : y ^ (1 / Real.log ((N : ℝ) + 2)) ≤ 3 := by
      have h1 : y ^ (1 / Real.log ((N : ℝ) + 2)) ≤
          ((N : ℝ) + 2) ^ (1 / Real.log ((N : ℝ) + 2)) :=
        Real.rpow_le_rpow hy_pos.le hy_le_N2 (by positivity)
      have h2 : ((N : ℝ) + 2) ^ (1 / Real.log ((N : ℝ) + 2)) = Real.exp 1 := by
        rw [Real.rpow_def_of_pos (by linarith)]
        congr 1
        field_simp [hlog_pos.ne']
      have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      linarith
    rw [hsplit]
    nlinarith
  have hpt : ∀ σ ∈ Set.Icc ((33 : ℝ) / 64) c,
      ‖perronF χ y ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
        12 * C₀ * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) := by
    intro σ hσ
    set s : ℂ := (σ : ℂ) + (τ : ℂ) * I
    have hs_re : s.re = σ := by simp [s]
    have hs_im : s.im = τ := by simp [s]
    have h1 : ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
        C₀ * Real.log ((d : ℝ) * (|τ| + 2)) := by
      simpa [hs_im] using hstrip s (by linarith [hσ.1])
    have hlog_τ : Real.log ((d : ℝ) * (|τ| + 2)) ≤ 2 * Real.log ((N : ℝ) + 2) :=
      log_d_mul_le hN hd1 hdN (by linarith [hτ_abs])
    have hlogderiv :
        ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ ≤
          2 * C₀ * Real.log ((N : ℝ) + 2) := by
      nlinarith
    have hsnorm : T ≤ ‖s‖ := by
      have him := Complex.abs_im_le_norm s
      simpa [hs_im, hτ_abs] using him
    have hsinv : ‖s‖⁻¹ ≤ T⁻¹ := inv_anti₀ hT_pos hsnorm
    have hys : y ^ σ ≤ 6 * (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hy_ge1 hσ.2).trans hyc_le
    unfold perronF
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hs_re, div_eq_mul_inv]
    have hprod :
        ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ * y ^ σ ≤
        2 * C₀ * Real.log ((N : ℝ) + 2) * (6 * (N : ℝ)) :=
      mul_le_mul hlogderiv hys (Real.rpow_nonneg hy_pos.le _) (by positivity)
    have hN_div_T : (N : ℝ) * T⁻¹ = (N : ℝ) ^ ((1 : ℝ) / 2) := by
      dsimp only [T]
      calc (N : ℝ) * ((N : ℝ) ^ ((1 : ℝ) / 2))⁻¹
          = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-((1 : ℝ) / 2)) := by
            rw [Real.rpow_one, Real.rpow_neg hN_pos.le]
        _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hN_pos]
            norm_num
    calc ‖-deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖ *
            y ^ σ * ‖s‖⁻¹
        ≤ (2 * C₀ * Real.log ((N : ℝ) + 2) * (6 * (N : ℝ))) * T⁻¹ :=
          mul_le_mul hprod hsinv (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = 12 * C₀ * ((N : ℝ) * T⁻¹) * Real.log ((N : ℝ) + 2) := by ring
      _ = 12 * C₀ * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) := by rw [hN_div_T]
  set M : ℝ := 12 * C₀ * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2)
  have hint_le : ‖∫ σ in ((33 : ℝ) / 64)..c, perronF χ y ((σ : ℂ) + (τ : ℂ) * I)‖ ≤
      M * |c - (33 : ℝ) / 64| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun σ hσ => ?_
    rw [Set.uIoc_of_le (by linarith : (33 : ℝ) / 64 ≤ c)] at hσ
    exact hpt σ ⟨hσ.1.le, hσ.2⟩
  have hlen : |c - (33 : ℝ) / 64| ≤ 2 := by
    rw [abs_of_pos (by linarith)]
    linarith
  have hfactor : ‖I / (2 * (Real.pi : ℂ))‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
  rw [norm_mul]
  have hM_nn : 0 ≤ M := by positivity
  calc ‖I / (2 * (Real.pi : ℂ))‖ *
          ‖∫ σ in ((33 : ℝ) / 64)..c, perronF χ y ((σ : ℂ) + (τ : ℂ) * I)‖
      ≤ (1 / 2) * (M * 2) := by
        refine mul_le_mul hfactor (hint_le.trans (mul_le_mul_of_nonneg_left hlen hM_nn))
          (norm_nonneg _) (by norm_num)
    _ = M := by ring

end Helpers

theorem main : H1 → H2 → OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro h1 h2
  obtain ⟨C₀, hC₀_pos, hstrip⟩ := h1 h2
  set C : ℝ := 530432 * C₀
  refine ⟨C, fun N hN d _ hd χ hprim x hx => ?_⟩
  rw [Finset.mem_Icc] at hd hx
  have hd2 : 2 ≤ d := hd.1
  have hd1 : 1 ≤ d := by omega
  have hdN : d ≤ N :=
    le_trans hd.2 (le_trans (Nat.sqrt_le_self _) (le_trans (Nat.sqrt_le_self _) (Nat.sqrt_le_self _)))
  set y : ℝ := (x : ℝ) + 1 / 2
  set c : ℝ := 1 + 1 / Real.log ((N : ℝ) + 2)
  set T : ℝ := (N : ℝ) ^ ((1 : ℝ) / 2)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hy_pos : 0 < y := by
    have : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx.1
    dsimp only [y]; linarith
  have hlog_pos : 0 < Real.log ((N : ℝ) + 2) := by linarith [one_le_log_add_two hN]
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos one_pos hlog_pos]
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hN_pos _
  have hshift := contour_shift_identity hd2 hprim h2 hy_pos
    (by norm_num : (1 : ℝ) / 2 < 33 / 64) (by linarith : (33 : ℝ) / 64 ≤ c) (T := T)
  change ‖(1 / (2 * (Real.pi : ℂ))) *
      (∫ t in (-T)..T, perronF χ y ((c : ℂ) + (t : ℂ) * I))‖ ≤
    C * (N : ℝ) ^ ((17 : ℝ) / 32)
  rw [hshift]
  have hstrip_chi := hstrip d hd2 χ hprim
  have hleft := bound_left_edge hC₀_pos hstrip_chi hN hd1 hdN hx.1 hx.2
  have hbot := bound_horiz_edge hC₀_pos hstrip_chi hN hd1 hdN hx.1 hx.2
    (τ := -T) (by rw [abs_neg, abs_of_pos hT_pos])
  have htop := bound_horiz_edge hC₀_pos hstrip_chi hN hd1 hdN hx.1 hx.2
    (τ := T) (by rw [abs_of_pos hT_pos])
  have hlog_bd := log_add_two_le_rpow hN
  have hlog_nn : 0 ≤ Real.log ((N : ℝ) + 2) := hlog_pos.le
  have hlog_sq : (Real.log ((N : ℝ) + 2)) ^ 2 ≤ 65536 * (N : ℝ) ^ ((1 : ℝ) / 64) := by
    have hsq := sq_le_sq' (by linarith [Real.rpow_nonneg hN_pos.le ((1 : ℝ) / 128)]) hlog_bd
    have hpow : (256 * (N : ℝ) ^ ((1 : ℝ) / 128)) ^ 2 = 65536 * (N : ℝ) ^ ((1 : ℝ) / 64) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((1 : ℝ) / 128)) 2,
        ← Real.rpow_mul hN_pos.le]
      norm_num
    linarith
  have hleft_rpow : (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2 ≤
      65536 * (N : ℝ) ^ ((17 : ℝ) / 32) := by
    calc (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2
        ≤ (N : ℝ) ^ ((33 : ℝ) / 64) * (65536 * (N : ℝ) ^ ((1 : ℝ) / 64)) :=
          mul_le_mul_of_nonneg_left hlog_sq (Real.rpow_nonneg hN_pos.le _)
      _ = 65536 * ((N : ℝ) ^ ((33 : ℝ) / 64) * (N : ℝ) ^ ((1 : ℝ) / 64)) := by ring
      _ = 65536 * (N : ℝ) ^ ((17 : ℝ) / 32) := by
          rw [← Real.rpow_add hN_pos]
          norm_num
  have hhoriz_rpow : (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) ≤
      256 * (N : ℝ) ^ ((17 : ℝ) / 32) := by
    calc (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2)
        ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * (256 * (N : ℝ) ^ ((1 : ℝ) / 128)) :=
          mul_le_mul_of_nonneg_left hlog_bd (Real.rpow_nonneg hN_pos.le _)
      _ = 256 * ((N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 128)) := by ring
      _ = 256 * (N : ℝ) ^ ((65 : ℝ) / 128) := by
          rw [← Real.rpow_add hN_pos]
          norm_num
      _ ≤ 256 * (N : ℝ) ^ ((17 : ℝ) / 32) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have htri1 := norm_sub_le
    ((1 / (2 * (Real.pi : ℂ))) *
        (∫ t in (-T)..T, perronF χ y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)) +
      (I / (2 * (Real.pi : ℂ))) *
        (∫ σ in ((33 : ℝ) / 64)..c, perronF χ y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)))
    ((I / (2 * (Real.pi : ℂ))) *
      (∫ σ in ((33 : ℝ) / 64)..c, perronF χ y ((σ : ℂ) + (T : ℂ) * I)))
  have htri2 := norm_add_le
    ((1 / (2 * (Real.pi : ℂ))) *
      (∫ t in (-T)..T, perronF χ y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)))
    ((I / (2 * (Real.pi : ℂ))) *
      (∫ σ in ((33 : ℝ) / 64)..c, perronF χ y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)))
  have hleft_final : 8 * C₀ * (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2 ≤
      524288 * C₀ * (N : ℝ) ^ ((17 : ℝ) / 32) := by
    have := mul_le_mul_of_nonneg_left hleft_rpow (by linarith : 0 ≤ 8 * C₀)
    linarith
  have hhoriz_final : 12 * C₀ * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) ≤
      3072 * C₀ * (N : ℝ) ^ ((17 : ℝ) / 32) := by
    have := mul_le_mul_of_nonneg_left hhoriz_rpow (by linarith : 0 ≤ 12 * C₀)
    linarith
  dsimp only [C]
  have hbot' : ‖(I / (2 * (Real.pi : ℂ))) *
      ∫ σ in ((33 : ℝ) / 64)..c, perronF χ y ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤
      12 * C₀ * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) := hbot
  have htop' : ‖(I / (2 * (Real.pi : ℂ))) *
      ∫ σ in ((33 : ℝ) / 64)..c, perronF χ y ((σ : ℂ) + (T : ℂ) * I)‖ ≤
      12 * C₀ * (N : ℝ) ^ ((1 : ℝ) / 2) * Real.log ((N : ℝ) + 2) := htop
  have hleft' : ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ t in (-T)..T, perronF χ y ((((33 : ℝ) / 64 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      8 * C₀ * (N : ℝ) ^ ((33 : ℝ) / 64) * (Real.log ((N : ℝ) + 2)) ^ 2 := hleft
  linarith

end OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1
