import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1
import Mathlib

-- Reduction Constant7b.c7b_upper_bound.R1.H1.R1.H2.R1.H2.R1.H4.R1.H2.R1.H1.R1
-- Credit: @bigdegenenergy
-- Reduces the lemniscatic elliptic-zeta-sigma analytic and tau-local-parameter package (H1)
-- to three modular components:
-- (H1) Algebraic power series w, b for u(tau) = 1 + 2v(tau^2) and g'(tau) = -2u/(3u^2 - 1),
-- (H2) Jacobi theta construction of entire E0, E1, E2 with growth bounds, lower bound, and
--      quasi-periodicity, and
-- (H3) Lemniscatic ODE for wp = E1/E0, zeta = E2/E0, period normalization wp(0) = 1,
--      and local uniformizer size bound on |h| <= 1/24.

namespace OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1

open Real Complex Finset BigOperators Metric

/-- Pillar H1: Integer coefficients w, b and analytic properties of u(tau) and g(tau). -/
def H1 : Prop :=
  let uS (w : ℕ → ℤ) (s : ℕ) : ℚ :=
    if s = 0 then 1 else if s % 2 = 0 then 2 * (w (s / 2) : ℚ) else 0
  let gS (b : ℕ → ℤ) (s : ℕ) : ℚ :=
    if s % 2 = 1 then (b (s / 2) : ℚ) / (s : ℚ) else 0
  ∃ (w b : ℕ → ℤ),
    w 1 = 1 ∧
    (∀ m, 1 ≤ m → |(w m : ℝ)| ≤ (12 : ℝ) ^ m) ∧
    (∀ n, |(b n : ℝ)| ≤ (12 : ℝ) ^ n) ∧
    (∀ τ : ℂ, ‖τ‖ < 1 / 7 →
      Summable (fun s : ℕ => ‖(uS w s : ℂ) * τ ^ s‖) ∧
      Summable (fun s : ℕ => ‖(gS b s : ℂ) * τ ^ s‖)) ∧
    let uFn (τ : ℂ) : ℂ := ∑' s : ℕ, (uS w s : ℂ) * τ ^ s
    let gFn (τ : ℂ) : ℂ := ∑' s : ℕ, (gS b s : ℂ) * τ ^ s
    uFn 0 = 1 ∧ gFn 0 = 0 ∧
    (∀ τ : ℂ, ‖τ‖ < 1 / 7 →
      uFn τ ^ 3 - uFn τ = 4 * τ ^ 2 ∧
      3 * uFn τ ^ 2 - 1 ≠ 0 ∧
      HasDerivAt gFn (-(2 * uFn τ) / (3 * uFn τ ^ 2 - 1)) τ) ∧
    (∀ τ : ℂ, ‖τ‖ ≤ 1 / 8 → (1 : ℝ) ≤ ‖3 * uFn τ ^ 2 - 1‖)

/-- Pillar H2: Entire theta-function construction of E0, E1, E2 with growth bounds,
uniform lower bound on |E0|, and quasi-periodicity. -/
def H2 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  let θ (z : ℂ) : ℂ :=
    Complex.exp (Real.pi * Complex.I * z - Real.pi / 4) *
      jacobiTheta₂ (z + Complex.I / 2) Complex.I
  let E₀ (z : ℂ) : ℂ := Complex.exp (Real.pi * z ^ 2) * θ z ^ 2
  let E₁ (z : ℂ) : ℂ :=
    -(1 / (4 * (ω : ℂ) ^ 2)) * Complex.exp (Real.pi * z ^ 2) *
      (Real.pi * θ z ^ 2 + (deriv (deriv θ) z * θ z - deriv θ z ^ 2))
  let E₂ (z : ℂ) : ℂ :=
    (1 / (2 * (ω : ℂ))) * Complex.exp (Real.pi * z ^ 2) *
      ((Real.pi / 2 + Real.pi * z) * θ z ^ 2 + deriv θ z * θ z)
  1 ≤ ω ∧ ω ≤ 2 ∧
  Differentiable ℂ E₀ ∧ Differentiable ℂ E₁ ∧ Differentiable ℂ E₂ ∧
  (∀ z : ℂ, ‖E₀ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
  (∀ z : ℂ, ‖E₁ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
  (∀ z : ℂ, ‖E₂ z‖ ≤ (10 : ℝ) ^ 6 * (1 + ‖z‖) * Real.exp (Real.pi * ‖z‖ ^ 2)) ∧
  (∀ (a b₀ : ℤ) (h : ℂ), ‖h‖ ≤ 1 / 4 →
    (1 / 10 : ℝ) ≤ ‖E₀ ((a : ℂ) + (b₀ : ℂ) * Complex.I + h)‖ ∧
    E₁ ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) / E₀ ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) =
      E₁ h / E₀ h ∧
    E₂ ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) / E₀ ((a : ℂ) + (b₀ : ℂ) * Complex.I + h) =
      E₂ h / E₀ h +
        (((2 * (a : ℂ) - 2 * (b₀ : ℂ) * Complex.I) / 4) * ((Real.pi / ω : ℝ) : ℂ))) ∧
  E₂ 0 / E₀ 0 = ((1 : ℂ) / 4) * ((Real.pi / ω : ℝ) : ℂ)

/-- Pillar H3: Lemniscatic ODE, period normalization wp(0) = 1, and uniformizer bound. -/
def H3 : Prop :=
  let ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  let θ (z : ℂ) : ℂ :=
    Complex.exp (Real.pi * Complex.I * z - Real.pi / 4) *
      jacobiTheta₂ (z + Complex.I / 2) Complex.I
  let E₀ (z : ℂ) : ℂ := Complex.exp (Real.pi * z ^ 2) * θ z ^ 2
  let E₁ (z : ℂ) : ℂ :=
    -(1 / (4 * (ω : ℂ) ^ 2)) * Complex.exp (Real.pi * z ^ 2) *
      (Real.pi * θ z ^ 2 + (deriv (deriv θ) z * θ z - deriv θ z ^ 2))
  let E₂ (z : ℂ) : ℂ :=
    (1 / (2 * (ω : ℂ))) * Complex.exp (Real.pi * z ^ 2) *
      ((Real.pi / 2 + Real.pi * z) * θ z ^ 2 + deriv θ z * θ z)
  let wp (z : ℂ) : ℂ := E₁ z / E₀ z
  let zeta (z : ℂ) : ℂ := E₂ z / E₀ z
  wp 0 = 1 ∧
  (∀ h : ℂ, ‖h‖ < 1 / 4 →
    deriv zeta h = -(2 * (ω : ℂ)) * wp h ∧
    (deriv wp h / (2 * (ω : ℂ))) ^ 2 = 4 * wp h ^ 3 - 4 * wp h ∧
    deriv (deriv wp) h = 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1)) ∧
  (∀ h : ℂ, ‖h‖ ≤ 1 / 24 → ‖deriv wp h / (8 * (ω : ℂ))‖ ≤ 1 / 8)

section Helpers

private def powSeriesAux (a : ℕ → ℚ) (l : ℕ) : ℕ → ℚ :=
  Nat.rec (fun s => if s = 0 then 1 else 0)
    (fun _ prev s => ∑ r ∈ Finset.range (s + 1), prev r * a (s - r)) l

private lemma hasSum_powSeriesAux {a : ℕ → ℚ} {τ : ℂ}
    (ha : Summable (fun s : ℕ => ‖(a s : ℂ) * τ ^ s‖)) :
    ∀ l : ℕ,
      Summable (fun s : ℕ => ‖(powSeriesAux a l s : ℂ) * τ ^ s‖) ∧
      HasSum (fun s : ℕ => (powSeriesAux a l s : ℂ) * τ ^ s)
        ((∑' s : ℕ, (a s : ℂ) * τ ^ s) ^ l)
  | 0 => by
    constructor
    · refine summable_of_ne_finset_zero (s := {0}) fun s hs => ?_
      have hs0 : s ≠ 0 := by simpa using hs
      simp [powSeriesAux, hs0]
    · rw [pow_zero]
      have heq : (fun s : ℕ => (powSeriesAux a 0 s : ℂ) * τ ^ s) =
          (fun s : ℕ => if s = 0 then (1 : ℂ) else 0) := by
        ext s
        by_cases hs : s = 0 <;> simp [powSeriesAux, hs]
      rw [heq]
      exact hasSum_ite_eq 0 1
  | l + 1 => by
    obtain ⟨hsum_norm, hsum⟩ := hasSum_powSeriesAux ha l
    have hprod_norm := summable_norm_sum_mul_range_of_summable_norm hsum_norm ha
    have hprod_sum := hasSum_sum_range_mul_of_summable_norm'
      hsum_norm hsum_norm.of_norm ha ha.of_norm
    have hfun : (fun s : ℕ => (powSeriesAux a (l + 1) s : ℂ) * τ ^ s) =
        (fun s : ℕ => ∑ r ∈ Finset.range (s + 1),
          ((powSeriesAux a l r : ℂ) * τ ^ r) * ((a (s - r) : ℂ) * τ ^ (s - r))) := by
      ext s
      simp only [powSeriesAux, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrle : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hpow : τ ^ r * τ ^ (s - r) = τ ^ s := by
        rw [← pow_add, Nat.add_sub_cancel' hrle]
      calc (powSeriesAux a l r : ℂ) * (a (s - r) : ℂ) * τ ^ s
          = (powSeriesAux a l r : ℂ) * (a (s - r) : ℂ) * (τ ^ r * τ ^ (s - r)) := by rw [hpow]
        _ = (powSeriesAux a l r : ℂ) * τ ^ r * ((a (s - r) : ℂ) * τ ^ (s - r)) := by ring
    rw [hsum.tsum_eq] at hprod_sum
    exact ⟨hprod_norm.congr fun s => congrArg norm (congrFun hfun s).symm,
      by rw [pow_succ]; exact hprod_sum.congr_fun fun s => congrFun hfun s⟩

private lemma hasFPowerSeriesOnBall_of_summable_norm {A : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r)
    (hsum_norm : ∀ τ : ℂ, ‖τ‖ < r → Summable (fun s : ℕ => ‖A s * τ ^ s‖))
    (hsum : ∀ τ : ℂ, ‖τ‖ < r → HasSum (fun s : ℕ => A s * τ ^ s) (f τ)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ A) 0 (ENNReal.ofReal r) := by
  have hrad : ENNReal.ofReal r ≤ (FormalMultilinearSeries.ofScalars ℂ A).radius := by
    refine le_of_forall_lt_imp_le_of_dense fun t ht => ?_
    obtain ⟨r₀, hr₀_pos, hr₀_lt, ht_le⟩ :
        ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < r ∧ t ≤ ENNReal.ofReal r₀ := by
      have ht_ne : t ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le ht ENNReal.ofReal_lt_top.le)
      have ht_lt : t.toReal < r := ENNReal.toReal_lt_of_lt_ofReal ht
      obtain ⟨r₀, hr₀1, hr₀2⟩ := exists_between (max_lt hr ht_lt)
      refine ⟨r₀, lt_of_le_of_lt (le_max_left _ _) hr₀1, hr₀2, ?_⟩
      rw [← ENNReal.ofReal_toReal ht_ne]
      exact ENNReal.ofReal_le_ofReal (le_trans (le_max_right _ _) hr₀1.le)
    refine le_trans ht_le ?_
    have hs := hsum_norm (r₀ : ℂ) (by simpa [abs_of_pos hr₀_pos] using hr₀_lt)
    have hbd : ∃ C : ℝ, ∀ n : ℕ, ‖FormalMultilinearSeries.ofScalars ℂ A n‖ * r₀ ^ n ≤ C := by
      have h0 : Filter.Tendsto (fun n : ℕ => ‖A n * (r₀ : ℂ) ^ n‖) Filter.atTop (nhds 0) :=
        hs.tendsto_atTop_zero
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) 1 zero_lt_one
      refine ⟨max 1 (Finset.sup' (Finset.range (N + 1)) ⟨0, by simp⟩
        (fun n => ‖A n * (r₀ : ℂ) ^ n‖)), fun n => ?_⟩
      have hnorm : ‖FormalMultilinearSeries.ofScalars ℂ A n‖ * r₀ ^ n =
          ‖A n * (r₀ : ℂ) ^ n‖ := by
        rw [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg hr₀_pos.le]
      rw [hnorm]
      by_cases hn : N ≤ n
      · have hdist := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
        exact le_trans hdist.le (le_max_left _ _)
      · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        exact le_trans (Finset.le_sup' (fun k => ‖A k * (r₀ : ℂ) ^ k‖) hmem) (le_max_right _ _)
    obtain ⟨C, hC⟩ := hbd
    let r₀nn : NNReal := ⟨r₀, hr₀_pos.le⟩
    have hnn : ENNReal.ofReal r₀ = (r₀nn : ENNReal) := ENNReal.ofReal_eq_coe_nnreal hr₀_pos.le
    rw [hnn]
    exact FormalMultilinearSeries.le_radius_of_bound (FormalMultilinearSeries.ofScalars ℂ A) C (r := r₀nn) hC
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hr, fun {y} hy => ?_⟩
  have hy' : ‖y‖ < r := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right] at hy
    exact (ENNReal.ofReal_lt_ofReal_iff hr).mp hy
  rw [zero_add]
  exact (hsum y hy').congr_fun fun n => by
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma differentiableOn_of_summable_norm {A : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r)
    (hsum_norm : ∀ τ : ℂ, ‖τ‖ < r → Summable (fun s : ℕ => ‖A s * τ ^ s‖))
    (hsum : ∀ τ : ℂ, ‖τ‖ < r → HasSum (fun s : ℕ => A s * τ ^ s) (f τ)) :
    DifferentiableOn ℂ f (ball 0 r) := by
  have hfp := hasFPowerSeriesOnBall_of_summable_norm hr hsum_norm hsum
  have hd := hfp.differentiableOn
  rwa [Metric.eball_ofReal] at hd

private lemma coeff_eq_iteratedDeriv_div_factorial {A : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r)
    (hsum_norm : ∀ τ : ℂ, ‖τ‖ < r → Summable (fun s : ℕ => ‖A s * τ ^ s‖))
    (hsum : ∀ τ : ℂ, ‖τ‖ < r → HasSum (fun s : ℕ => A s * τ ^ s) (f τ)) (s : ℕ) :
    A s = iteratedDeriv s f 0 / (s.factorial : ℂ) := by
  have hfp := hasFPowerSeriesOnBall_of_summable_norm hr hsum_norm hsum
  have hfac := hfp.factorial_smul (y := (1 : ℂ)) s
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one, nsmul_eq_mul] at hfac
  have hiter : iteratedFDeriv ℂ s f 0 (fun _ => (1 : ℂ)) = iteratedDeriv s f 0 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
  rw [hiter] at hfac
  have hne : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  rw [eq_div_iff hne, mul_comm]
  exact hfac

private lemma iteratedDeriv_pow_mul_eq_zero {f g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hg : DifferentiableOn ℂ g (ball 0 r))
    (hf0 : f 0 = 0) :
    ∀ (m s : ℕ), s < m → iteratedDeriv s (fun z => f z ^ m * g z) 0 = 0 := by
  intro m s hsm
  induction s generalizing m g with
  | zero =>
    have hm : 1 ≤ m := by omega
    simp [iteratedDeriv_zero, hf0, zero_pow (by omega : m ≠ 0)]
  | succ s ih =>
    have hm : 2 ≤ m := by omega
    have hEq : deriv (fun w => f w ^ m * g w) =ᶠ[nhds (0 : ℂ)]
        fun z => f z ^ (m - 1) * ((m : ℂ) * deriv f z * g z + f z * deriv g z) := by
      filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
      have hfz : DifferentiableAt ℂ f z := hf.differentiableAt (isOpen_ball.mem_nhds hz)
      have hgz : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz)
      have hd1 : HasDerivAt (fun w => f w ^ m) ((m : ℂ) * f z ^ (m - 1) * deriv f z) z := by
        have hpow := hfz.hasDerivAt.pow m
        have hfun : (f ^ m : ℂ → ℂ) = fun w => f w ^ m := rfl
        rwa [hfun] at hpow
      have hd : HasDerivAt (fun w => f w ^ m * g w)
          ((m : ℂ) * f z ^ (m - 1) * deriv f z * g z + f z ^ m * deriv g z) z :=
        hd1.mul hgz.hasDerivAt
      rw [hd.deriv]
      have hm1 : m = (m - 1) + 1 := by omega
      have hpow_m : f z ^ m = f z ^ (m - 1) * f z := by
        conv_lhs => rw [hm1, pow_succ]
      rw [hpow_m]
      ring
    rw [iteratedDeriv_succ', hEq.iteratedDeriv_eq]
    have hf' : DifferentiableOn ℂ (deriv f) (ball 0 r) := hf.deriv isOpen_ball
    have hg' : DifferentiableOn ℂ (deriv g) (ball 0 r) := hg.deriv isOpen_ball
    have hg2 : DifferentiableOn ℂ
        (fun z => (m : ℂ) * deriv f z * g z + f z * deriv g z) (ball 0 r) := by
      exact (((differentiableOn_const _).mul hf').mul hg).add (hf.mul hg')
    exact ih hg2 (m - 1) (by omega)

private lemma exists_antideriv_on_ball {φ : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hφ : DifferentiableOn ℂ φ (closedBall 0 R)) :
    ∃ h : ℂ → ℂ, h 0 = 0 ∧ DifferentiableOn ℂ h (ball 0 R) ∧
      ∀ z ∈ ball (0 : ℂ) R, HasDerivAt h (φ z) z := by
  let Rnn : NNReal := ⟨R, hR.le⟩
  have hRnn : 0 < Rnn := hR
  have hfp : HasFPowerSeriesOnBall φ (cauchyPowerSeries φ 0 Rnn) 0 (Rnn : ENNReal) :=
    hφ.hasFPowerSeriesOnBall hRnn
  let a : ℕ → ℂ := fun n => cauchyPowerSeries φ 0 Rnn n (fun _ => 1)
  have ha_eval : ∀ z ∈ ball (0 : ℂ) R, HasSum (fun n : ℕ => a n * z ^ n) (φ z) := by
    intro z hz
    have hze : z ∈ Metric.eball (0 : ℂ) (Rnn : ENNReal) := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal]
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by simpa [Metric.mem_ball] using hz)
    have hs := hfp.hasSum hze
    simpa [a, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm] using hs
  have ha_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖a n‖ * R ^ n ≤ C := by
    have hcont : ContinuousOn (fun z => ‖φ z‖) (closedBall 0 R) :=
      hφ.continuousOn.norm
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn hcont
    refine ⟨max C 0, le_max_right _ _, fun n => ?_⟩
    have hle := norm_cauchyPowerSeries_le φ 0 R n
    have hnorm_a : ‖a n‖ ≤ ‖cauchyPowerSeries φ 0 Rnn n‖ := by
      dsimp [a]
      have := ContinuousMultilinearMap.le_opNorm (cauchyPowerSeries φ 0 Rnn n) (fun _ => (1 : ℂ))
      simpa using this
    have hint : ∫ θ in (0 : ℝ)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖ ≤
        (2 * Real.pi) * max C 0 := by
      have h0 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      calc ∫ θ in (0 : ℝ)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖
          ≤ ∫ _ in (0 : ℝ)..2 * Real.pi, max C 0 := by
            refine intervalIntegral.integral_mono_on h0 ?_ intervalIntegrable_const fun θ _ => ?_
            · exact (hcont.comp (continuous_circleMap 0 R).continuousOn fun θ _ => by
                rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hR]).intervalIntegrable
            · have hmem : circleMap 0 R θ ∈ closedBall (0 : ℂ) R := by
                rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hR]
              have := hC (circleMap 0 R θ) hmem
              rw [Real.norm_of_nonneg (norm_nonneg _)] at this
              exact le_trans this (le_max_left _ _)
        _ = (2 * Real.pi) * max C 0 := by simp
    have hle2 : ‖a n‖ ≤ max C 0 * R⁻¹ ^ n := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have h1 : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖ ≤ max C 0 := by
        calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖
            ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * max C 0) :=
              mul_le_mul_of_nonneg_left hint (by positivity)
          _ = max C 0 := by field_simp [h2pi_pos.ne']
      calc ‖a n‖ ≤ ‖cauchyPowerSeries φ 0 Rnn n‖ := hnorm_a
        _ ≤ ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖φ (circleMap 0 R θ)‖) * |R|⁻¹ ^ n := hle
        _ ≤ max C 0 * R⁻¹ ^ n := by
            rw [abs_of_pos hR]
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
    calc ‖a n‖ * R ^ n ≤ (max C 0 * R⁻¹ ^ n) * R ^ n :=
          mul_le_mul_of_nonneg_right hle2 (pow_nonneg hR.le n)
      _ = max C 0 * (R⁻¹ * R) ^ n := by rw [mul_assoc, ← mul_pow]
      _ = max C 0 := by rw [inv_mul_cancel₀ hR.ne', one_pow, mul_one]
  obtain ⟨C, hC0, hC⟩ := ha_bound
  let h : ℂ → ℂ := fun z => ∑' n : ℕ, (a n / ((n + 1 : ℕ) : ℂ)) * z ^ (n + 1)
  have h0 : h 0 = 0 := by simp [h]
  have hderiv : ∀ z ∈ ball (0 : ℂ) R, HasDerivAt h (φ z) z := by
    intro z hz
    have hzR : ‖z‖ < R := by simpa [Metric.mem_ball] using hz
    obtain ⟨r, hzr, hrR⟩ := exists_between hzR
    have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
    let f : ℕ → ℂ → ℂ := fun n w => (a n / ((n + 1 : ℕ) : ℂ)) * w ^ (n + 1)
    let f' : ℕ → ℂ → ℂ := fun n w => a n * w ^ n
    have hfd : ∀ n : ℕ, ∀ w ∈ ball (0 : ℂ) r, HasDerivAt (f n) (f' n w) w := by
      intro n w _
      have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hd : HasDerivAt (f n) ((a n / ((n + 1 : ℕ) : ℂ)) * (((n + 1 : ℕ) : ℂ) * w ^ n)) w := by
        simpa [f] using (hasDerivAt_pow (n + 1) w).const_mul (a n / ((n + 1 : ℕ) : ℂ))
      have heq : (a n / ((n + 1 : ℕ) : ℂ)) * (((n + 1 : ℕ) : ℂ) * w ^ n) = f' n w := by
        dsimp [f']; field_simp [hne]
      rwa [heq] at hd
    let u : ℕ → ℝ := fun n => C * (r / R) ^ n
    have hu_sum : Summable u :=
      (summable_geometric_of_lt_one (div_nonneg hr_pos.le hR.le)
        ((div_lt_one hR).mpr hrR)).mul_left C
    have hu_bd : ∀ n : ℕ, ∀ w ∈ ball (0 : ℂ) r, ‖f' n w‖ ≤ u n := by
      intro n w hw
      have hwr : ‖w‖ ≤ r := (by simpa [Metric.mem_ball] using hw : ‖w‖ < r).le
      dsimp [f', u]
      rw [norm_mul, norm_pow]
      calc ‖a n‖ * ‖w‖ ^ n
          ≤ ‖a n‖ * r ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwr n) (norm_nonneg _)
        _ = (‖a n‖ * R ^ n) * (r / R) ^ n := by
            rw [div_pow]; field_simp [hR.ne']
        _ ≤ C * (r / R) ^ n := mul_le_mul_of_nonneg_right (hC n) (by positivity)
    have hf_sum0 : Summable (fun n => f n 0) := by simp [f]
    have hres := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_ball
      (convex_ball (0 : ℂ) r).isPreconnected hfd hu_bd (Metric.mem_ball_self hr_pos)
      hf_sum0 (by simpa [Metric.mem_ball] using hzr)
    have htsum_eq : (∑' n : ℕ, f' n z) = φ z := (ha_eval z hz).tsum_eq
    simpa [h, f, htsum_eq] using hres
  refine ⟨h, h0, fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt, hderiv⟩

private lemma combo_hasSum {uS gS : ℕ → ℚ} {K L : ℕ} (c : Fin K × Fin L → ℂ)
    (X τ : ℂ)
    (hu_sum : Summable (fun s : ℕ => ‖(uS s : ℂ) * τ ^ s‖))
    (hg_sum : Summable (fun s : ℕ => ‖(gS s : ℂ) * τ ^ s‖)) :
    let uVal := ∑' s : ℕ, (uS s : ℂ) * τ ^ s
    let gVal := ∑' s : ℕ, (gS s : ℂ) * τ ^ s
    let A (s : ℕ) : ℂ :=
      ∑ k : Fin K, ∑ l : Fin L, c (k, l) *
        ∑ j ∈ Finset.range (k.1 + 1), (k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)
    Summable (fun s : ℕ => ‖A s * τ ^ s‖) ∧
      HasSum (fun s : ℕ => A s * τ ^ s)
        (∑ k : Fin K, ∑ l : Fin L, c (k, l) * (X + gVal) ^ k.1 * uVal ^ l.1) := by
  intro uVal gVal A
  have hterm : ∀ (k : Fin K) (l : Fin L),
      Summable (fun s : ℕ => ‖(c (k, l) *
        ∑ j ∈ Finset.range (k.1 + 1), (k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s‖) ∧
      HasSum (fun s : ℕ => (c (k, l) *
        ∑ j ∈ Finset.range (k.1 + 1), (k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s)
        (c (k, l) * (X + gVal) ^ k.1 * uVal ^ l.1) := by
    intro k l
    obtain ⟨hu_l_norm, hu_l_sum⟩ := hasSum_powSeriesAux hu_sum l.1
    have hj_term : ∀ j : ℕ,
        Summable (fun s : ℕ => ‖((k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s‖) ∧
        HasSum (fun s : ℕ => ((k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s)
          ((k.1.choose j : ℂ) * X ^ (k.1 - j) * (gVal ^ j * uVal ^ l.1)) := by
      intro j
      obtain ⟨hg_j_norm, hg_j_sum⟩ := hasSum_powSeriesAux hg_sum j
      have hprod_norm := summable_norm_sum_mul_range_of_summable_norm hg_j_norm hu_l_norm
      have hprod_sum := hasSum_sum_range_mul_of_summable_norm'
        hg_j_norm hg_j_norm.of_norm hu_l_norm hu_l_norm.of_norm
      have hrew : (fun s : ℕ => (∑ r ∈ Finset.range (s + 1),
          (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s) =
          (fun s : ℕ => ∑ r ∈ Finset.range (s + 1),
            ((powSeriesAux gS j r : ℂ) * τ ^ r) *
              ((powSeriesAux uS l.1 (s - r) : ℂ) * τ ^ (s - r))) := by
        ext s
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hrle : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hpow : τ ^ r * τ ^ (s - r) = τ ^ s := by rw [← pow_add, Nat.add_sub_cancel' hrle]
        calc (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ) * τ ^ s
            = (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ) * (τ ^ r * τ ^ (s - r)) := by rw [hpow]
          _ = (powSeriesAux gS j r : ℂ) * τ ^ r * ((powSeriesAux uS l.1 (s - r) : ℂ) * τ ^ (s - r)) := by ring
      have hprod_norm' : Summable (fun s : ℕ => ‖(∑ r ∈ Finset.range (s + 1),
          (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s‖) :=
        hprod_norm.congr fun s => congrArg norm (congrFun hrew s).symm
      rw [← hrew, hg_j_sum.tsum_eq, hu_l_sum.tsum_eq] at hprod_sum
      constructor
      · have hmul := hprod_norm'.mul_left ‖(k.1.choose j : ℂ) * X ^ (k.1 - j)‖
        refine hmul.congr fun s => ?_
        rw [← norm_mul]
        congr 1
        ring
      · have hmul := hprod_sum.mul_left ((k.1.choose j : ℂ) * X ^ (k.1 - j))
        refine hmul.congr_fun fun s => ?_
        ring
    have hsum_j_norm : Summable (fun s : ℕ => ‖(∑ j ∈ Finset.range (k.1 + 1),
        (k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s‖) := by
      have hfin : Summable (fun s : ℕ => ∑ j ∈ Finset.range (k.1 + 1),
          ‖((k.1.choose j : ℂ) * X ^ (k.1 - j) *
            ∑ r ∈ Finset.range (s + 1),
              (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s‖) :=
        summable_sum fun j _ => (hj_term j).1
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => ?_) hfin
      rw [Finset.sum_mul]
      exact norm_sum_le _ _
    have hsum_j : HasSum (fun s : ℕ => (∑ j ∈ Finset.range (k.1 + 1),
        (k.1.choose j : ℂ) * X ^ (k.1 - j) *
          ∑ r ∈ Finset.range (s + 1),
            (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s)
        ((X + gVal) ^ k.1 * uVal ^ l.1) := by
      have hs := hasSum_sum (s := Finset.range (k.1 + 1)) fun j _ => (hj_term j).2
      have hbin : (∑ j ∈ Finset.range (k.1 + 1),
          (k.1.choose j : ℂ) * X ^ (k.1 - j) * (gVal ^ j * uVal ^ l.1)) =
          (X + gVal) ^ k.1 * uVal ^ l.1 := by
        rw [add_comm X gVal, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hbin] at hs
      refine hs.congr_fun fun s => ?_
      rw [Finset.sum_mul]
    constructor
    · have hmul := hsum_j_norm.mul_left ‖c (k, l)‖
      refine hmul.congr fun s => ?_
      rw [← norm_mul, mul_assoc]
    · have hmul := hsum_j.mul_left (c (k, l))
      rw [← mul_assoc] at hmul
      refine hmul.congr_fun fun s => ?_
      ring
  have hkl_norm : Summable (fun s : ℕ => ‖A s * τ ^ s‖) := by
    have hfin : Summable (fun s : ℕ => ∑ k : Fin K, ∑ l : Fin L,
        ‖(c (k, l) *
          ∑ j ∈ Finset.range (k.1 + 1), (k.1.choose j : ℂ) * X ^ (k.1 - j) *
            ∑ r ∈ Finset.range (s + 1),
              (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)) * τ ^ s‖) :=
      summable_sum fun k _ => summable_sum fun l _ => (hterm k l).1
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun s => ?_) hfin
    dsimp [A]
    rw [Finset.sum_mul]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
    rw [Finset.sum_mul]
    exact norm_sum_le _ _
  have hkl_sum : HasSum (fun s : ℕ => A s * τ ^ s)
      (∑ k : Fin K, ∑ l : Fin L, c (k, l) * (X + gVal) ^ k.1 * uVal ^ l.1) := by
    have hs := hasSum_sum (s := Finset.univ) fun k : Fin K => fun _ =>
      hasSum_sum (s := Finset.univ) fun l : Fin L => fun _ => (hterm k l).2
    refine hs.congr_fun fun s => ?_
    dsimp [A]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  exact ⟨hkl_norm, hkl_sum⟩

private lemma forward_bridge_aux {E₀ G F_tau τ_map : ℂ → ℂ} {A : ℕ → ℂ} {z₀ : ℂ}
    {K L S : ℕ} {e : ℝ}
    (hS1 : 1 ≤ S) (he0 : 0 ≤ e)
    (hE₀_diff : Differentiable ℂ E₀)
    (hE₀_bd : ∀ z : ℂ, ‖E₀ z‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z‖ ^ 2))
    (hτ_diff : DifferentiableOn ℂ τ_map (ball 0 (1 / 24)))
    (hτ_zero : τ_map 0 = 0)
    (hτ_bd : ∀ h : ℂ, ‖h‖ ≤ 1 / 24 → ‖τ_map h‖ ≤ 1 / 8)
    (hF_series : ∀ τ : ℂ, ‖τ‖ < 1 / 7 →
      Summable (fun s : ℕ => ‖A s * τ ^ s‖) ∧ HasSum (fun s : ℕ => A s * τ ^ s) (F_tau τ))
    (hG_eq : ∀ h : ℂ, ‖h‖ < 1 / 24 → G (z₀ + h) = E₀ (z₀ + h) ^ (K + L) * F_tau (τ_map h))
    (hA_le : ∀ s < S, ‖A s‖ ≤ e) :
    ∀ s < S, ‖iteratedDeriv s G z₀‖ / (s.factorial : ℝ) ≤
      e * ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2)) ^ (K + L) * (100 : ℝ) ^ S := by
  intro s hs
  let P_S : ℂ → ℂ := fun τ => ∑ j ∈ Finset.range S, A j * τ ^ j
  let R_S : ℂ → ℂ := fun τ => ∑' m : ℕ, A (S + m) * τ ^ m
  have hR_sum : ∀ τ : ℂ, ‖τ‖ < 1 / 7 →
      Summable (fun m : ℕ => ‖A (S + m) * τ ^ m‖) ∧
      HasSum (fun m : ℕ => A (S + m) * τ ^ m) (R_S τ) := by
    intro τ hτ
    have hnorm : Summable (fun m : ℕ => ‖A (S + m) * τ ^ m‖) := by
      by_cases hτ0 : τ = 0
      · subst hτ0
        refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
        have hm0 : m ≠ 0 := by simpa using hm
        simp [zero_pow hm0]
      · have hshift := ((hF_series τ hτ).1.comp_injective (add_right_injective S)).mul_left (‖τ‖ ^ S)⁻¹
        refine hshift.congr fun m => ?_
        simp only [Function.comp_def, pow_add, norm_mul, norm_pow]
        have hne : ‖τ‖ ^ S ≠ 0 := pow_ne_zero S (norm_ne_zero_iff.mpr hτ0)
        field_simp [hne]
    exact ⟨hnorm, hnorm.of_norm.hasSum⟩
  have hR_diff : DifferentiableOn ℂ R_S (ball 0 (1 / 7)) :=
    differentiableOn_of_summable_norm (by norm_num : (0 : ℝ) < 1 / 7)
      (fun τ hτ => (hR_sum τ hτ).1) (fun τ hτ => (hR_sum τ hτ).2)
  have hF_split : ∀ τ : ℂ, ‖τ‖ < 1 / 7 → F_tau τ = P_S τ + τ ^ S * R_S τ := by
    intro τ hτ
    have h1 := (hF_series τ hτ).2
    have h2 := (hR_sum τ hτ).2.mul_left (τ ^ S)
    have h2' : HasSum (fun m : ℕ => A (m + S) * τ ^ (m + S)) (τ ^ S * R_S τ) := by
      refine h2.congr_fun fun m => ?_
      rw [add_comm m S, pow_add]; ring
    have h3 : HasSum (fun n : ℕ => A n * τ ^ n)
        ((∑ j ∈ Finset.range S, A j * τ ^ j) + τ ^ S * R_S τ) :=
      (hasSum_nat_add_iff' S).mp (by
        simpa only [add_sub_cancel_left] using h2')
    exact h1.unique h3
  let G_main : ℂ → ℂ := fun h => E₀ (z₀ + h) ^ (K + L) * P_S (τ_map h)
  let G_rem : ℂ → ℂ := fun h => τ_map h ^ S * (E₀ (z₀ + h) ^ (K + L) * R_S (τ_map h))
  have hG_eq_ev : (fun h => G (z₀ + h)) =ᶠ[nhds (0 : ℂ)] (fun h => G_main h + G_rem h) := by
    filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 24))] with h hh
    have hh24 : ‖h‖ < 1 / 24 := by simpa [Metric.mem_ball] using hh
    have hτ7 : ‖τ_map h‖ < 1 / 7 := by linarith [hτ_bd h hh24.le]
    rw [hG_eq h hh24, hF_split (τ_map h) hτ7]
    dsimp [G_main, G_rem]
    ring
  have hE₀_shift : DifferentiableOn ℂ (fun h => E₀ (z₀ + h) ^ (K + L)) (ball 0 (1 / 24)) :=
    ((hE₀_diff.comp ((differentiable_const z₀).add differentiable_id)).pow (K + L)).differentiableOn
  have hG_main_diff : DifferentiableOn ℂ G_main (ball 0 (1 / 24)) := by
    have hP : Differentiable ℂ P_S :=
      Differentiable.fun_sum fun j _ => (differentiable_const (A j)).mul (differentiable_pow j)
    exact hE₀_shift.mul (hP.differentiableOn.comp hτ_diff (fun _ _ => Set.mem_univ _))
  have hG_rem_inner_diff : DifferentiableOn ℂ (fun h => E₀ (z₀ + h) ^ (K + L) * R_S (τ_map h))
      (ball 0 (1 / 24)) := by
    have hR_comp : DifferentiableOn ℂ (fun h => R_S (τ_map h)) (ball 0 (1 / 24)) := by
      refine hR_diff.comp hτ_diff fun h hh => ?_
      have hh24 : ‖h‖ < 1 / 24 := by simpa [Metric.mem_ball] using hh
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hτ_bd h hh24.le]
    exact hE₀_shift.mul hR_comp
  have hrem_zero : iteratedDeriv s G_rem 0 = 0 :=
    iteratedDeriv_pow_mul_eq_zero (by norm_num : (0 : ℝ) < 1 / 24)
      hτ_diff hG_rem_inner_diff hτ_zero S s hs
  have hiter_eq : iteratedDeriv s G z₀ = iteratedDeriv s G_main 0 := by
    have hshift : iteratedDeriv s G z₀ = iteratedDeriv s (fun h => G (z₀ + h)) 0 := by
      have h := congrFun (iteratedDeriv_comp_const_add s G z₀) 0
      simpa [add_zero] using h.symm
    rw [hshift, hG_eq_ev.iteratedDeriv_eq]
    have hd1 : ContDiffAt ℂ s G_main 0 :=
      (hG_main_diff.analyticOnNhd isOpen_ball 0 (Metric.mem_ball_self (by norm_num))).contDiffAt.of_le le_top
    have hd2 : ContDiffAt ℂ s G_rem 0 := by
      have hrem_diff : DifferentiableOn ℂ G_rem (ball 0 (1 / 24)) :=
        (hτ_diff.pow S).mul hG_rem_inner_diff
      exact (hrem_diff.analyticOnNhd isOpen_ball 0 (Metric.mem_ball_self (by norm_num))).contDiffAt.of_le le_top
    rw [iteratedDeriv_fun_add hd1 hd2, hrem_zero, add_zero]
  let M : ℝ := ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2)) ^ (K + L) * (2 * e)
  have hCauchy : ‖iteratedDeriv s G_main 0‖ ≤ (s.factorial : ℝ) * M / (1 / 25 : ℝ) ^ s := by
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s (by norm_num) ?_ ?_
    · exact hG_main_diff.diffContOnCl_ball (Metric.closedBall_subset_ball (by norm_num : (1 / 25 : ℝ) < 1 / 24))
    · intro h hh
      have hh_norm : ‖h‖ = 1 / 25 := by simpa [Metric.mem_sphere] using hh
      have hh24 : ‖h‖ ≤ 1 / 24 := by linarith
      have hE_le : ‖E₀ (z₀ + h)‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2) := by
        have h1 := hE₀_bd (z₀ + h)
        have h2 : ‖z₀ + h‖ ≤ ‖z₀‖ + 1 := by linarith [norm_add_le z₀ h]
        have hsq : ‖z₀ + h‖ ^ 2 ≤ (‖z₀‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        calc ‖E₀ (z₀ + h)‖ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * ‖z₀ + h‖ ^ 2) := h1
          _ ≤ (10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le)) (by positivity)
      have hP_le : ‖P_S (τ_map h)‖ ≤ 2 * e := by
        dsimp [P_S]
        have hτ8 : ‖τ_map h‖ ≤ 1 / 8 := hτ_bd h hh24
        calc ‖∑ j ∈ Finset.range S, A j * τ_map h ^ j‖
            ≤ ∑ j ∈ Finset.range S, ‖A j * τ_map h ^ j‖ := norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range S, e * (1 / 8 : ℝ) ^ j := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [norm_mul, norm_pow]
              exact mul_le_mul (hA_le j (Finset.mem_range.mp hj))
                (pow_le_pow_left₀ (norm_nonneg _) hτ8 j) (by positivity) he0
          _ = e * ∑ j ∈ Finset.range S, (1 / 8 : ℝ) ^ j := by rw [← Finset.mul_sum]
          _ ≤ e * 2 := by
              apply mul_le_mul_of_nonneg_left _ he0
              rw [geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1)]
              have hpow_nn : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ S := by positivity
              have hval : ((1 / 8 : ℝ) ^ S - 1) / (1 / 8 - 1) = (1 - (1 / 8 : ℝ) ^ S) * (8 / 7) := by ring
              linarith
          _ = 2 * e := mul_comm e 2
      dsimp [G_main, M]
      rw [norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hE_le (K + L)) hP_le (norm_nonneg _) (by positivity)
  rw [hiter_eq]
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  rw [div_le_iff₀ hfac_pos]
  have h25_le : 2 * (25 : ℝ) ^ s ≤ (100 : ℝ) ^ S := by
    have h1 : (25 : ℝ) ^ s ≤ (25 : ℝ) ^ (S - 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (25 : ℝ) ^ (S - 1) ≤ (100 : ℝ) ^ (S - 1) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) (S - 1)
    have hS_eq : S = (S - 1) + 1 := by omega
    calc 2 * (25 : ℝ) ^ s ≤ 2 * (100 : ℝ) ^ (S - 1) := by linarith
      _ ≤ 100 * (100 : ℝ) ^ (S - 1) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) (S - 1)]
      _ = (100 : ℝ) ^ ((S - 1) + 1) := by rw [pow_succ']
      _ = (100 : ℝ) ^ S := by rw [← hS_eq]
  have hinv25 : M / (1 / 25 : ℝ) ^ s = M * (25 : ℝ) ^ s := by
    rw [one_div, inv_pow, div_inv_eq_mul]
  calc ‖iteratedDeriv s G_main 0‖
      ≤ (s.factorial : ℝ) * M / (1 / 25 : ℝ) ^ s := hCauchy
    _ = (s.factorial : ℝ) * (M / (1 / 25 : ℝ) ^ s) := by rw [mul_div_assoc]
    _ = (s.factorial : ℝ) * (M * (25 : ℝ) ^ s) := by rw [hinv25]
    _ = (s.factorial : ℝ) * (e * ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2)) ^ (K + L) *
          (2 * (25 : ℝ) ^ s)) := by dsimp [M]; ring
    _ ≤ (s.factorial : ℝ) * (e * ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2)) ^ (K + L) *
          (100 : ℝ) ^ S) := by
        apply mul_le_mul_of_nonneg_left _ hfac_pos.le
        apply mul_le_mul_of_nonneg_left h25_le
        positivity
    _ = e * ((10 : ℝ) ^ 6 * Real.exp (Real.pi * (‖z₀‖ + 1) ^ 2)) ^ (K + L) * (100 : ℝ) ^ S *
          (s.factorial : ℝ) := by ring

private lemma backward_bridge_aux {E₀ G F_tau hInv : ℂ → ℂ} {A : ℕ → ℂ} {z₀ : ℂ}
    {K L S : ℕ} {e : ℝ}
    (he0 : 0 ≤ e)
    (hhInv_bd : ∀ τ : ℂ, ‖τ‖ < 1 / 8 → ‖hInv τ‖ ≤ ‖τ‖)
    (hE₀_ge : ∀ h : ℂ, ‖h‖ ≤ 1 / 4 → (1 / 10 : ℝ) ≤ ‖E₀ (z₀ + h)‖)
    (hG_eq : ∀ τ : ℂ, ‖τ‖ < 1 / 8 → G (z₀ + hInv τ) = E₀ (z₀ + hInv τ) ^ (K + L) * F_tau τ)
    (hF_series : ∀ τ : ℂ, ‖τ‖ < 1 / 7 →
      Summable (fun s : ℕ => ‖A s * τ ^ s‖) ∧ HasSum (fun s : ℕ => A s * τ ^ s) (F_tau τ))
    (hG_small : ∀ z : ℂ, ‖z - z₀‖ ≤ 1 / 4 → ‖G z‖ ≤ e) :
    ∀ s < S, ‖A s‖ ≤ e * (100 : ℝ) ^ (K + L + S) := by
  intro s hs
  have hF_bd : ∀ τ ∈ sphere (0 : ℂ) (1 / 10), ‖F_tau τ‖ ≤ e * (10 : ℝ) ^ (K + L) := by
    intro τ hτ
    have hτ_norm : ‖τ‖ = 1 / 10 := by simpa [Metric.mem_sphere] using hτ
    have hτ8 : ‖τ‖ < 1 / 8 := by linarith
    have hh_le : ‖hInv τ‖ ≤ 1 / 4 := by linarith [hhInv_bd τ hτ8]
    have hG_le : ‖G (z₀ + hInv τ)‖ ≤ e := by
      apply hG_small (z₀ + hInv τ)
      simpa [add_sub_cancel_left] using hh_le
    have hpow_ge : (1 / 10 : ℝ) ^ (K + L) ≤ ‖E₀ (z₀ + hInv τ)‖ ^ (K + L) :=
      pow_le_pow_left₀ (by norm_num) (hE₀_ge (hInv τ) hh_le) (K + L)
    have hprod_le : (1 / 10 : ℝ) ^ (K + L) * ‖F_tau τ‖ ≤ e := by
      calc (1 / 10 : ℝ) ^ (K + L) * ‖F_tau τ‖
          ≤ ‖E₀ (z₀ + hInv τ)‖ ^ (K + L) * ‖F_tau τ‖ :=
            mul_le_mul_of_nonneg_right hpow_ge (norm_nonneg _)
        _ = ‖E₀ (z₀ + hInv τ) ^ (K + L) * F_tau τ‖ := by rw [norm_mul, norm_pow]
        _ = ‖G (z₀ + hInv τ)‖ := by rw [hG_eq τ hτ8]
        _ ≤ e := hG_le
    calc ‖F_tau τ‖ = (10 : ℝ) ^ (K + L) * ((1 / 10 : ℝ) ^ (K + L) * ‖F_tau τ‖) := by
          rw [← mul_assoc, one_div, inv_pow, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ (10 : ℝ) ^ (K + L) * e := mul_le_mul_of_nonneg_left hprod_le (by positivity)
      _ = e * (10 : ℝ) ^ (K + L) := mul_comm _ _
  have hF_diff : DifferentiableOn ℂ F_tau (ball 0 (1 / 7)) :=
    differentiableOn_of_summable_norm (by norm_num : (0 : ℝ) < 1 / 7)
      (fun τ hτ => (hF_series τ hτ).1) (fun τ hτ => (hF_series τ hτ).2)
  have hA_eq : A s = iteratedDeriv s F_tau 0 / (s.factorial : ℂ) :=
    coeff_eq_iteratedDeriv_div_factorial (by norm_num : (0 : ℝ) < 1 / 7)
      (fun τ hτ => (hF_series τ hτ).1) (fun τ hτ => (hF_series τ hτ).2) s
  have hCauchy : ‖iteratedDeriv s F_tau 0‖ ≤
      (s.factorial : ℝ) * (e * (10 : ℝ) ^ (K + L)) / (1 / 10 : ℝ) ^ s := by
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le s (by norm_num) ?_ hF_bd
    exact hF_diff.diffContOnCl_ball (Metric.closedBall_subset_ball (by norm_num : (1 / 10 : ℝ) < 1 / 7))
  rw [hA_eq, norm_div, Complex.norm_natCast]
  have hfac_pos : (0 : ℝ) < (s.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s
  rw [div_le_iff₀ hfac_pos]
  have h10_le : (10 : ℝ) ^ (K + L + s) ≤ (100 : ℝ) ^ (K + L + S) := by
    calc (10 : ℝ) ^ (K + L + s)
        ≤ (10 : ℝ) ^ (K + L + S) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ (100 : ℝ) ^ (K + L + S) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc ‖iteratedDeriv s F_tau 0‖
      ≤ (s.factorial : ℝ) * (e * (10 : ℝ) ^ (K + L)) / (1 / 10 : ℝ) ^ s := hCauchy
    _ = e * ((10 : ℝ) ^ (K + L) * (10 : ℝ) ^ s) * (s.factorial : ℝ) := by
        rw [one_div, inv_pow, div_inv_eq_mul]; ring
    _ = e * (10 : ℝ) ^ (K + L + s) * (s.factorial : ℝ) := by rw [← pow_add]
    _ ≤ e * (100 : ℝ) ^ (K + L + S) * (s.factorial : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hfac_pos.le
        exact mul_le_mul_of_nonneg_left h10_le he0

end Helpers

theorem main : H1 → H2 → H3 →
    OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro hH1 hH2 hH3
  dsimp only [OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1]
  dsimp only [H1] at hH1
  dsimp only [H2] at hH2
  dsimp only [H3] at hH3
  set ω : ℝ := ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)
  set θ : ℂ → ℂ := fun z =>
    Complex.exp (Real.pi * Complex.I * z - Real.pi / 4) *
      jacobiTheta₂ (z + Complex.I / 2) Complex.I
  set E₀ : ℂ → ℂ := fun z => Complex.exp (Real.pi * z ^ 2) * θ z ^ 2
  set E₁ : ℂ → ℂ := fun z =>
    -(1 / (4 * (ω : ℂ) ^ 2)) * Complex.exp (Real.pi * z ^ 2) *
      (Real.pi * θ z ^ 2 + (deriv (deriv θ) z * θ z - deriv θ z ^ 2))
  set E₂ : ℂ → ℂ := fun z =>
    (1 / (2 * (ω : ℂ))) * Complex.exp (Real.pi * z ^ 2) *
      ((Real.pi / 2 + Real.pi * z) * θ z ^ 2 + deriv θ z * θ z)
  set wp : ℂ → ℂ := fun z => E₁ z / E₀ z
  set zeta : ℂ → ℂ := fun z => E₂ z / E₀ z
  obtain ⟨hω1, hω2, hE₀_diff, hE₁_diff, hE₂_diff, hE₀_bd, hE₁_bd, hE₂_bd, hperiod, hzeta0⟩ := hH2
  obtain ⟨hwp0, hode, htau_bd⟩ := hH3
  obtain ⟨w, b, hw1, hwm, hbn, hsum_ug, hu0, hg0, hug_ode, h3u_ge1⟩ := hH1
  set uS : ℕ → ℚ := fun s =>
    if s = 0 then 1 else if s % 2 = 0 then 2 * (w (s / 2) : ℚ) else 0
  set gS : ℕ → ℚ := fun s =>
    if s % 2 = 1 then (b (s / 2) : ℚ) / (s : ℚ) else 0
  set uFn : ℂ → ℂ := fun τ => ∑' s : ℕ, (uS s : ℂ) * τ ^ s
  set gFn : ℂ → ℂ := fun τ => ∑' s : ℕ, (gS s : ℂ) * τ ^ s
  have hω_pos : 0 < ω := by linarith
  have hω_ne_c : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω_pos.ne'
  refine ⟨hω1, hω2, E₀, E₁, E₂, w, b, hE₀_diff, hE₁_diff, hE₂_diff,
    hE₀_bd, hE₁_bd, hE₂_bd, hw1, hwm, hbn, ?_⟩
  have hu_diff : DifferentiableOn ℂ uFn (ball 0 (1 / 7)) :=
    differentiableOn_of_summable_norm (by norm_num)
      (fun τ hτ => (hsum_ug τ hτ).1)
      (fun τ hτ => (hsum_ug τ hτ).1.of_norm.hasSum)
  have hg_diff : DifferentiableOn ℂ gFn (ball 0 (1 / 7)) :=
    differentiableOn_of_summable_norm (by norm_num)
      (fun τ hτ => (hsum_ug τ hτ).2)
      (fun τ hτ => (hsum_ug τ hτ).2.of_norm.hasSum)
  have hE₀_ne_ball : ∀ h : ℂ, ‖h‖ ≤ 1 / 4 → E₀ h ≠ 0 := by
    intro h hh
    have hge : (1 / 10 : ℝ) ≤ ‖E₀ ((0 : ℤ) + (0 : ℤ) * Complex.I + h)‖ := (hperiod 0 0 h hh).1
    simp only [Int.cast_zero, zero_mul, add_zero, zero_add] at hge
    intro h0
    rw [h0, norm_zero] at hge
    linarith
  have hwp_diff : DifferentiableOn ℂ wp (ball 0 (1 / 4)) := by
    refine hE₁_diff.differentiableOn.div hE₀_diff.differentiableOn fun h hh => ?_
    exact hE₀_ne_ball h (by simpa [Metric.mem_ball] using hh : ‖h‖ < 1 / 4).le
  have hzeta_diff : DifferentiableOn ℂ zeta (ball 0 (1 / 4)) := by
    refine hE₂_diff.differentiableOn.div hE₀_diff.differentiableOn fun h hh => ?_
    exact hE₀_ne_ball h (by simpa [Metric.mem_ball] using hh : ‖h‖ < 1 / 4).le
  let τ_map : ℂ → ℂ := fun h => deriv wp h / (8 * (ω : ℂ))
  have hτ_diff : DifferentiableOn ℂ τ_map (ball 0 (1 / 4)) :=
    (hwp_diff.deriv isOpen_ball).div_const (8 * (ω : ℂ))
  have hτ_zero : τ_map 0 = 0 := by
    have h1 := (hode 0 (by norm_num)).2.1
    rw [hwp0] at h1
    have h2 : (deriv wp 0 / (2 * (ω : ℂ))) ^ 2 = 0 := by rw [h1]; ring
    have h3 : deriv wp 0 / (2 * (ω : ℂ)) = 0 := sq_eq_zero_iff.mp h2
    have h4 : deriv wp 0 = 0 := (div_eq_zero_iff.mp h3).resolve_right (mul_ne_zero (by norm_num) hω_ne_c)
    dsimp [τ_map]
    rw [h4, zero_div]
  have hτ_deriv : ∀ h : ℂ, ‖h‖ < 1 / 4 →
      HasDerivAt τ_map ((ω : ℂ) * (3 * wp h ^ 2 - 1)) h := by
    intro h hh
    have hdw_diff : DifferentiableAt ℂ (deriv wp) h :=
      (hwp_diff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds (by simpa using hh))
    have hd : HasDerivAt τ_map (deriv (deriv wp) h / (8 * (ω : ℂ))) h :=
      hdw_diff.hasDerivAt.div_const (8 * (ω : ℂ))
    have hode2 : deriv (deriv wp) h = 8 * (ω : ℂ) ^ 2 * (3 * wp h ^ 2 - 1) := (hode h hh).2.2
    have heq : deriv (deriv wp) h / (8 * (ω : ℂ)) = (ω : ℂ) * (3 * wp h ^ 2 - 1) := by
      rw [hode2]; field_simp [hω_ne_c]
    rwa [heq] at hd
  have hwp_eq_u : ∀ h : ℂ, ‖h‖ < 1 / 24 → wp h = uFn (τ_map h) := by
    have hcomp_diff : DifferentiableOn ℂ (fun h => uFn (τ_map h)) (ball 0 (1 / 24)) := by
      refine hu_diff.comp (hτ_diff.mono (Metric.ball_subset_ball (by norm_num))) fun h hh => ?_
      have hh' : ‖h‖ ≤ 1 / 24 := (by simpa [Metric.mem_ball] using hh : ‖h‖ < 1 / 24).le
      rw [Metric.mem_ball, dist_zero_right]
      linarith [htau_bd h hh']
    have hwp_an : AnalyticOnNhd ℂ wp (ball 0 (1 / 24)) :=
      (hwp_diff.mono (Metric.ball_subset_ball (by norm_num))).analyticOnNhd isOpen_ball
    have hcomp_an : AnalyticOnNhd ℂ (fun h => uFn (τ_map h)) (ball 0 (1 / 24)) :=
      hcomp_diff.analyticOnNhd isOpen_ball
    have hev : wp =ᶠ[nhds (0 : ℂ)] (fun h => uFn (τ_map h)) := by
      have hcont1 : ContinuousAt wp 0 :=
        (hwp_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))).continuousAt
      have hcont2 : ContinuousAt (fun h => uFn (τ_map h)) 0 :=
        (hcomp_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))).continuousAt
      have hnh1 : ∀ᶠ h in nhds (0 : ℂ), ‖wp h - 1‖ < 1 / 4 := by
        have h1 : Filter.Tendsto (fun h => wp h - 1) (nhds (0 : ℂ)) (nhds (wp 0 - 1)) :=
          hcont1.tendsto.sub tendsto_const_nhds
        have hwp0' : wp 0 = 1 := hwp0
        rw [hwp0', sub_self] at h1
        exact h1.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1 / 4))
      have hnh2 : ∀ᶠ h in nhds (0 : ℂ), ‖uFn (τ_map h) - 1‖ < 1 / 4 := by
        have h2 : Filter.Tendsto (fun h => uFn (τ_map h) - 1) (nhds (0 : ℂ)) (nhds (uFn (τ_map 0) - 1)) :=
          hcont2.tendsto.sub tendsto_const_nhds
        have hu0' : uFn 0 = 1 := hu0
        rw [hτ_zero, hu0', sub_self] at h2
        exact h2.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1 / 4))
      have hnh3 : ∀ᶠ h in nhds (0 : ℂ), h ∈ ball (0 : ℂ) (1 / 24) :=
        isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num))
      filter_upwards [hnh1, hnh2, hnh3] with h h1 h2 h3
      have hh24 : ‖h‖ < 1 / 24 := by simpa [Metric.mem_ball] using h3
      have hτ_lt : ‖τ_map h‖ < 1 / 7 := by linarith [htau_bd h hh24.le]
      have hcub1 : wp h ^ 3 - wp h = 4 * τ_map h ^ 2 := by
        have ho := (hode h (by linarith)).2.1
        dsimp [τ_map]
        have heq : 4 * (deriv wp h / (8 * (ω : ℂ))) ^ 2 =
            (deriv wp h / (2 * (ω : ℂ))) ^ 2 / 4 := by field_simp [hω_ne_c]; ring
        rw [heq, ho]; ring
      have hcub2 : uFn (τ_map h) ^ 3 - uFn (τ_map h) = 4 * τ_map h ^ 2 := (hug_ode (τ_map h) hτ_lt).1
      have hfac : (wp h - uFn (τ_map h)) *
          (wp h ^ 2 + wp h * uFn (τ_map h) + uFn (τ_map h) ^ 2 - 1) = 0 := by
        linear_combination hcub1 - hcub2
      have hne_quad : wp h ^ 2 + wp h * uFn (τ_map h) + uFn (τ_map h) ^ 2 - 1 ≠ 0 := by
        intro hq
        set a := wp h - 1
        set b' := uFn (τ_map h) - 1
        have hdecomp : (wp h ^ 2 + wp h * uFn (τ_map h) + uFn (τ_map h) ^ 2 - 1) - 2 =
            a ^ 2 + a * b' + b' ^ 2 + 3 * a + 3 * b' := by
          dsimp [a, b']; ring
        have hnorm_le : ‖a ^ 2 + a * b' + b' ^ 2 + 3 * a + 3 * b'‖ < 2 := by
          have ha : ‖a‖ < 1 / 4 := h1
          have hb : ‖b'‖ < 1 / 4 := h2
          have htri : ‖a ^ 2 + a * b' + b' ^ 2 + 3 * a + 3 * b'‖ ≤
              ‖a‖ ^ 2 + ‖a‖ * ‖b'‖ + ‖b'‖ ^ 2 + 3 * ‖a‖ + 3 * ‖b'‖ := by
            have t1 := norm_add_le (a ^ 2 + a * b' + b' ^ 2 + 3 * a) (3 * b')
            have t2 := norm_add_le (a ^ 2 + a * b' + b' ^ 2) (3 * a)
            have t3 := norm_add_le (a ^ 2 + a * b') (b' ^ 2)
            have t4 := norm_add_le (a ^ 2) (a * b')
            simp only [norm_pow, norm_mul, Complex.norm_ofNat] at t1 t2 t3 t4
            linarith
          nlinarith [norm_nonneg a, norm_nonneg b']
        rw [hq, zero_sub] at hdecomp
        have := congrArg norm hdecomp
        rw [norm_neg, Complex.norm_ofNat] at this
        linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne_quad)
    have heqOn := hwp_an.eqOn_of_preconnected_of_eventuallyEq hcomp_an
      (convex_ball (0 : ℂ) (1 / 24)).isPreconnected (Metric.mem_ball_self (by norm_num)) hev
    intro h hh
    exact heqOn (by simpa [Metric.mem_ball] using hh)
  have hzeta_eq_g : ∀ h : ℂ, ‖h‖ < 1 / 24 → zeta h - zeta 0 = gFn (τ_map h) := by
    let diff : ℂ → ℂ := fun h => zeta h - zeta 0 - gFn (τ_map h)
    have hdiff_deriv : ∀ h ∈ ball (0 : ℂ) (1 / 24), HasDerivAt diff 0 h := by
      intro h hh
      have hh24 : ‖h‖ < 1 / 24 := by simpa [Metric.mem_ball] using hh
      have hτ_lt : ‖τ_map h‖ < 1 / 7 := by linarith [htau_bd h hh24.le]
      have hz_d : HasDerivAt zeta (-(2 * (ω : ℂ)) * wp h) h := by
        have hd := (hzeta_diff.differentiableAt (isOpen_ball.mem_nhds
          (by simpa [Metric.mem_ball] using (by linarith : ‖h‖ < 1 / 4)))).hasDerivAt
        rwa [(hode h (by linarith)).1] at hd
      have hg_d : HasDerivAt gFn (-(2 * uFn (τ_map h)) / (3 * uFn (τ_map h) ^ 2 - 1)) (τ_map h) :=
        (hug_ode (τ_map h) hτ_lt).2.2
      have hτ_d : HasDerivAt τ_map ((ω : ℂ) * (3 * wp h ^ 2 - 1)) h :=
        hτ_deriv h (by linarith)
      have hsub_d : HasDerivAt diff
          (-(2 * (ω : ℂ)) * wp h -
            (-(2 * uFn (τ_map h)) / (3 * uFn (τ_map h) ^ 2 - 1)) * ((ω : ℂ) * (3 * wp h ^ 2 - 1))) h :=
        (hz_d.sub_const (zeta 0)).sub (hg_d.comp h hτ_d)
      have hu_eq : uFn (τ_map h) = wp h := (hwp_eq_u h hh24).symm
      have hne : 3 * wp h ^ 2 - 1 ≠ 0 := by
        rw [← hu_eq]; exact (hug_ode (τ_map h) hτ_lt).2.1
      have heq : -(2 * (ω : ℂ)) * wp h -
          (-(2 * uFn (τ_map h)) / (3 * uFn (τ_map h) ^ 2 - 1)) * ((ω : ℂ) * (3 * wp h ^ 2 - 1)) = 0 := by
        rw [hu_eq, mul_comm (ω : ℂ) (3 * wp h ^ 2 - 1), ← mul_assoc, div_mul_cancel₀ _ hne]
        ring
      rwa [heq] at hsub_d
    intro h hh
    have hval : diff h = diff 0 :=
      (convex_ball (0 : ℂ) (1 / 24)).is_const_of_fderivWithin_eq_zero
        (fun w hw => (hdiff_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen isOpen_ball hw, (hdiff_deriv w hw).hasFDerivAt.fderiv]
          ext; simp)
        (by simpa [Metric.mem_ball] using hh) (Metric.mem_ball_self (by norm_num))
    dsimp [diff] at hval
    have hg0' : gFn 0 = 0 := hg0
    rw [sub_self, hτ_zero, hg0', sub_zero] at hval
    exact sub_eq_zero.mp hval
  let φ : ℂ → ℂ := fun τ => 1 / ((ω : ℂ) * (3 * uFn τ ^ 2 - 1))
  have hφ_diff : DifferentiableOn ℂ φ (closedBall 0 (1 / 8)) := by
    have hsub : closedBall (0 : ℂ) (1 / 8) ⊆ ball (0 : ℂ) (1 / 7) :=
      Metric.closedBall_subset_ball (by norm_num)
    refine (differentiableOn_const 1).div
      ((differentiableOn_const (ω : ℂ)).mul
        (((differentiableOn_const 3).mul ((hu_diff.mono hsub).pow 2)).sub
          (differentiableOn_const 1))) fun τ hτ => ?_
    exact mul_ne_zero hω_ne_c (hug_ode τ (by simpa [Metric.mem_ball] using hsub hτ)).2.1
  obtain ⟨hInv, hhInv0, hhInv_diff, hhInv_deriv⟩ :=
    exists_antideriv_on_ball (by norm_num : (0 : ℝ) < 1 / 8) hφ_diff
  have hhInv_bound : ∀ τ : ℂ, ‖τ‖ < 1 / 8 → ‖hInv τ‖ ≤ ‖τ‖ := by
    intro τ hτ
    have hconv : Convex ℝ (closedBall (0 : ℂ) ‖τ‖) := convex_closedBall 0 ‖τ‖
    have hsub : closedBall (0 : ℂ) ‖τ‖ ⊆ ball (0 : ℂ) (1 / 8) :=
      Metric.closedBall_subset_ball hτ
    have hle := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le (f := hInv)
      (f' := φ) (C := 1)
      (fun z hz => (hhInv_deriv z (hsub hz)).hasDerivWithinAt)
      (fun z hz => by
        have hz8 : ‖z‖ ≤ 1 / 8 := (by simpa [Metric.mem_ball] using hsub hz : ‖z‖ < 1 / 8).le
        dsimp [φ]
        rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hω_pos.le]
        have h1 : (1 : ℝ) ≤ ω * ‖3 * uFn z ^ 2 - 1‖ :=
          one_le_mul_of_one_le_of_one_le hω1 (h3u_ge1 z hz8)
        exact div_le_one_of_le₀ h1 (by positivity))
      (Metric.mem_closedBall_self (norm_nonneg τ))
      (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
    simpa [hhInv0] using hle
  have hInv_ident : ∀ τ : ℂ, ‖τ‖ < 1 / 8 →
      wp (hInv τ) = uFn τ ∧ zeta (hInv τ) - zeta 0 = gFn τ := by
    have hτ_cont0 : ContinuousAt τ_map 0 :=
      (hτ_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))).continuousAt
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hτ_cont0 (1 / 8) (by norm_num)
    set δ : ℝ := min (min δ₁ (1 / 24)) (1 / 8)
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos (by norm_num)) (by norm_num)
    have hcomp_id : ∀ h ∈ ball (0 : ℂ) δ, hInv (τ_map h) = h := by
      have hψ_d : ∀ h ∈ ball (0 : ℂ) δ, HasDerivAt (fun w => hInv (τ_map w) - w) 0 h := by
        intro h hh
        have hhδ : ‖h‖ < δ := by rw [Metric.mem_ball, dist_zero_right] at hh; exact hh
        have hh24 : ‖h‖ < 1 / 24 := lt_of_lt_of_le hhδ (le_trans (min_le_left _ _) (min_le_right _ _))
        have hhδ1 : ‖h‖ < δ₁ := lt_of_lt_of_le hhδ (le_trans (min_le_left _ _) (min_le_left _ _))
        have hτ8 : ‖τ_map h‖ < 1 / 8 := by
          have := hδ₁ (by simpa [dist_zero_right] using hhδ1)
          simpa [dist_eq_norm, hτ_zero] using this
        have hd1 := hhInv_deriv (τ_map h) (by simpa [Metric.mem_ball] using hτ8)
        have hd2 := hτ_deriv h (by linarith)
        have hdc : HasDerivAt (fun w => hInv (τ_map w) - w)
            (φ (τ_map h) * ((ω : ℂ) * (3 * wp h ^ 2 - 1)) - 1) h :=
          (hd1.comp h hd2).sub (hasDerivAt_id h)
        have hne : 3 * wp h ^ 2 - 1 ≠ 0 := by
          rw [hwp_eq_u h hh24]
          exact (hug_ode (τ_map h) (by linarith)).2.1
        have heq : φ (τ_map h) * ((ω : ℂ) * (3 * wp h ^ 2 - 1)) - 1 = 0 := by
          dsimp [φ]
          rw [← hwp_eq_u h hh24]
          field_simp [hω_ne_c, hne]
          ring
        rwa [heq] at hdc
      intro h hh
      have hval : hInv (τ_map h) - h = hInv (τ_map 0) - 0 :=
        (convex_ball (0 : ℂ) δ).is_const_of_fderivWithin_eq_zero
          (fun w hw => (hψ_d w hw).differentiableAt.differentiableWithinAt)
          (fun w hw => by
            rw [fderivWithin_of_isOpen isOpen_ball hw, (hψ_d w hw).hasFDerivAt.fderiv]
            ext; simp)
          hh (Metric.mem_ball_self hδ_pos)
      simp only [hτ_zero, hhInv0, sub_self] at hval
      exact sub_eq_zero.mp hval
    have hu0' : uFn 0 = 1 := hu0
    have hφ0 : φ 0 = 1 / (2 * (ω : ℂ)) := by dsimp [φ]; rw [hu0']; ring
    have hφ0_norm : ‖φ 0‖ = 1 / (2 * ω) := by
      rw [hφ0, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg hω_pos.le]
    have hφ_cont0 : ContinuousAt φ 0 :=
      (hφ_diff.differentiableAt (Metric.closedBall_mem_nhds 0 (by norm_num))).continuousAt
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hφ_cont0 (1 / (4 * ω)) (by positivity)
    set ε : ℝ := min (min δ₂ δ) (1 / 8)
    have hε_pos : 0 < ε := lt_min (lt_min hδ₂_pos hδ_pos) (by norm_num)
    have hhInv_inj : ∀ τ₁ ∈ ball (0 : ℂ) ε, ∀ τ₂ ∈ ball (0 : ℂ) ε,
        hInv τ₁ = hInv τ₂ → τ₁ = τ₂ := by
      intro τ₁ h1 τ₂ h2 heq
      have hsub : ball (0 : ℂ) ε ⊆ ball (0 : ℂ) (1 / 8) :=
        Metric.ball_subset_ball (min_le_right _ _)
      have hlip := (convex_ball (0 : ℂ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun z => hInv z - φ 0 * z) (f' := fun z => φ z - φ 0) (C := 1 / (4 * ω))
        (fun z hz => ((hhInv_deriv z (hsub hz)).sub
          ((hasDerivAt_id z).const_mul (φ 0) |> fun hd => by simpa using hd)).hasDerivWithinAt)
        (fun z hz => by
          have hzε : ‖z‖ < ε := by rw [Metric.mem_ball, dist_zero_right] at hz; exact hz
          have hz2 : ‖z‖ < δ₂ := lt_of_lt_of_le hzε
            (le_trans (min_le_left _ _) (min_le_left _ _))
          have hdist := hδ₂ (by rw [dist_zero_right]; exact hz2)
          rw [dist_eq_norm] at hdist
          exact hdist.le)
        h2 h1
      have hdiff_eq : (hInv τ₁ - φ 0 * τ₁) - (hInv τ₂ - φ 0 * τ₂) = -(φ 0 * (τ₁ - τ₂)) := by
        rw [heq]; ring
      rw [hdiff_eq, norm_neg, norm_mul, hφ0_norm] at hlip
      have hnorm0 : ‖τ₁ - τ₂‖ = 0 := by
        by_contra hne
        have hpos : 0 < ‖τ₁ - τ₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        have hlt : (1 / (4 * ω)) * ‖τ₁ - τ₂‖ < (1 / (2 * ω)) * ‖τ₁ - τ₂‖ := by
          apply mul_lt_mul_of_pos_right _ hpos
          exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
        linarith
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hτ_hInv_cont0 : ContinuousAt (fun τ => τ_map (hInv τ)) 0 := by
      have hc1 : ContinuousAt hInv 0 :=
        (hhInv_diff.differentiableAt (isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num)))).continuousAt
      have hc2 : ContinuousAt τ_map (hInv 0) := by rw [hhInv0]; exact hτ_cont0
      exact hc2.comp hc1
    obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.continuousAt_iff.mp hτ_hInv_cont0 ε hε_pos
    set η : ℝ := min δ₃ ε
    have hη_pos : 0 < η := lt_min hδ₃_pos hε_pos
    have hτ_inv_ev : ∀ τ ∈ ball (0 : ℂ) η, τ_map (hInv τ) = τ := by
      intro τ hτ
      have hτ_η : ‖τ‖ < η := by rw [Metric.mem_ball, dist_zero_right] at hτ; exact hτ
      have hτ_ε : τ ∈ ball (0 : ℂ) ε := Metric.ball_subset_ball (min_le_right _ _) hτ
      have hτ_8 : ‖τ‖ < 1 / 8 := lt_of_lt_of_le hτ_η (le_trans (min_le_right _ _) (min_le_right _ _))
      have hhInv_δ : hInv τ ∈ ball (0 : ℂ) δ := by
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt (hhInv_bound τ hτ_8)
          (lt_of_lt_of_le hτ_η (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))))
      have hτ_hInv_ε : τ_map (hInv τ) ∈ ball (0 : ℂ) ε := by
        have h1 := hδ₃ (by rw [dist_zero_right]; exact lt_of_lt_of_le hτ_η (min_le_left _ _))
        simpa [Metric.mem_ball, dist_eq_norm, hhInv0, hτ_zero] using h1
      exact hhInv_inj (τ_map (hInv τ)) hτ_hInv_ε τ hτ_ε (hcomp_id (hInv τ) hhInv_δ)
    have hwp_hInv_diff : DifferentiableOn ℂ (fun τ => wp (hInv τ)) (ball 0 (1 / 8)) := by
      refine hwp_diff.comp hhInv_diff fun τ hτ => ?_
      have hτ8 : ‖τ‖ < 1 / 8 := by simpa [Metric.mem_ball] using hτ
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hhInv_bound τ hτ8]
    have hzeta_hInv_diff : DifferentiableOn ℂ (fun τ => zeta (hInv τ) - zeta 0) (ball 0 (1 / 8)) := by
      refine (hzeta_diff.comp hhInv_diff fun τ hτ => ?_).sub (differentiableOn_const _)
      have hτ8 : ‖τ‖ < 1 / 8 := by simpa [Metric.mem_ball] using hτ
      rw [Metric.mem_ball, dist_zero_right]
      linarith [hhInv_bound τ hτ8]
    have hwp_eqOn := (hwp_hInv_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      ((hu_diff.mono (Metric.ball_subset_ball (by norm_num))).analyticOnNhd isOpen_ball)
      (convex_ball (0 : ℂ) (1 / 8)).isPreconnected (Metric.mem_ball_self (by norm_num)) (by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos)] with τ hτ
        have hτ_η : ‖τ‖ < η := by rw [Metric.mem_ball, dist_zero_right] at hτ; exact hτ
        have hτ8 : ‖τ‖ < 1 / 8 :=
          lt_of_lt_of_le hτ_η (le_trans (min_le_right _ _) (min_le_right _ _))
        have hh24 : ‖hInv τ‖ < 1 / 24 := by
          have h1 := hhInv_bound τ hτ8
          have h2 : ‖τ‖ < δ := lt_of_lt_of_le hτ_η
            (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
          have h3 : δ ≤ 1 / 24 := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith
        rw [hwp_eq_u (hInv τ) hh24, hτ_inv_ev τ hτ])
    have hzeta_eqOn := (hzeta_hInv_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      ((hg_diff.mono (Metric.ball_subset_ball (by norm_num))).analyticOnNhd isOpen_ball)
      (convex_ball (0 : ℂ) (1 / 8)).isPreconnected (Metric.mem_ball_self (by norm_num)) (by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos)] with τ hτ
        have hτ_η : ‖τ‖ < η := by rw [Metric.mem_ball, dist_zero_right] at hτ; exact hτ
        have hτ8 : ‖τ‖ < 1 / 8 :=
          lt_of_lt_of_le hτ_η (le_trans (min_le_right _ _) (min_le_right _ _))
        have hh24 : ‖hInv τ‖ < 1 / 24 := by
          have h1 := hhInv_bound τ hτ8
          have h2 : ‖τ‖ < δ := lt_of_lt_of_le hτ_η
            (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _)))
          have h3 : δ ≤ 1 / 24 := le_trans (min_le_left _ _) (min_le_right _ _)
          linarith
        rw [hzeta_eq_g (hInv τ) hh24, hτ_inv_ev τ hτ])
    intro τ hτ
    have hmem : τ ∈ ball (0 : ℂ) (1 / 8) := by simpa [Metric.mem_ball] using hτ
    exact ⟨hwp_eqOn hmem, hzeta_eqOn hmem⟩
  intro K L S c a b₀ e hK1 hL1 hS1 he0
  set z₀ : ℂ := (a : ℂ) + (b₀ : ℂ) * Complex.I
  set X : ℂ := ((1 + 2 * (a : ℂ) - 2 * (b₀ : ℂ) * Complex.I) / 4) * ((Real.pi / ω : ℝ) : ℂ)
  set G : ℂ → ℂ := fun z =>
    ∑ k : Fin K, ∑ l : Fin L,
      c (k, l) * E₀ z ^ (K - k.1 + (L - l.1)) * E₂ z ^ k.1 * E₁ z ^ l.1
  set F_tau : ℂ → ℂ := fun τ =>
    ∑ k : Fin K, ∑ l : Fin L, c (k, l) * (X + gFn τ) ^ k.1 * uFn τ ^ l.1
  set A : ℕ → ℂ := fun s =>
    ∑ k : Fin K, ∑ l : Fin L, c (k, l) *
      ∑ j ∈ Finset.range (k.1 + 1), (k.1.choose j : ℂ) * X ^ (k.1 - j) *
        ∑ r ∈ Finset.range (s + 1),
          (powSeriesAux gS j r : ℂ) * (powSeriesAux uS l.1 (s - r) : ℂ)
  have hG_factor : ∀ (h : ℂ), ‖h‖ ≤ 1 / 4 →
      G (z₀ + h) = E₀ (z₀ + h) ^ (K + L) *
        ∑ k : Fin K, ∑ l : Fin L,
          c (k, l) * (X + (zeta h - zeta 0)) ^ k.1 * wp h ^ l.1 := by
    intro h hh
    have hper := hperiod a b₀ h hh
    have hE₀_ne : E₀ (z₀ + h) ≠ 0 := by
      intro h0
      have hge : (1 / 10 : ℝ) ≤ ‖E₀ (z₀ + h)‖ := hper.1
      rw [h0, norm_zero] at hge
      linarith
    have hwp_shift : E₁ (z₀ + h) / E₀ (z₀ + h) = wp h := hper.2.1
    have hzeta_shift : E₂ (z₀ + h) / E₀ (z₀ + h) = X + (zeta h - zeta 0) := by
      have h1 : E₂ (z₀ + h) / E₀ (z₀ + h) =
          zeta h + ((2 * (a : ℂ) - 2 * (b₀ : ℂ) * Complex.I) / 4) * ((Real.pi / ω : ℝ) : ℂ) := hper.2.2
      have hzeta0' : zeta 0 = (1 / 4 : ℂ) * ((Real.pi / ω : ℝ) : ℂ) := hzeta0
      dsimp [X]
      rw [h1, hzeta0']
      ring
    dsimp [G]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hk : k.1 ≤ K := k.2.le
    have hl : l.1 ≤ L := l.2.le
    have hexp : K + L = (K - k.1 + (L - l.1)) + k.1 + l.1 := by omega
    have hE1_eq : E₁ (z₀ + h) = E₀ (z₀ + h) * wp h := by
      rw [← hwp_shift, mul_div_cancel₀ _ hE₀_ne]
    have hE2_eq : E₂ (z₀ + h) = E₀ (z₀ + h) * (X + (zeta h - zeta 0)) := by
      rw [← hzeta_shift, mul_div_cancel₀ _ hE₀_ne]
    have hfac : ∀ (c0 e0 x0 w0 : ℂ) (a0 b0 d0 : ℕ),
        c0 * e0 ^ a0 * (e0 * x0) ^ b0 * (e0 * w0) ^ d0 =
          e0 ^ (a0 + b0 + d0) * (c0 * x0 ^ b0 * w0 ^ d0) := fun c0 e0 x0 w0 a0 b0 d0 => by
      rw [mul_pow, mul_pow, pow_add, pow_add]; ring
    change c (k, l) * E₀ (z₀ + h) ^ (K - k.1 + (L - l.1)) * E₂ (z₀ + h) ^ k.1 * E₁ (z₀ + h) ^ l.1 =
      E₀ (z₀ + h) ^ (K + L) * (c (k, l) * (X + (zeta h - zeta 0)) ^ k.1 * wp h ^ l.1)
    rw [hE1_eq, hE2_eq, hexp]
    exact hfac (c (k, l)) (E₀ (z₀ + h)) (X + (zeta h - zeta 0)) (wp h) (K - k.1 + (L - l.1)) k.1 l.1
  have hF_series : ∀ τ : ℂ, ‖τ‖ < 1 / 7 →
      Summable (fun s : ℕ => ‖A s * τ ^ s‖) ∧ HasSum (fun s : ℕ => A s * τ ^ s) (F_tau τ) :=
    fun τ hτ => combo_hasSum c X τ (hsum_ug τ hτ).1 (hsum_ug τ hτ).2
  constructor
  · intro hA_le
    refine forward_bridge_aux hS1 he0 hE₀_diff hE₀_bd
      (hτ_diff.mono (Metric.ball_subset_ball (by norm_num))) hτ_zero htau_bd hF_series ?_ hA_le
    intro h hh
    rw [hG_factor h (by linarith)]
    congr 1
    dsimp [F_tau]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hwp_eq_u h hh, hzeta_eq_g h hh]
  · intro hG_small
    refine backward_bridge_aux (E₀ := E₀) he0 hhInv_bound (fun h hh => (hperiod a b₀ h hh).1) ?_ hF_series hG_small
    intro τ hτ8
    have hh_le : ‖hInv τ‖ ≤ 1 / 4 := by linarith [hhInv_bound τ hτ8]
    change G (z₀ + hInv τ) = E₀ (z₀ + hInv τ) ^ (K + L) * F_tau τ
    rw [hG_factor (hInv τ) hh_le]
    congr 1
    dsimp [F_tau]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [(hInv_ident τ hτ8).1, (hInv_ident τ hτ8).2]

end OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
