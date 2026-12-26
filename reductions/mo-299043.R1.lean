import OMAStatements.S_mo_299043
import Mathlib

-- Credit: @bigdegenenergy

/-!
Reduction of `mo-299043`: Cubic-Drift Diffusion Semigroup Compactness

Decomposes `OMA.S_mo_299043.main` into three independent analytic components at `a = 1`:
- `H1`: Existence of the symmetric, nonnegative, Hilbert-Schmidt Sturm-Liouville resolvent kernel
  family `G α x y` (`α > 0`) for `L = ∂² - x³ ∂` with respect to `speedMeasure 1`.
- `H2`: Spectral theorem for injective symmetric Hilbert-Schmidt integral operators on
  `L²(speedMeasure 1)`.
- `H3`: Nonnegativity and ultracontractive `L∞` bound for `L²(speedMeasure 1)`-normalized
  `C²` eigenfunctions of `ψ'' - x³ ψ' = -λ ψ`.

This reduction constructs the diffusion kernel `K₁ t x y = ∑' k, exp(-λ_k t) ψ_k(x) ψ_k(y)`
for `a = 1`, establishes all properties of `IsDiffusionKernel 1 K₁` (including positivity via
iterated resolvents and the generator limit on `C_c^∞`), proves compactness of `applyKernel` on
`Lᵖ(speedMeasure 1)` for every `1 ≤ p ≤ ∞`, and scales from `a = 1` to all `a > 0`.
-/

namespace OMA.R_mo_299043_R1

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal NNReal BigOperators

noncomputable section

open OMA.S_mo_299043

def H1 : Prop :=
  let μ := speedMeasure 1
  ∃ G : ℝ → ℝ → ℝ → ℝ,
    (∀ α : ℝ, 0 < α →
      Continuous (fun xy : ℝ × ℝ => G α xy.1 xy.2) ∧
      (∀ x y, 0 ≤ G α x y ∧ G α x y = G α y x) ∧
      (∀ x y, G α x y ≤ G α x x) ∧
      Integrable (fun xy : ℝ × ℝ => (G α xy.1 xy.2) ^ 2) (μ.prod μ) ∧
      (∀ x, Integrable (G α x) μ ∧ (∫ y, G α x y ∂μ) = 1 / α)) ∧
    (∀ α β : ℝ, 0 < α → 0 < β → ∀ x z,
      G α x z - G β x z = (β - α) * ∫ y, G α x y * G β y z ∂μ) ∧
    (∀ α : ℝ, 0 < α → ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ x,
      ∫ y, G α x y * (α * φ y - (deriv (deriv φ) y - y ^ 3 * deriv φ y)) ∂μ = φ x) ∧
    (∀ (lam : ℝ) (ψ : ℝ → ℝ), MemLp ψ 2 μ →
      (∀ x, ψ x = (1 + lam) * ∫ y, G 1 x y * ψ y ∂μ) →
      ContDiff ℝ 2 ψ ∧ ∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x) ∧
    (∀ f : ℝ → ℝ, MemLp f 2 μ →
      (∀ᵐ x ∂μ, ∫ y, G 1 x y * f y ∂μ = 0) → f =ᵐ[μ] 0)

def H2 : Prop :=
  let μ := speedMeasure 1
  ∀ G : ℝ → ℝ → ℝ,
    Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2) →
    (∀ x y, G x y = G y x) →
    Integrable (fun xy : ℝ × ℝ => (G xy.1 xy.2) ^ 2) (μ.prod μ) →
    (∀ x y, |G x y| ≤ |G x x|) →
    (∀ f : ℝ → ℝ, MemLp f 2 μ → (∀ᵐ x ∂μ, ∫ y, G x y * f y ∂μ = 0) → f =ᵐ[μ] 0) →
    ∃ (ν : ℕ → ℝ) (ψ : ℕ → ℝ → ℝ),
      (∀ k, ν k ≠ 0) ∧
      Summable (fun k => (ν k) ^ 2) ∧
      (∀ k, MemLp (ψ k) 2 μ) ∧
      (∀ j k, ∫ x, ψ j x * ψ k x ∂μ = if j = k then 1 else 0) ∧
      (∀ k x, ∫ y, G x y * ψ k y ∂μ = ν k * ψ k x) ∧
      (∀ f : ℝ → ℝ, MemLp f 2 μ →
        HasSum (fun k => (∫ x, f x * ψ k x ∂μ) ^ 2) (∫ x, (f x) ^ 2 ∂μ))

def H3 : Prop :=
  let μ := speedMeasure 1
  ∀ (lam : ℝ) (ψ : ℝ → ℝ),
    ContDiff ℝ 2 ψ →
    (∀ x, deriv (deriv ψ) x - x ^ 3 * deriv ψ x = -lam * ψ x) →
    Integrable (fun x => (ψ x) ^ 2) μ →
    (∫ x, (ψ x) ^ 2 ∂μ) = 1 →
    0 ≤ lam ∧
      ∀ x, |ψ x| ≤ (3 + 2 * Real.sqrt lam) * Real.exp ((3 / 8) * (4 * lam + 1) ^ ((2 : ℝ) / 3))

section Helpers

/-! Section 1: Basic measure properties of `speedMeasure a` -/

private lemma quartic_ge_abs_sub_one (x : ℝ) : |x| - 1 ≤ x ^ 4 / 4 := by
  have h1 : 0 ≤ (|x| ^ 2 - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg _
  have h3 : |x| ^ 4 = x ^ 4 := by
    have := sq_abs x
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [this]
      _ = x ^ 4 := by ring
  nlinarith

private lemma integrable_speedDensity {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => Real.exp (-a * x ^ 4 / 4)) volume := by
  have hdom : Integrable (fun x : ℝ => Real.exp a * Real.exp (-a * |x|)) volume := by
    refine Integrable.const_mul ?_ _
    have h1 : IntegrableOn (fun x : ℝ => Real.exp (-a * x)) (Ioi 0) volume :=
      integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0
    have h2 : IntegrableOn (fun x : ℝ => Real.exp (a * x)) (Iic 0) volume :=
      integrableOn_exp_mul_Iic ha 0
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    refine IntegrableOn.union ?_ ?_
    · refine h2.congr_fun (fun x hx => ?_) measurableSet_Iic
      rw [abs_of_nonpos hx]; ring_nf
    · refine h1.congr_fun (fun x hx => ?_) measurableSet_Ioi
      rw [abs_of_pos hx]
  refine hdom.mono' (by fun_prop) (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hq := quartic_ge_abs_sub_one x
  nlinarith

private lemma speedMeasure_isFinite {a : ℝ} (ha : 0 < a) : IsFiniteMeasure (speedMeasure a) := by
  unfold speedMeasure
  exact isFiniteMeasure_withDensity_ofReal (integrable_speedDensity ha).hasFiniteIntegral

private lemma speedMeasure_univ_pos {a : ℝ} (ha : 0 < a) : 0 < speedMeasure a Set.univ := by
  unfold speedMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hsub : ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (Real.exp (-a * x ^ 4 / 4)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (-a * x ^ 4 / 4)) :=
    setLIntegral_le_lintegral _ _
  refine lt_of_lt_of_le ?_ hsub
  have hmin : ∀ x ∈ Ioo (0 : ℝ) 1,
      ENNReal.ofReal (Real.exp (-a / 4)) ≤ ENNReal.ofReal (Real.exp (-a * x ^ 4 / 4)) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hx4 : x ^ 4 ≤ 1 := pow_le_one₀ (le_of_lt hx.1) (le_of_lt hx.2)
    nlinarith
  have hle := setLIntegral_mono' (μ := volume) measurableSet_Ioo hmin
  refine lt_of_lt_of_le ?_ hle
  rw [setLIntegral_const, Real.volume_Ioo]
  simp only [sub_zero, ENNReal.ofReal_one, mul_one]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

private lemma speedMeasure_ne_zero {a : ℝ} (ha : 0 < a) : speedMeasure a ≠ 0 := by
  intro h
  have := speedMeasure_univ_pos ha
  rw [h] at this
  simp at this

private lemma speedMeasure_pos_of_isOpen {a : ℝ} (ha : 0 < a) {s : Set ℝ}
    (hs : IsOpen s) (hne : s.Nonempty) : 0 < speedMeasure a s := by
  rcases hne with ⟨x₀, hx₀⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs x₀ hx₀
  have hsub : Ioo (x₀ - r) (x₀ + r) ⊆ s := by
    intro x hx
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  unfold speedMeasure
  rw [withDensity_apply _ measurableSet_Ioo]
  set M := max (|x₀ - r|) (|x₀ + r|)
  have hmin : ∀ x ∈ Ioo (x₀ - r) (x₀ + r),
      ENNReal.ofReal (Real.exp (-a * M ^ 4 / 4)) ≤ ENNReal.ofReal (Real.exp (-a * x ^ 4 / 4)) := by
    intro x hx
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hax : |x| ≤ M := by
      rw [abs_le]
      constructor
      · have h1 : -(x₀ - r) ≤ |x₀ - r| := neg_le_abs _
        have h2 : |x₀ - r| ≤ M := le_max_left _ _
        linarith [hx.1]
      · have h1 : x₀ + r ≤ |x₀ + r| := le_abs_self _
        have h2 : |x₀ + r| ≤ M := le_max_right _ _
        linarith [hx.2]
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
    have hx4 : x ^ 4 ≤ M ^ 4 := by
      have hsq : x ^ 2 ≤ M ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
      nlinarith [sq_nonneg x, sq_nonneg M]
    nlinarith
  refine lt_of_lt_of_le ?_ (setLIntegral_mono' measurableSet_Ioo hmin)
  rw [setLIntegral_const, Real.volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    (ENNReal.ofReal_pos.mpr (by linarith)).ne'

private lemma eq_of_ae_eq_speedMeasure {a : ℝ} (ha : 0 < a) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : f =ᵐ[speedMeasure a] g) : f = g := by
  ext x
  by_contra hne
  have hopen : IsOpen {y : ℝ | f y ≠ g y} := isOpen_ne_fun hf hg
  have hpos : 0 < speedMeasure a {y : ℝ | f y ≠ g y} :=
    speedMeasure_pos_of_isOpen ha hopen ⟨x, hne⟩
  have hzero : speedMeasure a {y : ℝ | f y ≠ g y} = 0 := by
    simpa [EventuallyEq, ae_iff] using h
  exact hpos.ne' hzero

private lemma memLp_of_continuous_bounded {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} {C : ℝ}
    (hf : Continuous f) (hb : ∀ x, |f x| ≤ C) (p : ℝ≥0∞) : MemLp f p (speedMeasure a) := by
  have := speedMeasure_isFinite ha
  exact MemLp.of_bound hf.aestronglyMeasurable C (Eventually.of_forall fun x => by simpa using hb x)

private lemma memLp_two_of_integrable_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hmeas : AEStronglyMeasurable f μ) (hsq : Integrable (fun x => (f x) ^ 2) μ) :
    MemLp f 2 μ := by
  refine ⟨hmeas, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  have hfin : ∫⁻ x, ‖(f x) ^ 2‖ₑ ∂μ < ⊤ := hsq.hasFiniteIntegral
  have heq : (fun x => ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal) = fun x => ‖(f x) ^ 2‖ₑ := by
    ext x
    rw [ENNReal.toReal_ofNat, ENNReal.rpow_two, Real.enorm_eq_ofReal_abs,
      Real.enorm_eq_ofReal_abs, abs_pow, ENNReal.ofReal_pow (abs_nonneg _)]
  simpa [heq] using hfin

private lemma integrable_sq_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) : Integrable (fun x => (f x) ^ 2) μ :=
  (hf.integrable_mul hf).congr (Eventually.of_forall fun x => by simp [Pi.mul_apply, sq])

/-! Section 2: Elementary decay bound for ultracontractivity -/

private lemma rpow_two_thirds_le (u K : ℝ) (hu : 0 ≤ u) (hK : 0 < K) :
    u ^ ((2 : ℝ) / 3) ≤ u / K + K ^ 2 := by
  by_cases h : u ≤ K ^ 3
  · have h1 : u ^ ((2 : ℝ) / 3) ≤ (K ^ 3) ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow hu h (by positivity)
    have h2 : (K ^ 3) ^ ((2 : ℝ) / 3) = K ^ 2 := by
      rw [← Real.rpow_natCast K 3, ← Real.rpow_mul hK.le]
      norm_num
    have h3 : 0 ≤ u / K := div_nonneg hu hK.le
    linarith
  · push Not at h
    have h1 : K ≤ u ^ ((1 : ℝ) / 3) := by
      have hK3 : (K ^ 3) ^ ((1 : ℝ) / 3) = K := by
        rw [← Real.rpow_natCast K 3, ← Real.rpow_mul hK.le]
        norm_num
      rw [← hK3]
      exact Real.rpow_le_rpow (by positivity) h.le (by positivity)
    have h2 : K * u ^ ((2 : ℝ) / 3) ≤ u := by
      calc K * u ^ ((2 : ℝ) / 3)
          ≤ u ^ ((1 : ℝ) / 3) * u ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hu _)
        _ = u ^ ((1 : ℝ) / 3 + (2 : ℝ) / 3) := (Real.rpow_add' hu (by norm_num)).symm
        _ = u := by norm_num
    have h3 : u ^ ((2 : ℝ) / 3) ≤ u / K := (le_div_iff₀ hK).mpr (by linarith)
    nlinarith [sq_nonneg K]

private lemma spectral_weight_bound {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ lam : ℝ, 0 ≤ lam →
      Real.exp (-lam * t) *
        ((3 + 2 * Real.sqrt lam) * Real.exp ((3 / 8) * (4 * lam + 1) ^ ((2 : ℝ) / 3))) ^ 2 *
        (1 + lam) ^ 2 ≤ C := by
  set K : ℝ := 6 / t
  have hK : 0 < K := by positivity
  set C1 : ℝ := Real.exp (t / 8 + (3 / 4) * K ^ 2)
  set C2 : ℝ := 25 * 24 * (2 / t) ^ 4 * Real.exp (t / 2)
  refine ⟨C1 * C2 + 1, by positivity, fun lam hlam => ?_⟩
  have hpow : (4 * lam + 1) ^ ((2 : ℝ) / 3) ≤ (4 * lam + 1) / K + K ^ 2 :=
    rpow_two_thirds_le (4 * lam + 1) K (by linarith) hK
  have hexp1 : Real.exp (-lam * t) *
      (Real.exp ((3 / 8) * (4 * lam + 1) ^ ((2 : ℝ) / 3))) ^ 2 ≤
      C1 * Real.exp (-(t / 2) * lam) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have hC1 : C1 * Real.exp (-(t / 2) * lam) =
        Real.exp (t / 8 + (3 / 4) * K ^ 2 + -(t / 2) * lam) := (Real.exp_add _ _).symm
    rw [hC1]
    apply Real.exp_le_exp.mpr
    have hKeq : (3 / 4 : ℝ) * ((4 * lam + 1) / K) = (t / 2) * lam + t / 8 := by
      dsimp [K]; field_simp; ring
    nlinarith
  have hsqrt : Real.sqrt lam ≤ 1 + lam := by
    have hsq : Real.sqrt lam ^ 2 ≤ (1 + lam) ^ 2 := by
      rw [Real.sq_sqrt hlam]; nlinarith [sq_nonneg lam]
    nlinarith [Real.sqrt_nonneg lam]
  have hpoly1 : (3 + 2 * Real.sqrt lam) ^ 2 * (1 + lam) ^ 2 ≤ 25 * (1 + lam) ^ 4 := by
    have h0 : 0 ≤ 3 + 2 * Real.sqrt lam := by positivity
    have h1 : 3 + 2 * Real.sqrt lam ≤ 5 * (1 + lam) := by linarith
    have h2 : (3 + 2 * Real.sqrt lam) ^ 2 ≤ (5 * (1 + lam)) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 + lam)]
  have hexp_pow4 : ∀ x : ℝ, 0 ≤ x → x ^ 4 / 24 ≤ Real.exp x := by
    intro x hx
    have hsum := Real.sum_le_exp_of_nonneg hx 5
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hsum
    norm_num [Nat.factorial] at hsum
    nlinarith [sq_nonneg x, pow_nonneg hx 3]
  have hpoly2 : (1 + lam) ^ 4 ≤ 24 * (2 / t) ^ 4 * Real.exp ((t / 2) * (1 + lam)) := by
    have hx := hexp_pow4 ((t / 2) * (1 + lam)) (by positivity)
    have hmul : ((t / 2) * (1 + lam)) ^ 4 = (t / 2) ^ 4 * (1 + lam) ^ 4 := mul_pow _ _ 4
    rw [hmul] at hx
    have hinv : (2 / t) ^ 4 * (t / 2) ^ 4 = 1 := by
      rw [← mul_pow]; have : (2 / t) * (t / 2) = 1 := by field_simp
      rw [this, one_pow]
    have h1 : (t / 2) ^ 4 * (1 + lam) ^ 4 ≤ 24 * Real.exp ((t / 2) * (1 + lam)) := by linarith
    calc (1 + lam) ^ 4 = ((2 / t) ^ 4 * (t / 2) ^ 4) * (1 + lam) ^ 4 := by rw [hinv, one_mul]
      _ = (2 / t) ^ 4 * ((t / 2) ^ 4 * (1 + lam) ^ 4) := by ring
      _ ≤ (2 / t) ^ 4 * (24 * Real.exp ((t / 2) * (1 + lam))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 24 * (2 / t) ^ 4 * Real.exp ((t / 2) * (1 + lam)) := by ring
  have hcomb : Real.exp (-(t / 2) * lam) * (25 * (1 + lam) ^ 4) ≤ C2 := by
    have h1 := mul_le_mul_of_nonneg_left hpoly2
      (show (0 : ℝ) ≤ 25 * Real.exp (-(t / 2) * lam) by positivity)
    have h2 : Real.exp (-(t / 2) * lam) * Real.exp ((t / 2) * (1 + lam)) = Real.exp (t / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-(t / 2) * lam) * (25 * (1 + lam) ^ 4)
        = 25 * Real.exp (-(t / 2) * lam) * (1 + lam) ^ 4 := by ring
      _ ≤ 25 * Real.exp (-(t / 2) * lam) *
            (24 * (2 / t) ^ 4 * Real.exp ((t / 2) * (1 + lam))) := h1
      _ = 25 * 24 * (2 / t) ^ 4 *
            (Real.exp (-(t / 2) * lam) * Real.exp ((t / 2) * (1 + lam))) := by ring
      _ = C2 := by rw [h2]
  have hgoal : Real.exp (-lam * t) *
      ((3 + 2 * Real.sqrt lam) * Real.exp ((3 / 8) * (4 * lam + 1) ^ ((2 : ℝ) / 3))) ^ 2 *
      (1 + lam) ^ 2 ≤ C1 * C2 := by
    calc Real.exp (-lam * t) *
          ((3 + 2 * Real.sqrt lam) * Real.exp ((3 / 8) * (4 * lam + 1) ^ ((2 : ℝ) / 3))) ^ 2 *
          (1 + lam) ^ 2
        = (Real.exp (-lam * t) * (Real.exp ((3 / 8) * (4 * lam + 1) ^ ((2 : ℝ) / 3))) ^ 2) *
          ((3 + 2 * Real.sqrt lam) ^ 2 * (1 + lam) ^ 2) := by ring
      _ ≤ (C1 * Real.exp (-(t / 2) * lam)) * (25 * (1 + lam) ^ 4) := by
          apply mul_le_mul hexp1 hpoly1 (by positivity) (by positivity)
      _ = C1 * (Real.exp (-(t / 2) * lam) * (25 * (1 + lam) ^ 4)) := by ring
      _ ≤ C1 * C2 := mul_le_mul_of_nonneg_left hcomb (by positivity)
  linarith

/-! Section 3: Helper lemmas for `Lᵖ` and Hilbert-Schmidt operators -/

private lemma parseval_inner {μ : Measure ℝ} {ψ : ℕ → ℝ → ℝ}
    (hψ : ∀ k, MemLp (ψ k) 2 μ)
    (hparseval : ∀ f : ℝ → ℝ, MemLp f 2 μ →
      HasSum (fun k => (∫ x, f x * ψ k x ∂μ) ^ 2) (∫ x, (f x) ^ 2 ∂μ))
    {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    HasSum (fun k => (∫ x, f x * ψ k x ∂μ) * (∫ x, g x * ψ k x ∂μ)) (∫ x, f x * g x ∂μ) := by
  have h1 := hparseval (fun x => f x + g x) (hf.add hg)
  have h2 := hparseval (fun x => f x - g x) (hf.sub hg)
  have hsub := (h1.sub h2).mul_left (1 / 4 : ℝ)
  have hterm : (fun k => (1 / 4 : ℝ) * ((∫ x, (f x + g x) * ψ k x ∂μ) ^ 2 -
      (∫ x, (f x - g x) * ψ k x ∂μ) ^ 2)) =
      (fun k => (∫ x, f x * ψ k x ∂μ) * (∫ x, g x * ψ k x ∂μ)) := by
    ext k
    have hif := hf.integrable_mul (hψ k)
    have hig := hg.integrable_mul (hψ k)
    have hadd : ∫ x, (f x + g x) * ψ k x ∂μ =
        (∫ x, f x * ψ k x ∂μ) + ∫ x, g x * ψ k x ∂μ := by
      simpa [add_mul] using integral_add hif hig
    have hsub' : ∫ x, (f x - g x) * ψ k x ∂μ =
        (∫ x, f x * ψ k x ∂μ) - ∫ x, g x * ψ k x ∂μ := by
      simpa [sub_mul] using integral_sub hif hig
    rw [hadd, hsub']; ring
  have htot : (1 / 4 : ℝ) * ((∫ x, (f x + g x) ^ 2 ∂μ) - ∫ x, (f x - g x) ^ 2 ∂μ) =
      ∫ x, f x * g x ∂μ := by
    have hA : Integrable (fun x => (f x + g x) ^ 2) μ := integrable_sq_of_memLp_two (hf.add hg)
    have hB : Integrable (fun x => (f x - g x) ^ 2) μ := integrable_sq_of_memLp_two (hf.sub hg)
    rw [← integral_sub hA hB, ← integral_const_mul]
    congr 1; ext x; ring
  rwa [hterm, htot] at hsub

private lemma memLp_one_of_memLp {μ : Measure ℝ} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → ℝ} (hf : MemLp f p μ) :
    MemLp f 1 μ ∧ ∫ x, |f x| ∂μ ≤ lpNorm f p μ * (μ.real Set.univ) ^ (1 - p.toReal⁻¹) := by
  have h1 : MemLp f 1 μ := hf.mono_exponent hp
  refine ⟨h1, ?_⟩
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable
  have hexp_nn : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hne
    · simp
    · have hp1 : (1 : ℝ) ≤ p.toReal := by
        have := ENNReal.toReal_mono hne hp
        simpa using this
      simp only [ENNReal.toReal_one, div_one, one_div]
      linarith [inv_le_one_of_one_le₀ hp1]
  have htoReal : (eLpNorm f 1 μ).toReal ≤
      (eLpNorm f p μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal)).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hexp_nn (measure_ne_top μ Set.univ))) he
  rw [toReal_eLpNorm h1.aestronglyMeasurable, lpNorm_one_eq_integral_norm h1.aestronglyMeasurable,
    ENNReal.toReal_mul, toReal_eLpNorm hf.aestronglyMeasurable, ← ENNReal.toReal_rpow] at htoReal
  simpa [Measure.real, Real.norm_eq_abs, one_div] using htoReal

private lemma lpNorm_le_const_mul_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℝ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : AEStronglyMeasurable f μ) (hb : ∀ x, |f x| ≤ C) :
    lpNorm f p μ ≤ C * (μ.real Set.univ) ^ p.toReal⁻¹ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (zero_lt_one : (0 : ℝ≥0∞) < 1) hp).ne'
  have hconst_mem : MemLp (fun _ : ℝ => C) p μ := memLp_const C
  have hle : eLpNorm f p μ ≤ eLpNorm (fun _ : ℝ => C) p μ :=
    eLpNorm_mono_ae (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs, abs_of_nonneg hC] using hb x)
  have htoReal := ENNReal.toReal_mono hconst_mem.eLpNorm_ne_top hle
  rw [toReal_eLpNorm hf, toReal_eLpNorm hconst_mem.aestronglyMeasurable,
    lpNorm_const hp0 hμ C, Real.norm_of_nonneg hC] at htoReal
  exact htoReal

private lemma hs_operator_memLp {μ : Measure ℝ} [IsFiniteMeasure μ] {G : ℝ → ℝ → ℝ}
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (hG_hs : Integrable (fun xy : ℝ × ℝ => (G xy.1 xy.2) ^ 2) (μ.prod μ))
    {f : ℝ → ℝ} (hf : MemLp f 2 μ) :
    MemLp (fun x => ∫ y, G x y * f y ∂μ) 2 μ := by
  have hG_meas : AEStronglyMeasurable (fun xy : ℝ × ℝ => G xy.1 xy.2) (μ.prod μ) :=
    hG_cont.aestronglyMeasurable
  have hprod_meas : AEStronglyMeasurable (fun xy : ℝ × ℝ => G xy.1 xy.2 * f xy.2) (μ.prod μ) :=
    hG_meas.mul hf.aestronglyMeasurable.comp_snd
  have h_aem : AEStronglyMeasurable (fun x => ∫ y, G x y * f y ∂μ) μ :=
    hprod_meas.integral_prod_right'
  have h_ae_int : ∀ᵐ x ∂μ, Integrable (fun y => (G x y) ^ 2) μ := hG_hs.prod_right_ae
  have h_bound : Integrable (fun x => (∫ y, (G x y) ^ 2 ∂μ) * ∫ y, (f y) ^ 2 ∂μ) μ :=
    (hG_hs.integral_prod_left).mul_const _
  have h_sq_int : Integrable (fun x => (∫ y, G x y * f y ∂μ) ^ 2) μ := by
    refine h_bound.mono' (h_aem.pow 2) ?_
    filter_upwards [h_ae_int] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hGx_mem : MemLp (G x) 2 μ :=
      memLp_two_of_integrable_sq (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable hx
    have hf2 : Integrable (fun y => (f y) ^ 2) μ := integrable_sq_of_memLp_two hf
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ y, (G x y) ^ 2 ∂μ) -
        2 * t * (∫ y, G x y * f y ∂μ) + ∫ y, (f y) ^ 2 ∂μ := by
      intro t
      have hnn : 0 ≤ ∫ y, (t * G x y - f y) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
      have h1 : Integrable (fun y => t ^ 2 * (G x y) ^ 2) μ := hx.const_mul _
      have h2 : Integrable (fun y => 2 * t * (G x y * f y)) μ := (hGx_mem.integrable_mul hf).const_mul _
      have h12 : Integrable (fun y => t ^ 2 * (G x y) ^ 2 - 2 * t * (G x y * f y)) μ := h1.sub h2
      have hexp : ∫ y, (t * G x y - f y) ^ 2 ∂μ =
          t ^ 2 * (∫ y, (G x y) ^ 2 ∂μ) - 2 * t * (∫ y, G x y * f y ∂μ) + ∫ y, (f y) ^ 2 ∂μ := by
        have heq : (fun y => (t * G x y - f y) ^ 2) =
            fun y => (t ^ 2 * (G x y) ^ 2 - 2 * t * (G x y * f y)) + (f y) ^ 2 := by
          ext y; ring
        rw [heq, integral_add h12 hf2, integral_sub h1 h2, integral_const_mul, integral_const_mul]
      linarith
    by_cases hA : ∫ y, (G x y) ^ 2 ∂μ = 0
    · have hB : ∫ y, G x y * f y ∂μ = 0 := by
        by_contra hBne
        have ht := hquad ((∫ y, (f y) ^ 2 ∂μ + 1) / (2 * ∫ y, G x y * f y ∂μ))
        rw [hA, mul_zero, zero_sub] at ht
        have hcancel : 2 * ((∫ y, (f y) ^ 2 ∂μ + 1) / (2 * ∫ y, G x y * f y ∂μ)) *
            (∫ y, G x y * f y ∂μ) = ∫ y, (f y) ^ 2 ∂μ + 1 := by field_simp
        linarith
      rw [hA, hB]; norm_num
    · have hApos : 0 < ∫ y, (G x y) ^ 2 ∂μ :=
        lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) (Ne.symm hA)
      have ht := hquad ((∫ y, G x y * f y ∂μ) / (∫ y, (G x y) ^ 2 ∂μ))
      have hmul := mul_nonneg hApos.le ht
      have hsimp : (∫ y, (G x y) ^ 2 ∂μ) *
          (((∫ y, G x y * f y ∂μ) / (∫ y, (G x y) ^ 2 ∂μ)) ^ 2 * (∫ y, (G x y) ^ 2 ∂μ) -
            2 * ((∫ y, G x y * f y ∂μ) / (∫ y, (G x y) ^ 2 ∂μ)) * (∫ y, G x y * f y ∂μ) +
            ∫ y, (f y) ^ 2 ∂μ) =
          (∫ y, (G x y) ^ 2 ∂μ) * (∫ y, (f y) ^ 2 ∂μ) - (∫ y, G x y * f y ∂μ) ^ 2 := by
        field_simp; ring
      linarith
  exact memLp_two_of_integrable_sq h_aem h_sq_int

private lemma hs_prod_integrable {μ : Measure ℝ} [IsFiniteMeasure μ] {G : ℝ → ℝ → ℝ}
    (hG_cont : Continuous (fun xy : ℝ × ℝ => G xy.1 xy.2))
    (hG_hs : Integrable (fun xy : ℝ × ℝ => (G xy.1 xy.2) ^ 2) (μ.prod μ))
    {f g : ℝ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun xy : ℝ × ℝ => G xy.1 xy.2 * f xy.2 * g xy.1) (μ.prod μ) := by
  have h1 : MemLp (fun xy : ℝ × ℝ => G xy.1 xy.2) 2 (μ.prod μ) :=
    memLp_two_of_integrable_sq hG_cont.aestronglyMeasurable hG_hs
  have h2 : MemLp (fun xy : ℝ × ℝ => f xy.2 * g xy.1) 2 (μ.prod μ) := by
    have hf2 : Integrable (fun y => (f y) ^ 2) μ := integrable_sq_of_memLp_two hf
    have hg2 : Integrable (fun x => (g x) ^ 2) μ := integrable_sq_of_memLp_two hg
    have hprod2 : Integrable (fun xy : ℝ × ℝ => (g xy.1) ^ 2 * (f xy.2) ^ 2) (μ.prod μ) :=
      hg2.mul_prod hf2
    refine memLp_two_of_integrable_sq
      (hf.aestronglyMeasurable.comp_snd.mul hg.aestronglyMeasurable.comp_fst) ?_
    exact hprod2.congr (Eventually.of_forall fun xy => by ring)
  exact (h1.integrable_mul h2).congr (Eventually.of_forall fun xy => by simp [Pi.mul_apply]; ring)

/-! Section 4: Modular lemmas for the `a = 1` spectral kernel -/

private lemma spectral_term_abs_le {lam M : ℕ → ℝ} {ψ : ℕ → ℝ → ℝ}
    (hψ_bound : ∀ k x, |ψ k x| ≤ M k) (hM_nn : ∀ k, 0 ≤ M k) (t : ℝ) (k : ℕ) (x y : ℝ) :
    |Real.exp (-lam k * t) * ψ k x * ψ k y| ≤ Real.exp (-lam k * t) * (M k) ^ 2 := by
  rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg (-lam k * t))]
  have ha : Real.exp (-lam k * t) * |ψ k x| ≤ Real.exp (-lam k * t) * M k :=
    mul_le_mul_of_nonneg_left (hψ_bound k x) (Real.exp_nonneg (-lam k * t))
  have hb : Real.exp (-lam k * t) * |ψ k x| * |ψ k y| ≤ Real.exp (-lam k * t) * M k * M k :=
    mul_le_mul ha (hψ_bound k y) (abs_nonneg (ψ k y)) (mul_nonneg (Real.exp_nonneg (-lam k * t)) (hM_nn k))
  linarith [show Real.exp (-lam k * t) * M k * M k = Real.exp (-lam k * t) * (M k) ^ 2 by ring]

private lemma spectral_K_cont {lam M : ℕ → ℝ} {ψ : ℕ → ℝ → ℝ}
    (hψ_cont : ∀ k, Continuous (ψ k))
    (hψ_bound : ∀ k x, |ψ k x| ≤ M k)
    (hM_nn : ∀ k, 0 ≤ M k)
    {t : ℝ} (hsum : Summable (fun k => Real.exp (-lam k * t) * (M k) ^ 2)) :
    Continuous (fun xy : ℝ × ℝ => ∑' k, Real.exp (-lam k * t) * ψ k xy.1 * ψ k xy.2) := by
  have hunif : TendstoUniformly (fun s : Finset ℕ => fun xy : ℝ × ℝ =>
      ∑ k ∈ s, Real.exp (-lam k * t) * ψ k xy.1 * ψ k xy.2)
      (fun xy : ℝ × ℝ => ∑' k, Real.exp (-lam k * t) * ψ k xy.1 * ψ k xy.2) atTop :=
    tendstoUniformly_tsum hsum (fun k xy => by
      simpa [Real.norm_eq_abs] using spectral_term_abs_le hψ_bound hM_nn t k xy.1 xy.2)
  exact hunif.continuous (Eventually.frequently (Eventually.of_forall fun s =>
    continuous_finsetSum s fun k _ =>
      (continuous_const.mul ((hψ_cont k).comp continuous_fst)).mul ((hψ_cont k).comp continuous_snd)))

private lemma spectral_K_abs_le {lam M : ℕ → ℝ} {ψ : ℕ → ℝ → ℝ}
    (hψ_bound : ∀ k x, |ψ k x| ≤ M k)
    (hM_nn : ∀ k, 0 ≤ M k)
    {t : ℝ} (hsum : Summable (fun k => Real.exp (-lam k * t) * (M k) ^ 2)) (x y : ℝ) :
    |∑' k, Real.exp (-lam k * t) * ψ k x * ψ k y| ≤ ∑' k, Real.exp (-lam k * t) * (M k) ^ 2 := by
  have hs : Summable (fun k => ‖Real.exp (-lam k * t) * ψ k x * ψ k y‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by rw [Real.norm_eq_abs]; exact spectral_term_abs_le hψ_bound hM_nn t k x y) hsum
  calc |∑' k, Real.exp (-lam k * t) * ψ k x * ψ k y|
      = ‖∑' k, Real.exp (-lam k * t) * ψ k x * ψ k y‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖Real.exp (-lam k * t) * ψ k x * ψ k y‖ := norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k, Real.exp (-lam k * t) * (M k) ^ 2 :=
        Summable.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact spectral_term_abs_le hψ_bound hM_nn t k x y) hs hsum

private lemma spectral_apply_tsum {μ : Measure ℝ} [IsFiniteMeasure μ]
    {lam M : ℕ → ℝ} {ψ : ℕ → ℝ → ℝ}
    (hψ_cont : ∀ k, Continuous (ψ k))
    (hψ_bound : ∀ k x, |ψ k x| ≤ M k)
    (hM_nn : ∀ k, 0 ≤ M k)
    {t : ℝ} (hsum : Summable (fun k => Real.exp (-lam k * t) * (M k) ^ 2))
    {u : ℝ → ℝ} (hu : Integrable u μ) (x : ℝ) :
    applyKernel μ (fun s x y => ∑' k, Real.exp (-lam k * s) * ψ k x * ψ k y) t u x =
      ∑' k, Real.exp (-lam k * t) * ψ k x * ∫ y, ψ k y * u y ∂μ := by
  dsimp [applyKernel]
  have h_eq : ∀ y, (∑' k, Real.exp (-lam k * t) * ψ k x * ψ k y) * u y =
      ∑' k, (Real.exp (-lam k * t) * ψ k x * ψ k y * u y) := fun y => tsum_mul_right.symm
  simp_rw [h_eq]
  rw [integral_tsum]
  · congr 1; ext k
    rw [show (fun y => Real.exp (-lam k * t) * ψ k x * ψ k y * u y) =
        (fun y => (Real.exp (-lam k * t) * ψ k x) * (ψ k y * u y)) by ext y; ring,
      integral_const_mul]
  · intro k
    exact ((continuous_const.mul (hψ_cont k)).aestronglyMeasurable).mul hu.aestronglyMeasurable
  · have hsum_u : Summable (fun k =>
        (Real.exp (-lam k * t) * (M k) ^ 2) * ∫ y, |u y| ∂μ) := hsum.mul_right _
    have hle_lint : ∀ k, ∫⁻ y, ‖Real.exp (-lam k * t) * ψ k x * ψ k y * u y‖ₑ ∂μ ≤
        ENNReal.ofReal ((Real.exp (-lam k * t) * (M k) ^ 2) * ∫ y, |u y| ∂μ) := by
      intro k
      have h1 : ∫⁻ y, ‖Real.exp (-lam k * t) * ψ k x * ψ k y * u y‖ₑ ∂μ ≤
          ∫⁻ y, ENNReal.ofReal (Real.exp (-lam k * t) * (M k) ^ 2) * ‖u y‖ₑ ∂μ := by
        refine lintegral_mono fun y => ?_
        rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
          ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
        apply ENNReal.ofReal_le_ofReal
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (spectral_term_abs_le hψ_bound hM_nn t k x y) (abs_nonneg _)
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
      have hu_int : ∫⁻ y, ‖u y‖ₑ ∂μ = ENNReal.ofReal (∫ y, |u y| ∂μ) := by
        rw [← ofReal_integral_norm_eq_lintegral_enorm hu]; simp [Real.norm_eq_abs]
      rw [hu_int, ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))] at h1
      exact h1
    refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle_lint) ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k =>
      mul_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
        (integral_nonneg fun _ => abs_nonneg _)) hsum_u]
    exact ENNReal.ofReal_lt_top

private lemma spectral_apply_cont_bound {μ : Measure ℝ} [IsFiniteMeasure μ]
    {lam M : ℕ → ℝ} {ψ : ℕ → ℝ → ℝ}
    (hψ_cont : ∀ k, Continuous (ψ k))
    (hψ_bound : ∀ k x, |ψ k x| ≤ M k)
    (hM_nn : ∀ k, 0 ≤ M k)
    {t : ℝ} (hsum : Summable (fun k => Real.exp (-lam k * t) * (M k) ^ 2))
    {u : ℝ → ℝ} (hu : Integrable u μ) :
    let K : ℝ → ℝ → ℝ → ℝ := fun s x y => ∑' k, Real.exp (-lam k * s) * ψ k x * ψ k y
    Continuous (applyKernel μ K t u) ∧
      ∀ x, |applyKernel μ K t u x| ≤ (∑' k, Real.exp (-lam k * t) * (M k) ^ 2) * ∫ y, |u y| ∂μ := by
  intro K
  have htsum := spectral_apply_tsum hψ_cont hψ_bound hM_nn hsum hu
  refine ⟨?_, ?_⟩
  · have hunif : TendstoUniformly (fun s : Finset ℕ => fun x =>
        ∑ k ∈ s, Real.exp (-lam k * t) * ψ k x * ∫ y, ψ k y * u y ∂μ)
        (applyKernel μ K t u) atTop := by
      have h1 := tendstoUniformly_tsum (hsum.mul_right (∫ y, |u y| ∂μ)) (f := fun k x =>
        Real.exp (-lam k * t) * ψ k x * ∫ y, ψ k y * u y ∂μ) (fun k x => ?_)
      · rw [show applyKernel μ K t u = fun x => ∑' k, Real.exp (-lam k * t) * ψ k x * ∫ y, ψ k y * u y ∂μ
          from funext htsum]
        exact h1
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg (-lam k * t))]
        have hc : |∫ y, ψ k y * u y ∂μ| ≤ M k * ∫ y, |u y| ∂μ := by
          calc |∫ y, ψ k y * u y ∂μ| ≤ ∫ y, |ψ k y * u y| ∂μ := abs_integral_le_integral_abs
            _ ≤ ∫ y, M k * |u y| ∂μ :=
                integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
                  (hu.abs.const_mul _) (Eventually.of_forall fun y => by
                    dsimp only; rw [abs_mul]
                    exact mul_le_mul_of_nonneg_right (hψ_bound k y) (abs_nonneg _))
            _ = M k * ∫ y, |u y| ∂μ := integral_const_mul _ _
        have ha : Real.exp (-lam k * t) * |ψ k x| ≤ Real.exp (-lam k * t) * M k :=
          mul_le_mul_of_nonneg_left (hψ_bound k x) (Real.exp_nonneg (-lam k * t))
        have hb := mul_le_mul ha hc (abs_nonneg _) (mul_nonneg (Real.exp_nonneg (-lam k * t)) (hM_nn k))
        calc Real.exp (-lam k * t) * |ψ k x| * |∫ y, ψ k y * u y ∂μ|
            ≤ Real.exp (-lam k * t) * M k * (M k * ∫ y, |u y| ∂μ) := hb
          _ = Real.exp (-lam k * t) * (M k) ^ 2 * ∫ y, |u y| ∂μ := by ring
    exact hunif.continuous (Eventually.frequently (Eventually.of_forall fun s =>
      continuous_finsetSum s fun k _ => (continuous_const.mul (hψ_cont k)).mul continuous_const))
  · intro x
    dsimp [applyKernel]
    calc |∫ y, K t x y * u y ∂μ| ≤ ∫ y, |K t x y * u y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ y, (∑' k, Real.exp (-lam k * t) * (M k) ^ 2) * |u y| ∂μ :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
            (hu.abs.const_mul _) (Eventually.of_forall fun y => by
              dsimp only; rw [abs_mul]
              exact mul_le_mul_of_nonneg_right (spectral_K_abs_le hψ_bound hM_nn hsum x y) (abs_nonneg _))
      _ = (∑' k, Real.exp (-lam k * t) * (M k) ^ 2) * ∫ y, |u y| ∂μ := integral_const_mul _ _

private lemma spectral_apply_coeff {μ : Measure ℝ} [IsFiniteMeasure μ]
    {lam M : ℕ → ℝ} {ψ : ℕ → ℝ → ℝ}
    (hψ_mem : ∀ k, MemLp (ψ k) 2 μ)
    (hψ_cont : ∀ k, Continuous (ψ k))
    (hψ_bound : ∀ k x, |ψ k x| ≤ M k)
    (hM_nn : ∀ k, 0 ≤ M k)
    (hψ_orth : ∀ j k, ∫ x, ψ j x * ψ k x ∂μ = if j = k then 1 else 0)
    {t : ℝ} (hsum : Summable (fun k => Real.exp (-lam k * t) * (M k) ^ 2))
    {u : ℝ → ℝ} (hu : MemLp u 2 μ) (k : ℕ) :
    let K : ℝ → ℝ → ℝ → ℝ := fun s x y => ∑' j, Real.exp (-lam j * s) * ψ j x * ψ j y
    ∫ x, applyKernel μ K t u x * ψ k x ∂μ = Real.exp (-lam k * t) * ∫ y, u y * ψ k y ∂μ := by
  intro K
  have hK_cont : Continuous (fun xy : ℝ × ℝ => K t xy.1 xy.2) :=
    spectral_K_cont hψ_cont hψ_bound hM_nn hsum
  have hprod_int : Integrable (fun xy : ℝ × ℝ => K t xy.1 xy.2 * u xy.2 * ψ k xy.1) (μ.prod μ) := by
    set B := ∑' j, Real.exp (-lam j * t) * (M j) ^ 2
    have h1 : Integrable (fun y => |u y|) μ := (hu.integrable one_le_two).abs
    have h2 : Integrable (fun x => B * |ψ k x|) μ := ((hψ_mem k).integrable one_le_two).abs.const_mul B
    refine (h2.mul_prod h1).mono'
      (((hK_cont.aestronglyMeasurable.mul hu.aestronglyMeasurable.comp_snd).mul
        (hψ_mem k).aestronglyMeasurable.comp_fst))
      (Eventually.of_forall fun xy => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hle := spectral_K_abs_le hψ_bound hM_nn hsum xy.1 xy.2
    calc |K t xy.1 xy.2| * |u xy.2| * |ψ k xy.1|
        = |K t xy.1 xy.2| * |ψ k xy.1| * |u xy.2| := by ring
      _ ≤ B * |ψ k xy.1| * |u xy.2| := by gcongr
  have hK_symm : ∀ x y, K t x y = K t y x := fun x y => by dsimp [K]; congr 1; ext j; ring
  have hL : ∫ x, applyKernel μ K t u x * ψ k x ∂μ =
      ∫ x, ∫ y, K t x y * u y * ψ k x ∂μ ∂μ := by
    congr 1; ext x; rw [applyKernel, ← integral_mul_const]
  have hR : ∫ y, ∫ x, K t x y * u y * ψ k x ∂μ ∂μ =
      ∫ y, u y * applyKernel μ K t (ψ k) y ∂μ := by
    congr 1; ext y; rw [applyKernel, ← integral_const_mul]
    congr 1; ext x; rw [hK_symm y x]; ring
  rw [hL, integral_integral_swap hprod_int, hR]
  have happk : ∀ y, applyKernel μ K t (ψ k) y = Real.exp (-lam k * t) * ψ k y := by
    intro y
    rw [spectral_apply_tsum hψ_cont hψ_bound hM_nn hsum ((hψ_mem k).integrable one_le_two) y,
      tsum_eq_single k]
    · rw [hψ_orth k k]; simp
    · intro j hj; rw [hψ_orth j k, if_neg hj, mul_zero]
  simp_rw [happk, show ∀ y, u y * (Real.exp (-lam k * t) * ψ k y) =
    Real.exp (-lam k * t) * (u y * ψ k y) by intro y; ring]
  rw [integral_const_mul]

private lemma spectral_kernel_compact_Lp {lam M : ℕ → ℝ} {ψ : ℕ → ℝ → ℝ}
    (hψ_cont : ∀ k, Continuous (ψ k))
    (hψ_bound : ∀ k x, |ψ k x| ≤ M k)
    (hM_nn : ∀ k, 0 ≤ M k)
    {t : ℝ} (hsum : Summable (fun k => Real.exp (-lam k * t) * (M k) ^ 2))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let μ := speedMeasure 1
    let K : ℝ → ℝ → ℝ → ℝ := fun s x y => ∑' k, Real.exp (-lam k * s) * ψ k x * ψ k y
    (∀ u, MemLp u p μ → MemLp (applyKernel μ K t u) p μ) ∧
    ∀ f : ℕ → ℝ → ℝ, (∀ n, MemLp (f n) p μ) →
      (∃ B : ℝ, ∀ n, lpNorm (f n) p μ ≤ B) →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
          lpNorm (applyKernel μ K t (f (σ i)) -
            applyKernel μ K t (f (σ j))) p μ < ε := by
  intro μ K
  haveI : IsFiniteMeasure μ := speedMeasure_isFinite zero_lt_one
  have hμ_ne : μ ≠ 0 := speedMeasure_ne_zero zero_lt_one
  have hμ_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (speedMeasure_univ_pos zero_lt_one).ne' (measure_ne_top μ Set.univ)
  refine ⟨fun u hu => ?_, ?_⟩
  · have hu1 := ((memLp_one_of_memLp hp hu).1).integrable le_rfl
    have hcb := spectral_apply_cont_bound hψ_cont hψ_bound hM_nn hsum hu1
    exact memLp_of_continuous_bounded zero_lt_one hcb.1 hcb.2 p
  · intro f hf ⟨B, hB⟩
    set B₁ : ℝ := max B 0 * (μ.real Set.univ) ^ (1 - p.toReal⁻¹) + 1
    have hB₁_pos : 0 < B₁ := by positivity
    have hf_L1 : ∀ n, Integrable (f n) μ ∧ ∫ y, |f n y| ∂μ ≤ B₁ := by
      intro n
      have h1 := memLp_one_of_memLp hp (hf n)
      refine ⟨h1.1.integrable le_rfl, ?_⟩
      have hle : lpNorm (f n) p μ ≤ max B 0 := le_trans (hB n) (le_max_left B 0)
      have hmul := mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hμ_pos.le (1 - p.toReal⁻¹))
      linarith [h1.2]
    let c : ℕ → ℕ → ℝ := fun n k => ∫ y, ψ k y * f n y ∂μ
    have hc_bound : ∀ n k, c n k ∈ Icc (-(M k * B₁)) (M k * B₁) := by
      intro n k
      rw [mem_Icc, ← abs_le]
      calc |c n k| ≤ ∫ y, |ψ k y * f n y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ y, M k * |f n y| ∂μ :=
            integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
              ((hf_L1 n).1.abs.const_mul _) (Eventually.of_forall fun y => by
                dsimp only; rw [abs_mul]
                exact mul_le_mul_of_nonneg_right (hψ_bound k y) (abs_nonneg _))
        _ = M k * ∫ y, |f n y| ∂μ := integral_const_mul _ _
        _ ≤ M k * B₁ := mul_le_mul_of_nonneg_left (hf_L1 n).2 (hM_nn k)
    let X := ∀ k : ℕ, Icc (-(M k * B₁)) (M k * B₁)
    let seq : ℕ → X := fun n k => ⟨c n k, hc_bound n k⟩
    obtain ⟨L, -, σ, hσ_mono, hσ_tendsto⟩ :=
      (isCompact_univ : IsCompact (Set.univ : Set X)).tendsto_subseq (x := seq) (fun _ => mem_univ _)
    have hc_tendsto : ∀ k, Tendsto (fun i => c (σ i) k) atTop (𝓝 (L k).1) := by
      intro k
      have h1 : Tendsto (fun i => seq (σ i) k) atTop (𝓝 (L k)) :=
        (continuous_apply k).continuousAt.tendsto.comp hσ_tendsto
      exact continuous_subtype_val.continuousAt.tendsto.comp h1
    refine ⟨σ, hσ_mono, fun ε hε => ?_⟩
    set μ_fac : ℝ := (μ.real Set.univ) ^ p.toReal⁻¹
    have hμ_fac_pos : 0 < μ_fac := Real.rpow_pos_of_pos hμ_pos _
    set δ : ℝ := ε / (2 * μ_fac)
    have hδ : 0 < δ := by positivity
    have htail_tendsto : Tendsto (fun K₀ : ℕ =>
        (∑' k, Real.exp (-lam k * t) * (M k) ^ 2) -
          ∑ k ∈ Finset.range K₀, Real.exp (-lam k * t) * (M k) ^ 2) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x := ∑' k, Real.exp (-lam k * t) * (M k) ^ 2)).sub
        hsum.hasSum.tendsto_sum_nat
      simpa using h1
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htail_tendsto (δ / (4 * B₁)) (by positivity)
    have htail_le : (∑' k : ℕ, Real.exp (-lam (k + K₀) * t) * (M (k + K₀)) ^ 2) < δ / (4 * B₁) := by
      have h1 := hK₀ K₀ le_rfl
      rw [Real.dist_eq, sub_zero] at h1
      have hsplit := hsum.sum_add_tsum_nat_add K₀
      have heq : (∑' k, Real.exp (-lam k * t) * (M k) ^ 2) -
          ∑ k ∈ Finset.range K₀, Real.exp (-lam k * t) * (M k) ^ 2 =
          ∑' k, Real.exp (-lam (k + K₀) * t) * (M (k + K₀)) ^ 2 := by linarith
      rw [heq, abs_of_nonneg (tsum_nonneg fun _ => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))] at h1
      exact h1
    have hhead_cauchy : ∀ k ∈ Finset.range K₀, ∃ Nk : ℕ, ∀ i j, Nk ≤ i → Nk ≤ j →
        Real.exp (-lam k * t) * M k * |c (σ i) k - c (σ j) k| < δ / (2 * (K₀ + 1 : ℝ)) := by
      intro k _
      set w : ℝ := Real.exp (-lam k * t) * M k + 1
      have hw : 0 < w := by
        have : 0 ≤ Real.exp (-lam k * t) * M k := mul_nonneg (Real.exp_nonneg _) (hM_nn k)
        linarith
      have hK0pos : (0 : ℝ) < K₀ + 1 := by positivity
      obtain ⟨Nk, hNk⟩ := Metric.cauchySeq_iff.mp (hc_tendsto k).cauchySeq
        (δ / (2 * (K₀ + 1 : ℝ) * w)) (by positivity)
      refine ⟨Nk, fun i j hi hj => ?_⟩
      have hd : |c (σ i) k - c (σ j) k| < δ / (2 * (K₀ + 1 : ℝ) * w) := by
        simpa [Real.dist_eq] using hNk i hi j hj
      have hmul : Real.exp (-lam k * t) * M k * |c (σ i) k - c (σ j) k| <
          w * (δ / (2 * (K₀ + 1 : ℝ) * w)) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by dsimp [w]; linarith) (abs_nonneg _))
          (mul_lt_mul_of_pos_left hd hw)
      have heq : w * (δ / (2 * (K₀ + 1 : ℝ) * w)) = δ / (2 * (K₀ + 1 : ℝ)) := by field_simp
      linarith
    choose Nk hNk using hhead_cauchy
    let N : ℕ := (Finset.range K₀).sup (fun k => if hk : k ∈ Finset.range K₀ then Nk k hk else 0)
    refine ⟨N, fun i j hi hj => ?_⟩
    have hpt : ∀ x, |applyKernel μ K t (f (σ i)) x - applyKernel μ K t (f (σ j)) x| ≤ δ := by
      intro x
      rw [spectral_apply_tsum hψ_cont hψ_bound hM_nn hsum (hf_L1 (σ i)).1 x,
          spectral_apply_tsum hψ_cont hψ_bound hM_nn hsum (hf_L1 (σ j)).1 x]
      have hsi : Summable (fun k => Real.exp (-lam k * t) * ψ k x * c (σ i) k) := by
        refine Summable.of_norm_bounded (g := fun k => Real.exp (-lam k * t) * (M k) ^ 2 * B₁)
          (hsum.mul_right B₁) (fun k => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg (-lam k * t))]
        have ha : Real.exp (-lam k * t) * |ψ k x| ≤ Real.exp (-lam k * t) * M k :=
          mul_le_mul_of_nonneg_left (hψ_bound k x) (Real.exp_nonneg (-lam k * t))
        have hb := mul_le_mul ha (abs_le.mpr (hc_bound (σ i) k)) (abs_nonneg _)
          (mul_nonneg (Real.exp_nonneg (-lam k * t)) (hM_nn k))
        calc Real.exp (-lam k * t) * |ψ k x| * |c (σ i) k|
            ≤ Real.exp (-lam k * t) * M k * (M k * B₁) := hb
          _ = Real.exp (-lam k * t) * (M k) ^ 2 * B₁ := by ring
      have hsj : Summable (fun k => Real.exp (-lam k * t) * ψ k x * c (σ j) k) := by
        refine Summable.of_norm_bounded (g := fun k => Real.exp (-lam k * t) * (M k) ^ 2 * B₁)
          (hsum.mul_right B₁) (fun k => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg (-lam k * t))]
        have ha : Real.exp (-lam k * t) * |ψ k x| ≤ Real.exp (-lam k * t) * M k :=
          mul_le_mul_of_nonneg_left (hψ_bound k x) (Real.exp_nonneg (-lam k * t))
        have hb := mul_le_mul ha (abs_le.mpr (hc_bound (σ j) k)) (abs_nonneg _)
          (mul_nonneg (Real.exp_nonneg (-lam k * t)) (hM_nn k))
        calc Real.exp (-lam k * t) * |ψ k x| * |c (σ j) k|
            ≤ Real.exp (-lam k * t) * M k * (M k * B₁) := hb
          _ = Real.exp (-lam k * t) * (M k) ^ 2 * B₁ := by ring
      have hsd : Summable (fun k => Real.exp (-lam k * t) * ψ k x * (c (σ i) k - c (σ j) k)) := by
        simpa [mul_sub] using hsi.sub hsj
      change |(∑' k, Real.exp (-lam k * t) * ψ k x * c (σ i) k) -
        (∑' k, Real.exp (-lam k * t) * ψ k x * c (σ j) k)| ≤ δ
      rw [← hsi.tsum_sub hsj, show (fun k => Real.exp (-lam k * t) * ψ k x * c (σ i) k -
        Real.exp (-lam k * t) * ψ k x * c (σ j) k) =
        fun k => Real.exp (-lam k * t) * ψ k x * (c (σ i) k - c (σ j) k) by ext k; ring,
        ← hsd.sum_add_tsum_nat_add K₀]
      have htri := abs_add_le
        (∑ k ∈ Finset.range K₀, Real.exp (-lam k * t) * ψ k x * (c (σ i) k - c (σ j) k))
        (∑' k, Real.exp (-lam (k + K₀) * t) * ψ (k + K₀) x * (c (σ i) (k + K₀) - c (σ j) (k + K₀)))
      have hhead : |∑ k ∈ Finset.range K₀, Real.exp (-lam k * t) * ψ k x * (c (σ i) k - c (σ j) k)| ≤
          δ / 2 := by
        calc |∑ k ∈ Finset.range K₀, Real.exp (-lam k * t) * ψ k x * (c (σ i) k - c (σ j) k)|
            ≤ ∑ k ∈ Finset.range K₀, |Real.exp (-lam k * t) * ψ k x * (c (σ i) k - c (σ j) k)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k ∈ Finset.range K₀, (δ / (2 * (K₀ + 1 : ℝ))) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hleN : Nk k hk ≤ N := by
                have hsup := Finset.le_sup (f := fun k => if hk : k ∈ Finset.range K₀ then Nk k hk else 0) hk
                dsimp [N]; simpa [hk] using hsup
              have hlt := hNk k hk i j (le_trans hleN hi) (le_trans hleN hj)
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg (-lam k * t))]
              have h1 : Real.exp (-lam k * t) * |ψ k x| ≤ Real.exp (-lam k * t) * M k :=
                mul_le_mul_of_nonneg_left (hψ_bound k x) (Real.exp_nonneg (-lam k * t))
              have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg (c (σ i) k - c (σ j) k))
              linarith
          _ = (K₀ : ℝ) * (δ / (2 * (K₀ + 1 : ℝ))) := by simp
          _ ≤ δ / 2 := by
              have h1 : (K₀ : ℝ) ≤ K₀ + 1 := by linarith
              have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ δ / (2 * (K₀ + 1 : ℝ)) by positivity)
              have h3 : (K₀ + 1 : ℝ) * (δ / (2 * (K₀ + 1 : ℝ))) = δ / 2 := by field_simp
              linarith
      have htail : |∑' k, Real.exp (-lam (k + K₀) * t) * ψ (k + K₀) x *
          (c (σ i) (k + K₀) - c (σ j) (k + K₀))| ≤ δ / 2 := by
        have hdom_tail : Summable (fun k => Real.exp (-lam (k + K₀) * t) * (M (k + K₀)) ^ 2 * (2 * B₁)) :=
          (hsum.comp_injective (add_left_injective K₀)).mul_right _
        have habs_le : ∀ k, |Real.exp (-lam (k + K₀) * t) * ψ (k + K₀) x *
            (c (σ i) (k + K₀) - c (σ j) (k + K₀))| ≤
            Real.exp (-lam (k + K₀) * t) * (M (k + K₀)) ^ 2 * (2 * B₁) := by
          intro k
          rw [abs_mul, abs_mul, abs_of_nonneg (Real.exp_nonneg (-lam (k + K₀) * t))]
          have hci := abs_le.mpr (hc_bound (σ i) (k + K₀))
          have hcj := abs_le.mpr (hc_bound (σ j) (k + K₀))
          have hcd : |c (σ i) (k + K₀) - c (σ j) (k + K₀)| ≤ M (k + K₀) * (2 * B₁) := by
            have := abs_sub (c (σ i) (k + K₀)) (c (σ j) (k + K₀)); linarith
          have ha : Real.exp (-lam (k + K₀) * t) * |ψ (k + K₀) x| ≤
              Real.exp (-lam (k + K₀) * t) * M (k + K₀) :=
            mul_le_mul_of_nonneg_left (hψ_bound (k + K₀) x) (Real.exp_nonneg (-lam (k + K₀) * t))
          have hb := mul_le_mul ha hcd (abs_nonneg _)
            (mul_nonneg (Real.exp_nonneg (-lam (k + K₀) * t)) (hM_nn (k + K₀)))
          calc Real.exp (-lam (k + K₀) * t) * |ψ (k + K₀) x| * |c (σ i) (k + K₀) - c (σ j) (k + K₀)|
              ≤ Real.exp (-lam (k + K₀) * t) * M (k + K₀) * (M (k + K₀) * (2 * B₁)) := hb
            _ = Real.exp (-lam (k + K₀) * t) * (M (k + K₀)) ^ 2 * (2 * B₁) := by ring
        have hsum_abs : Summable (fun k => ‖Real.exp (-lam (k + K₀) * t) * ψ (k + K₀) x *
            (c (σ i) (k + K₀) - c (σ j) (k + K₀))‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun k => by rw [Real.norm_eq_abs]; exact habs_le k) hdom_tail
        calc |∑' k, Real.exp (-lam (k + K₀) * t) * ψ (k + K₀) x *
                (c (σ i) (k + K₀) - c (σ j) (k + K₀))|
            = ‖∑' k, Real.exp (-lam (k + K₀) * t) * ψ (k + K₀) x *
                (c (σ i) (k + K₀) - c (σ j) (k + K₀))‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∑' k, ‖Real.exp (-lam (k + K₀) * t) * ψ (k + K₀) x *
                (c (σ i) (k + K₀) - c (σ j) (k + K₀))‖ := norm_tsum_le_tsum_norm hsum_abs
          _ ≤ ∑' k, Real.exp (-lam (k + K₀) * t) * (M (k + K₀)) ^ 2 * (2 * B₁) :=
              Summable.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact habs_le k) hsum_abs hdom_tail
          _ = (∑' k, Real.exp (-lam (k + K₀) * t) * (M (k + K₀)) ^ 2) * (2 * B₁) := tsum_mul_right
          _ ≤ (δ / (4 * B₁)) * (2 * B₁) := mul_le_mul_of_nonneg_right htail_le.le (by positivity)
          _ = δ / 2 := by field_simp; ring
      linarith
    have hdiff_cont : Continuous (applyKernel μ K t (f (σ i)) - applyKernel μ K t (f (σ j))) :=
      (spectral_apply_cont_bound hψ_cont hψ_bound hM_nn hsum (hf_L1 (σ i)).1).1.sub
        (spectral_apply_cont_bound hψ_cont hψ_bound hM_nn hsum (hf_L1 (σ j)).1).1
    have hlp_le := lpNorm_le_const_mul_bound hμ_ne hp hδ.le hdiff_cont.aestronglyMeasurable hpt
    have hmul_eq : δ * μ_fac = ε / 2 := by dsimp [δ]; field_simp
    linarith

private lemma spectral_kernel_nonneg {G : ℝ → ℝ → ℝ → ℝ} {lam M : ℕ → ℝ} {ψ : ℕ → ℝ → ℝ}
    (hG_props : ∀ α : ℝ, 0 < α →
      Continuous (fun xy : ℝ × ℝ => G α xy.1 xy.2) ∧
      (∀ x y, 0 ≤ G α x y ∧ G α x y = G α y x) ∧
      (∀ x y, G α x y ≤ G α x x) ∧
      Integrable (fun xy : ℝ × ℝ => (G α xy.1 xy.2) ^ 2) ((speedMeasure 1).prod (speedMeasure 1)) ∧
      (∀ x, Integrable (G α x) (speedMeasure 1) ∧ (∫ y, G α x y ∂(speedMeasure 1)) = 1 / α))
    (hGα_eig : ∀ α : ℝ, 0 < α → ∀ k x,
      ∫ y, G α x y * ψ k y ∂(speedMeasure 1) = (α + lam k)⁻¹ * ψ k x)
    (hψ_mem : ∀ k, MemLp (ψ k) 2 (speedMeasure 1))
    (hψ_cont : ∀ k, Continuous (ψ k))
    (hψ_bound : ∀ k x, |ψ k x| ≤ M k)
    (hM_nn : ∀ k, 0 ≤ M k)
    (hψ_orth : ∀ j k, ∫ x, ψ j x * ψ k x ∂(speedMeasure 1) = if j = k then 1 else 0)
    (hparseval : ∀ f : ℝ → ℝ, MemLp f 2 (speedMeasure 1) →
      HasSum (fun k => (∫ x, f x * ψ k x ∂(speedMeasure 1)) ^ 2) (∫ x, (f x) ^ 2 ∂(speedMeasure 1)))
    (hlam_nn : ∀ k, 0 ≤ lam k)
    {t : ℝ} (ht : 0 < t)
    (hsum : Summable (fun k => Real.exp (-lam k * t) * (M k) ^ 2)) :
    let K : ℝ → ℝ → ℝ → ℝ := fun s x y => ∑' k, Real.exp (-lam k * s) * ψ k x * ψ k y
    ∀ x y, 0 ≤ K t x y := by
  intro K x₀ y₀
  set μ := speedMeasure 1
  haveI : IsFiniteMeasure μ := speedMeasure_isFinite zero_lt_one
  have hK_cont : Continuous (fun xy : ℝ × ℝ => K t xy.1 xy.2) :=
    spectral_K_cont hψ_cont hψ_bound hM_nn hsum
  by_contra hneg
  push Not at hneg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hK_cont continuous_const) (x₀, y₀) hneg
  let sx : Set ℝ := Ioo (x₀ - r) (x₀ + r)
  let sy : Set ℝ := Ioo (y₀ - r) (y₀ + r)
  let gx : ℝ → ℝ := sx.indicator (fun _ => 1)
  let fy : ℝ → ℝ := sy.indicator (fun _ => 1)
  have hgx_mem : MemLp gx 2 μ := (memLp_const 1).indicator measurableSet_Ioo
  have hfy_mem : MemLp fy 2 μ := (memLp_const 1).indicator measurableSet_Ioo
  have hfy_nn : ∀ y, 0 ≤ fy y := fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  have hgx_nn : ∀ x, 0 ≤ gx x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  let P : ℕ → (ℝ → ℝ) → (ℝ → ℝ) := fun n u x =>
    ((n + 1 : ℝ) / t) * ∫ y, G ((n + 1 : ℝ) / t) x y * u y ∂μ
  have hP_nn : ∀ n u, (∀ y, 0 ≤ u y) → ∀ x, 0 ≤ P n u x := fun n u hu x =>
    mul_nonneg (by positivity) (integral_nonneg fun y =>
      mul_nonneg ((hG_props _ (by positivity)).2.1 x y).1 (hu y))
  have hP_mem : ∀ n u, MemLp u 2 μ → MemLp (P n u) 2 μ := fun n u hu =>
    (hs_operator_memLp (hG_props _ (by positivity)).1 (hG_props _ (by positivity)).2.2.2.1 hu).const_mul _
  have hP_coeff : ∀ n u, MemLp u 2 μ → ∀ k,
      ∫ x, P n u x * ψ k x ∂μ =
        (1 + lam k * t / (n + 1 : ℝ))⁻¹ * ∫ y, u y * ψ k y ∂μ := by
    intro n u hu k
    set α : ℝ := (n + 1 : ℝ) / t
    have hα : 0 < α := by positivity
    have hGα := hG_props α hα
    have hprod := hs_prod_integrable hGα.1 hGα.2.2.2.1 hu (hψ_mem k)
    have hL : ∫ x, P n u x * ψ k x ∂μ =
        α * ∫ x, ∫ y, G α x y * u y * ψ k x ∂μ ∂μ := by
      dsimp [P]; rw [← integral_const_mul]; congr 1; ext x; rw [mul_assoc, ← integral_mul_const]
    rw [hL, integral_integral_swap hprod]
    have hinner : ∀ y, ∫ x, G α x y * u y * ψ k x ∂μ =
        u y * ((α + lam k)⁻¹ * ψ k y) := by
      intro y
      have : (fun x => G α x y * u y * ψ k x) = fun x => u y * (G α y x * ψ k x) := by
        ext x; rw [(hGα.2.1 x y).2]; ring
      rw [this, integral_const_mul, hGα_eig α hα k y]
    simp_rw [hinner, show ∀ y, u y * ((α + lam k)⁻¹ * ψ k y) =
      (α + lam k)⁻¹ * (u y * ψ k y) by intro y; ring, integral_const_mul]
    rw [← mul_assoc]; congr 1
    have hap : α + lam k ≠ 0 := by linarith [hlam_nn k]
    dsimp [α] at hap ⊢; field_simp
  have hPn_iter : ∀ n m, MemLp ((P n)^[m] fy) 2 μ ∧ (∀ x, 0 ≤ (P n)^[m] fy x) ∧
      ∀ k, ∫ x, (P n)^[m] fy x * ψ k x ∂μ =
        ((1 + lam k * t / (n + 1 : ℝ))⁻¹) ^ m * ∫ y, fy y * ψ k y ∂μ := by
    intro n m
    induction m with
    | zero => exact ⟨hfy_mem, hfy_nn, fun k => by simp⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hP_mem n _ ih.1, hP_nn n _ ih.2.1, fun k => ?_⟩
      rw [hP_coeff n _ ih.1 k, ih.2.2 k, pow_succ']; ring
  have hTfy_cb := spectral_apply_cont_bound hψ_cont hψ_bound hM_nn hsum (hfy_mem.integrable one_le_two)
  have hTfy_mem : MemLp (applyKernel μ K t fy) 2 μ :=
    memLp_of_continuous_bounded zero_lt_one hTfy_cb.1 hTfy_cb.2 2
  have hlim : Tendsto (fun n => ∫ x, gx x * (P n)^[n + 1] fy x ∂μ) atTop
      (𝓝 (∫ x, gx x * applyKernel μ K t fy x ∂μ)) := by
    have hexp_n : ∀ n, ∫ x, gx x * (P n)^[n + 1] fy x ∂μ =
        ∑' k, ((1 + lam k * t / (n + 1 : ℝ))⁻¹) ^ (n + 1) *
          ((∫ x, gx x * ψ k x ∂μ) * (∫ y, fy y * ψ k y ∂μ)) := by
      intro n
      rw [← (parseval_inner hψ_mem hparseval hgx_mem (hPn_iter n (n + 1)).1).tsum_eq]
      congr 1; ext k; rw [(hPn_iter n (n + 1)).2.2 k]; ring
    have hexp_lim : ∫ x, gx x * applyKernel μ K t fy x ∂μ =
        ∑' k, Real.exp (-lam k * t) *
          ((∫ x, gx x * ψ k x ∂μ) * (∫ y, fy y * ψ k y ∂μ)) := by
      rw [← (parseval_inner hψ_mem hparseval hgx_mem hTfy_mem).tsum_eq]
      congr 1; ext k
      rw [spectral_apply_coeff hψ_mem hψ_cont hψ_bound hM_nn hψ_orth hsum hfy_mem k]; ring
    simp_rw [hexp_n]; rw [hexp_lim]
    have hdom_sum : Summable (fun k =>
        |(∫ x, gx x * ψ k x ∂μ) * (∫ y, fy y * ψ k y ∂μ)|) := by
      refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_)
        (((hparseval gx hgx_mem).summable.add (hparseval fy hfy_mem).summable).mul_left (1 / 2 : ℝ))
      have hsq : 0 ≤ (|∫ x, gx x * ψ k x ∂μ| - |∫ y, fy y * ψ k y ∂μ|) ^ 2 := sq_nonneg _
      rw [abs_mul]; nlinarith [sq_abs (∫ x, gx x * ψ k x ∂μ), sq_abs (∫ y, fy y * ψ k y ∂μ)]
    refine tendsto_tsum_of_dominated_convergence hdom_sum (fun k => ?_) (Eventually.of_forall fun n k => ?_)
    · have hbase : Tendsto (fun m : ℕ => (1 + lam k * t / (m : ℝ)) ^ m) atTop
          (𝓝 (Real.exp (lam k * t))) := by
        refine Real.tendsto_one_add_pow_exp_of_tendsto ?_
        have hev : ∀ᶠ m : ℕ in atTop, (m : ℝ) * (lam k * t / (m : ℝ)) = lam k * t := by
          filter_upwards [eventually_ge_atTop 1] with m hm
          have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          field_simp
        exact tendsto_const_nhds.congr' (hev.mono fun m hm => hm.symm)
      have hshift := hbase.comp (tendsto_add_atTop_nat 1)
      have hinv := (hshift.inv₀ (Real.exp_pos _).ne').mul_const
        ((∫ x, gx x * ψ k x ∂μ) * (∫ y, fy y * ψ k y ∂μ))
      simpa [inv_pow, Real.exp_neg, Nat.cast_add, Nat.cast_one] using hinv
    · rw [Real.norm_eq_abs, abs_mul]
      have hle1 : |((1 + lam k * t / (n + 1 : ℝ))⁻¹) ^ (n + 1)| ≤ 1 := by
        have hpos : 1 ≤ 1 + lam k * t / (n + 1 : ℝ) := by
          have := hlam_nn k; linarith [show 0 ≤ lam k * t / (n + 1 : ℝ) by positivity]
        have h0 : 0 ≤ (1 + lam k * t / (n + 1 : ℝ))⁻¹ := by positivity
        rw [abs_of_nonneg (pow_nonneg h0 _)]
        exact pow_le_one₀ h0 (inv_le_one_of_one_le₀ hpos)
      calc |((1 + lam k * t / (n + 1 : ℝ))⁻¹) ^ (n + 1)| *
            |(∫ x, gx x * ψ k x ∂μ) * (∫ y, fy y * ψ k y ∂μ)|
          ≤ 1 * |(∫ x, gx x * ψ k x ∂μ) * (∫ y, fy y * ψ k y ∂μ)| :=
            mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
        _ = |(∫ x, gx x * ψ k x ∂μ) * (∫ y, fy y * ψ k y ∂μ)| := one_mul _
  have hge0 : 0 ≤ ∫ x, gx x * applyKernel μ K t fy x ∂μ :=
    ge_of_tendsto hlim (Eventually.of_forall fun n =>
      integral_nonneg fun x => mul_nonneg (hgx_nn x) ((hPn_iter n (n + 1)).2.1 x))
  have hK_neg_box : ∀ x ∈ sx, ∀ y ∈ sy, K t x y < 0 := by
    intro x hx y hy
    exact hball (a := (x, y)) (Metric.mem_ball.mpr (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
      exact ⟨abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
             abs_lt.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩))
  have hK_intx : ∀ x, Integrable (K t x) μ := fun x =>
    (memLp_of_continuous_bounded zero_lt_one
      (hK_cont.comp (continuous_const.prodMk continuous_id))
      (spectral_K_abs_le hψ_bound hM_nn hsum x) 1).integrable le_rfl
  have hinner_neg : ∀ x ∈ sx, applyKernel μ K t fy x < 0 := by
    intro x hx
    have h1 : applyKernel μ K t fy x = ∫ y in sy, K t x y ∂μ := by
      dsimp [applyKernel, fy]
      rw [← integral_indicator measurableSet_Ioo]
      congr 1; ext y; by_cases hy : y ∈ sy <;> simp [sy, hy]
    rw [h1]
    have hpos_int : 0 < ∫ y in sy, (-K t x y) ∂μ := by
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ ((hK_intx x).neg).integrableOn).mpr ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        dsimp only [Pi.neg_apply, Pi.zero_apply]
        linarith [hK_neg_box x hx y hy]
      · exact lt_of_lt_of_le
          (speedMeasure_pos_of_isOpen zero_lt_one isOpen_Ioo ⟨y₀, by linarith [hr], by linarith [hr]⟩)
          (measure_mono fun y hy => ⟨by simp [ne_of_lt (hK_neg_box x hx y hy)], hy⟩)
    rw [integral_neg] at hpos_int; linarith
  have houter : ∫ x, gx x * applyKernel μ K t fy x ∂μ = ∫ x in sx, applyKernel μ K t fy x ∂μ := by
    rw [← integral_indicator measurableSet_Ioo]
    congr 1; ext x; by_cases hx : x ∈ sx <;> simp [sx, gx, hx]
  have hpos_outer : 0 < ∫ x in sx, (-applyKernel μ K t fy x) ∂μ := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_
      ((hTfy_mem.integrable one_le_two).neg).integrableOn).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      dsimp only [Pi.neg_apply, Pi.zero_apply]
      linarith [hinner_neg x hx]
    · exact lt_of_lt_of_le
        (speedMeasure_pos_of_isOpen zero_lt_one isOpen_Ioo ⟨x₀, by linarith [hr], by linarith [hr]⟩)
        (measure_mono fun x hx => ⟨by simp [ne_of_lt (hinner_neg x hx)], hx⟩)
  rw [integral_neg] at hpos_outer
  linarith

private lemma spectral_kernel_gen {G1 : ℝ → ℝ → ℝ} {ν lam M : ℕ → ℝ} {ψ : ℕ → ℝ → ℝ}
    (hG1_cont : Continuous (fun xy : ℝ × ℝ => G1 xy.1 xy.2))
    (hG1_symm : ∀ x y, G1 x y = G1 y x)
    (hG1_hs : Integrable (fun xy : ℝ × ℝ => (G1 xy.1 xy.2) ^ 2) ((speedMeasure 1).prod (speedMeasure 1)))
    (hG1_gen : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ x,
      ∫ y, G1 x y * (1 * φ y - (deriv (deriv φ) y - y ^ 3 * deriv φ y)) ∂(speedMeasure 1) = φ x)
    (hν_ne : ∀ k, ν k ≠ 0)
    (hlam_eq : ∀ k, lam k = 1 / ν k - 1)
    (hlam_nn : ∀ k, 0 ≤ lam k)
    (hψ_mem : ∀ k, MemLp (ψ k) 2 (speedMeasure 1))
    (hψ_cont : ∀ k, Continuous (ψ k))
    (hψ_bound : ∀ k x, |ψ k x| ≤ M k)
    (hM_nn : ∀ k, 0 ≤ M k)
    (hψ_orth : ∀ j k, ∫ x, ψ j x * ψ k x ∂(speedMeasure 1) = if j = k then 1 else 0)
    (hψ_eig : ∀ k x, ∫ y, G1 x y * ψ k y ∂(speedMeasure 1) = ν k * ψ k x)
    (hparseval : ∀ f : ℝ → ℝ, MemLp f 2 (speedMeasure 1) →
      HasSum (fun k => (∫ x, f x * ψ k x ∂(speedMeasure 1)) ^ 2) (∫ x, (f x) ^ 2 ∂(speedMeasure 1)))
    (hterm_sum : ∀ t : ℝ, 0 < t → Summable (fun k => Real.exp (-lam k * t) * (M k) ^ 2))
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    let μ := speedMeasure 1
    let K : ℝ → ℝ → ℝ → ℝ := fun s x y => ∑' k, Real.exp (-lam k * s) * ψ k x * ψ k y
    Tendsto
      (fun t : ℝ => lpNorm
        (fun x => (applyKernel μ K t φ x - φ x) / t -
          (deriv (deriv φ) x - 1 * x ^ 3 * deriv φ x)) 2 μ)
      (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0) := by
  intro μ K
  haveI : IsFiniteMeasure μ := speedMeasure_isFinite zero_lt_one
  let Lφ : ℝ → ℝ := fun x => deriv (deriv φ) x - x ^ 3 * deriv φ x
  have hφ_cont : Continuous φ := hφ.continuous
  have hLφ_cont : Continuous Lφ := by
    have hd1 : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
    have hd2 : ContDiff ℝ ∞ (deriv (deriv φ)) := (contDiff_infty_iff_deriv.mp hd1).2
    exact hd2.continuous.sub ((continuous_pow 3).mul hd1.continuous)
  have hLφ_supp : HasCompactSupport Lφ := (hsupp.deriv.deriv).sub hsupp.deriv.mul_left
  have hφ_mem : MemLp φ 2 μ := by
    obtain ⟨C, hC⟩ := hφ_cont.bounded_above_of_compact_support hsupp
    exact memLp_of_continuous_bounded zero_lt_one hφ_cont (fun x => by simpa [Real.norm_eq_abs] using hC x) 2
  have hLφ_mem : MemLp Lφ 2 μ := by
    obtain ⟨C, hC⟩ := hLφ_cont.bounded_above_of_compact_support hLφ_supp
    exact memLp_of_continuous_bounded zero_lt_one hLφ_cont (fun x => by simpa [Real.norm_eq_abs] using hC x) 2
  have hLφ_coeff : ∀ k, ∫ x, Lφ x * ψ k x ∂μ = -lam k * ∫ x, φ x * ψ k x ∂μ := by
    intro k
    have hprod := hs_prod_integrable hG1_cont hG1_hs (hφ_mem.sub hLφ_mem) (hψ_mem k)
    have h1 : ∫ x, φ x * ψ k x ∂μ =
        ∫ x, (∫ y, G1 x y * (φ y - Lφ y) ∂μ) * ψ k x ∂μ := by
      congr 1; ext x; have hx := hG1_gen φ hφ hsupp x; simp only [one_mul] at hx; dsimp [Lφ]; rw [hx]
    have h2 : ∫ x, (∫ y, G1 x y * (φ y - Lφ y) ∂μ) * ψ k x ∂μ =
        ν k * ∫ y, (φ y - Lφ y) * ψ k y ∂μ := by
      have hL : ∫ x, (∫ y, G1 x y * (φ y - Lφ y) ∂μ) * ψ k x ∂μ =
          ∫ x, ∫ y, G1 x y * (φ y - Lφ y) * ψ k x ∂μ ∂μ := by
        congr 1; ext x; rw [← integral_mul_const]
      rw [hL, integral_integral_swap hprod]
      have hinner : ∀ y, ∫ x, G1 x y * (φ y - Lφ y) * ψ k x ∂μ =
          ν k * ((φ y - Lφ y) * ψ k y) := by
        intro y
        have : (fun x => G1 x y * (φ y - Lφ y) * ψ k x) =
            fun x => (φ y - Lφ y) * (G1 y x * ψ k x) := by ext x; rw [hG1_symm x y]; ring
        rw [this, integral_const_mul, hψ_eig k y]; ring
      simp_rw [hinner, integral_const_mul]
    rw [h2] at h1
    have hsub : ∫ y, (φ y - Lφ y) * ψ k y ∂μ =
        (∫ y, φ y * ψ k y ∂μ) - ∫ y, Lφ y * ψ k y ∂μ := by
      simpa [sub_mul] using integral_sub (hφ_mem.integrable_mul (hψ_mem k))
        (hLφ_mem.integrable_mul (hψ_mem k))
    rw [hsub] at h1
    have hνne := hν_ne k
    rw [hlam_eq k]
    have : ν k * ∫ y, Lφ y * ψ k y ∂μ = (ν k - 1) * ∫ y, φ y * ψ k y ∂μ := by linarith
    calc ∫ x, Lφ x * ψ k x ∂μ
        = (ν k * ∫ x, Lφ x * ψ k x ∂μ) / ν k := by field_simp
      _ = ((ν k - 1) * ∫ x, φ x * ψ k x ∂μ) / ν k := by rw [this]
      _ = -(1 / ν k - 1) * ∫ x, φ x * ψ k x ∂μ := by field_simp; ring
  have hsq_tendsto : Tendsto
      (fun t : ℝ => (lpNorm (fun x => (applyKernel μ K t φ x - φ x) / t - Lφ x) 2 μ) ^ 2)
      (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0) := by
    have hdom : Summable (fun k => (∫ x, Lφ x * ψ k x ∂μ) ^ 2) := (hparseval Lφ hLφ_mem).summable
    have htsum_tendsto : Tendsto
        (fun t : ℝ => ∑' k, ((Real.exp (-lam k * t) - 1) / t + lam k) ^ 2 *
          (∫ x, φ x * ψ k x ∂μ) ^ 2)
        (𝓝[Ioi 0] (0 : ℝ)) (𝓝 0) := by
      have hzero : (0 : ℝ) = ∑' _k : ℕ, (0 : ℝ) := by simp
      conv_rhs => rw [hzero]
      refine tendsto_tsum_of_dominated_convergence hdom (fun k => ?_) ?_
      · have hderiv : HasDerivAt (fun s : ℝ => Real.exp (-lam k * s)) (-lam k) 0 := by
          have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (-lam k)).exp
          simpa using h1
        have hslope : Tendsto (fun t : ℝ => (Real.exp (-lam k * t) - 1) / t) (𝓝[Ioi 0] 0)
            (𝓝 (-lam k)) := by
          simpa [Real.exp_zero, smul_eq_mul, div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
        simpa using ((hslope.add_const (lam k)).pow 2).mul_const ((∫ x, φ x * ψ k x ∂μ) ^ 2)
      · filter_upwards [self_mem_nhdsWithin] with t ht
        intro k
        have htpos : 0 < t := ht
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hbound : |(Real.exp (-lam k * t) - 1) / t + lam k| ≤ lam k := by
          have h1 : 1 - lam k * t ≤ Real.exp (-lam k * t) := by
            linarith [Real.add_one_le_exp (-lam k * t)]
          have h2 : Real.exp (-lam k * t) ≤ 1 := by
            rw [Real.exp_le_one_iff]; nlinarith [hlam_nn k]
          have h3 : 0 ≤ (Real.exp (-lam k * t) - 1) / t + lam k := by
            have := div_nonneg (show 0 ≤ Real.exp (-lam k * t) - 1 + lam k * t by linarith) htpos.le
            have heq : (Real.exp (-lam k * t) - 1 + lam k * t) / t =
                (Real.exp (-lam k * t) - 1) / t + lam k := by field_simp
            linarith
          have h4 : (Real.exp (-lam k * t) - 1) / t + lam k ≤ lam k := by
            have := div_nonpos_of_nonpos_of_nonneg (show Real.exp (-lam k * t) - 1 ≤ 0 by linarith) htpos.le
            linarith
          rw [abs_of_nonneg h3]; exact h4
        have hsq : ((Real.exp (-lam k * t) - 1) / t + lam k) ^ 2 ≤ (lam k) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hbound 2
        calc ((Real.exp (-lam k * t) - 1) / t + lam k) ^ 2 * (∫ x, φ x * ψ k x ∂μ) ^ 2
            ≤ (lam k) ^ 2 * (∫ x, φ x * ψ k x ∂μ) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
          _ = (-lam k * ∫ x, φ x * ψ k x ∂μ) ^ 2 := by ring
          _ = (∫ x, Lφ x * ψ k x ∂μ) ^ 2 := by rw [hLφ_coeff k]
    refine htsum_tendsto.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    set D : ℝ → ℝ := fun x => (applyKernel μ K t φ x - φ x) / t - Lφ x
    have hTφ_cb := spectral_apply_cont_bound hψ_cont hψ_bound hM_nn (hterm_sum t htpos)
      (hφ_mem.integrable one_le_two)
    have hTφ_mem : MemLp (applyKernel μ K t φ) 2 μ :=
      memLp_of_continuous_bounded zero_lt_one hTφ_cb.1 hTφ_cb.2 2
    have hdiv_mem : MemLp (fun x => (applyKernel μ K t φ x - φ x) / t) 2 μ := by
      have h1 := (hTφ_mem.sub hφ_mem).const_mul t⁻¹
      simpa [Pi.sub_apply, div_eq_inv_mul] using h1
    have hD_mem : MemLp D 2 μ := hdiv_mem.sub hLφ_mem
    have hlp_sq : (lpNorm D 2 μ) ^ 2 = ∫ x, (D x) ^ 2 ∂μ := by
      rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hD_mem.aestronglyMeasurable]
      have h1 : ∀ x, ‖D x‖ ^ (2 : ℝ≥0∞).toReal = (D x) ^ 2 := fun x => by
        simp [Real.norm_eq_abs, sq_abs]
      simp_rw [h1]
      rw [ENNReal.toReal_ofNat, ← Real.rpow_natCast,
        ← Real.rpow_mul (integral_nonneg fun _ => sq_nonneg _)]
      norm_num
    rw [hlp_sq, ← (hparseval D hD_mem).tsum_eq]
    congr 1; ext k
    have hcoeff : ∫ x, D x * ψ k x ∂μ =
        ((Real.exp (-lam k * t) - 1) / t + lam k) * ∫ x, φ x * ψ k x ∂μ := by
      have h1 := integral_sub (hdiv_mem.integrable_mul (hψ_mem k))
        (hLφ_mem.integrable_mul (hψ_mem k))
      have h2 := integral_sub (hTφ_mem.integrable_mul (hψ_mem k)) (hφ_mem.integrable_mul (hψ_mem k))
      have h3 : ∫ x, ((applyKernel μ K t φ x - φ x) / t) * ψ k x ∂μ =
          ((∫ x, applyKernel μ K t φ x * ψ k x ∂μ) - ∫ x, φ x * ψ k x ∂μ) / t := by
        rw [show (fun x => ((applyKernel μ K t φ x - φ x) / t) * ψ k x) =
            fun x => ((applyKernel μ K t φ x - φ x) * ψ k x) / t by ext x; ring, integral_div]
        simpa [sub_mul] using congrArg (· / t) h2
      have h4 : ∫ x, D x * ψ k x ∂μ =
          (∫ x, ((applyKernel μ K t φ x - φ x) / t) * ψ k x ∂μ) - ∫ x, Lφ x * ψ k x ∂μ := by
        simpa [D, sub_mul] using h1
      rw [h4, h3, spectral_apply_coeff hψ_mem hψ_cont hψ_bound hM_nn hψ_orth (hterm_sum t htpos)
        hφ_mem k, hLφ_coeff k]
      ring
    rw [hcoeff, mul_pow]
  have hsqrt_tendsto : Tendsto
      (fun t : ℝ => Real.sqrt ((lpNorm (fun x => (applyKernel μ K t φ x - φ x) / t - Lφ x) 2 μ) ^ 2))
      (𝓝[Ioi 0] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq_tendsto
  simpa [Real.sqrt_zero, Real.sqrt_sq lpNorm_nonneg, Lφ] using hsqrt_tendsto

private lemma main_one (h1 : H1) (h2 : H2) (h3 : H3) :
    ∃ K : ℝ → ℝ → ℝ → ℝ, IsDiffusionKernel 1 K ∧
      let μ := speedMeasure 1
      ∀ (t : ℝ), 0 < t →
        ∀ p : ℝ≥0∞, 1 ≤ p →
          (∀ u, MemLp u p μ → MemLp (applyKernel μ K t u) p μ) ∧
          ∀ f : ℕ → ℝ → ℝ, (∀ n, MemLp (f n) p μ) →
            (∃ B : ℝ, ∀ n, lpNorm (f n) p μ ≤ B) →
            ∃ σ : ℕ → ℕ, StrictMono σ ∧
              ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j →
                lpNorm (applyKernel μ K t (f (σ i)) -
                  applyKernel μ K t (f (σ j))) p μ < ε := by
  set μ := speedMeasure 1
  haveI : IsFiniteMeasure μ := speedMeasure_isFinite zero_lt_one
  rcases h1 with ⟨G, hG_props, hG_res, hG_gen, hG_ode, hG_inj⟩
  have hG1 := hG_props 1 zero_lt_one
  have hG1_abs : ∀ x y, |G 1 x y| ≤ |G 1 x x| := fun x y => by
    rw [abs_of_nonneg (hG1.2.1 x y).1, abs_of_nonneg (hG1.2.1 x x).1]; exact hG1.2.2.1 x y
  obtain ⟨ν, ψ, hν_ne, hν_sum, hψ_mem, hψ_orth, hψ_eig, hparseval⟩ :=
    h2 (G 1) hG1.1 (fun x y => (hG1.2.1 x y).2) hG1.2.2.2.1 hG1_abs hG_inj
  let lam : ℕ → ℝ := fun k => 1 / ν k - 1
  have hψ_ode : ∀ k, ContDiff ℝ 2 (ψ k) ∧
      ∀ x, deriv (deriv (ψ k)) x - x ^ 3 * deriv (ψ k) x = -lam k * ψ k x := fun k =>
    hG_ode (lam k) (ψ k) (hψ_mem k) (fun x => by
      have h1lam : 1 + lam k = 1 / ν k := by dsimp [lam]; ring
      rw [h1lam, hψ_eig k x]; have hne := hν_ne k; field_simp)
  have hψ_sq_int : ∀ k, Integrable (fun x => (ψ k x) ^ 2) μ := fun k =>
    integrable_sq_of_memLp_two (hψ_mem k)
  have hψ_sq_one : ∀ k, ∫ x, (ψ k x) ^ 2 ∂μ = 1 := fun k => by simpa [sq] using hψ_orth k k
  have hlam_nn : ∀ k, 0 ≤ lam k := fun k =>
    (h3 (lam k) (ψ k) (hψ_ode k).1 (hψ_ode k).2 (hψ_sq_int k) (hψ_sq_one k)).1
  let M : ℕ → ℝ := fun k =>
    (3 + 2 * Real.sqrt (lam k)) * Real.exp ((3 / 8) * (4 * lam k + 1) ^ ((2 : ℝ) / 3))
  have hM_nn : ∀ k, 0 ≤ M k := fun k => by dsimp [M]; positivity
  have hψ_bound : ∀ k x, |ψ k x| ≤ M k := fun k =>
    (h3 (lam k) (ψ k) (hψ_ode k).1 (hψ_ode k).2 (hψ_sq_int k) (hψ_sq_one k)).2
  have hψ_cont : ∀ k, Continuous (ψ k) := fun k => (hψ_ode k).1.continuous
  have hν_eq : ∀ k, ν k = 1 / (1 + lam k) := fun k => by
    have hne := hν_ne k; dsimp [lam]; field_simp; ring
  have hν_pos : ∀ k, 0 < ν k := fun k => by rw [hν_eq k]; have := hlam_nn k; positivity
  have hterm_sum : ∀ t : ℝ, 0 < t → Summable (fun k => Real.exp (-lam k * t) * (M k) ^ 2) := by
    intro t ht
    obtain ⟨C, hC, hbound⟩ := spectral_weight_bound ht
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hν_sum.mul_left C)
    have h1 := hbound (lam k) (hlam_nn k)
    have hpos : 0 < (1 + lam k) ^ 2 := by have := hlam_nn k; positivity
    have h2 := (le_div_iff₀ hpos).mpr h1
    have h3 : C / (1 + lam k) ^ 2 = C * (ν k) ^ 2 := by rw [hν_eq k]; ring
    linarith
  let K : ℝ → ℝ → ℝ → ℝ := fun t x y => ∑' k, Real.exp (-lam k * t) * ψ k x * ψ k y
  have hK_symm : ∀ t x y, K t x y = K t y x := fun t x y => by dsimp [K]; congr 1; ext k; ring
  have hK_cont : ∀ t : ℝ, 0 < t → Continuous (fun xy : ℝ × ℝ => K t xy.1 xy.2) := fun t ht =>
    spectral_K_cont hψ_cont hψ_bound hM_nn (hterm_sum t ht)
  have hK_bd : ∀ t : ℝ, 0 < t → ∀ x y, |K t x y| ≤ ∑' k, Real.exp (-lam k * t) * (M k) ^ 2 :=
    fun t ht => spectral_K_abs_le hψ_bound hM_nn (hterm_sum t ht)
  have hGα_eig : ∀ α : ℝ, 0 < α → ∀ k x, ∫ y, G α x y * ψ k y ∂μ = (α + lam k)⁻¹ * ψ k x := by
    intro α hα k x
    have hGα := hG_props α hα
    have hprod : Integrable (fun yz : ℝ × ℝ => G α x yz.1 * G 1 yz.1 yz.2 * ψ k yz.2) (μ.prod μ) := by
      have h1 := hs_prod_integrable hG1.1 hG1.2.2.2.1 (hψ_mem k) (memLp_const 1)
      have hdom : Integrable (fun yz : ℝ × ℝ => G α x x * |G 1 yz.1 yz.2 * ψ k yz.2|) (μ.prod μ) := by
        simpa using h1.abs.const_mul (G α x x)
      refine hdom.mono' (((hGα.1.comp (continuous_const.prodMk continuous_fst)).aestronglyMeasurable.mul
        hG1.1.aestronglyMeasurable).mul (hψ_mem k).aestronglyMeasurable.comp_snd)
        (Eventually.of_forall fun yz => ?_)
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (hGα.2.1 x yz.1).1]
      exact mul_le_mul_of_nonneg_right (hGα.2.2.1 x yz.1) (abs_nonneg _)
    have hres_int : ∫ z, (G 1 x z - G α x z) * ψ k z ∂μ =
        (α - 1) * ∫ z, (∫ y, G α x y * G 1 y z ∂μ) * ψ k z ∂μ := by
      rw [← integral_const_mul]; congr 1; ext z
      have hres := hG_res α 1 hα zero_lt_one x z
      rw [show G 1 x z - G α x z = -(G α x z - G 1 x z) by ring, hres]; ring
    have hGαx_cont : Continuous (G α x) := hGα.1.comp (continuous_const.prodMk continuous_id)
    have hGαx_mem : MemLp (G α x) 2 μ :=
      memLp_of_continuous_bounded zero_lt_one hGαx_cont
        (fun y => by rw [abs_of_nonneg (hGα.2.1 x y).1]; exact hGα.2.2.1 x y) 2
    have hG1x_cont : Continuous (G 1 x) := hG1.1.comp (continuous_const.prodMk continuous_id)
    have hG1x_mem : MemLp (G 1 x) 2 μ :=
      memLp_of_continuous_bounded zero_lt_one hG1x_cont
        (fun y => by rw [abs_of_nonneg (hG1.2.1 x y).1]; exact hG1.2.2.1 x y) 2
    have hLHS : ∫ z, (G 1 x z - G α x z) * ψ k z ∂μ =
        ν k * ψ k x - ∫ z, G α x z * ψ k z ∂μ := by
      have hsub := integral_sub (hG1x_mem.integrable_mul (hψ_mem k)) (hGαx_mem.integrable_mul (hψ_mem k))
      have hsub' : ∫ z, (G 1 x z - G α x z) * ψ k z ∂μ =
          (∫ z, G 1 x z * ψ k z ∂μ) - ∫ z, G α x z * ψ k z ∂μ := by
        simpa [Pi.mul_apply, sub_mul] using hsub
      rw [hsub', hψ_eig k x]
    have hRHS : ∫ z, (∫ y, G α x y * G 1 y z ∂μ) * ψ k z ∂μ =
        ν k * ∫ y, G α x y * ψ k y ∂μ := by
      have hL : ∫ z, (∫ y, G α x y * G 1 y z ∂μ) * ψ k z ∂μ =
          ∫ z, ∫ y, G α x y * G 1 y z * ψ k z ∂μ ∂μ := by
        congr 1; ext z; rw [← integral_mul_const]
      rw [hL, ← integral_integral_swap hprod]
      have hinner : ∀ y, ∫ z, G α x y * G 1 y z * ψ k z ∂μ = G α x y * (ν k * ψ k y) := by
        intro y
        rw [show (fun z => G α x y * G 1 y z * ψ k z) = fun z => G α x y * (G 1 y z * ψ k z) by ext z; ring,
          integral_const_mul, hψ_eig k y]
      simp_rw [hinner, show ∀ y, G α x y * (ν k * ψ k y) = ν k * (G α x y * ψ k y) by intro y; ring,
        integral_const_mul]
    rw [hLHS, hRHS] at hres_int
    have hfac : (1 + (α - 1) * ν k) * ∫ y, G α x y * ψ k y ∂μ = ν k * ψ k x := by linarith
    have hcoef : 1 + (α - 1) * ν k = (α + lam k) * ν k := by
      rw [hν_eq k]
      have h1p : (1 + lam k) ≠ 0 := by linarith [hlam_nn k]
      field_simp
      ring
    rw [hcoef] at hfac
    have hνp := hν_pos k
    have hap : 0 < α + lam k := by linarith [hlam_nn k]
    have hfac2 : (α + lam k) * ∫ y, G α x y * ψ k y ∂μ = ψ k x := by nlinarith
    calc ∫ y, G α x y * ψ k y ∂μ
        = (α + lam k)⁻¹ * ((α + lam k) * ∫ y, G α x y * ψ k y ∂μ) := by field_simp
      _ = (α + lam k)⁻¹ * ψ k x := by rw [hfac2]
  have hK_int_one : ∀ t : ℝ, 0 < t → ∀ x, Integrable (K t x) μ ∧ (∫ y, K t x y ∂μ) = 1 := by
    intro t ht x
    have hcontx : Continuous (K t x) := (hK_cont t ht).comp (continuous_const.prodMk continuous_id)
    refine ⟨(memLp_of_continuous_bounded zero_lt_one hcontx (hK_bd t ht x) 1).integrable le_rfl, ?_⟩
    have hck_zero : ∀ k, lam k ≠ 0 → ∫ y, ψ k y ∂μ = 0 := by
      intro k hne
      have hprod := hs_prod_integrable hG1.1 hG1.2.2.2.1 (hψ_mem k) (memLp_const 1)
      have hswap : ∫ x', (∫ y', G 1 x' y' * ψ k y' ∂μ) * 1 ∂μ =
          ∫ y', (∫ x', G 1 x' y' * 1 ∂μ) * ψ k y' ∂μ := by
        have hL : ∫ x', (∫ y', G 1 x' y' * ψ k y' ∂μ) * 1 ∂μ =
            ∫ x', ∫ y', G 1 x' y' * ψ k y' * 1 ∂μ ∂μ := by congr 1; ext x'; simp
        have hR : ∫ y', (∫ x', G 1 x' y' * 1 ∂μ) * ψ k y' ∂μ =
            ∫ y', ∫ x', G 1 x' y' * ψ k y' * 1 ∂μ ∂μ := by
          congr 1; ext y'; rw [← integral_mul_const]; congr 1; ext x'; ring
        rw [hL, hR, integral_integral_swap hprod]
      have hLHS : ∫ x', (∫ y', G 1 x' y' * ψ k y' ∂μ) * 1 ∂μ = ν k * ∫ x', ψ k x' ∂μ := by
        have hψ_eig' : ∀ x', ∫ y', G 1 x' y' * ψ k y' ∂μ = ν k * ψ k x' := hψ_eig k
        simp_rw [hψ_eig', mul_one]; rw [integral_const_mul]
      have hRHS : ∫ y', (∫ x', G 1 x' y' * 1 ∂μ) * ψ k y' ∂μ = ∫ y', ψ k y' ∂μ := by
        congr 1; ext y'
        have hsym : ∀ x', G 1 x' y' = G 1 y' x' := fun x' => (hG1.2.1 x' y').2
        have : ∫ x', G 1 x' y' * 1 ∂μ = 1 := by
          simp_rw [mul_one, hsym]
          simpa using (hG1.2.2.2.2 y').2
        rw [this, one_mul]
      rw [hLHS, hRHS] at hswap
      have hν_ne1 : ν k ≠ 1 := fun heq => hne (by dsimp [lam]; rw [heq]; norm_num)
      exact (mul_eq_zero.mp (by linarith : (ν k - 1) * ∫ y, ψ k y ∂μ = 0)).resolve_left
        (sub_ne_zero.mpr hν_ne1)
    let g : ℝ → ℝ := applyKernel μ K t (fun _ => 1)
    have hg_cb := spectral_apply_cont_bound (μ := μ) hψ_cont hψ_bound hM_nn (hterm_sum t ht)
      (integrable_const (μ := μ) 1)
    have hg_mem : MemLp g 2 μ := memLp_of_continuous_bounded zero_lt_one hg_cb.1 hg_cb.2 2
    have hg_coeff : ∀ j, ∫ z, (g z - 1) * ψ j z ∂μ = 0 := by
      intro j
      have hgj : ∫ z, g z * ψ j z ∂μ = Real.exp (-lam j * t) * ∫ y, 1 * ψ j y ∂μ :=
        spectral_apply_coeff (μ := μ) hψ_mem hψ_cont hψ_bound hM_nn hψ_orth (hterm_sum t ht)
          (memLp_const 1) j
      have hsub : ∫ z, (g z - 1) * ψ j z ∂μ = (∫ z, g z * ψ j z ∂μ) - ∫ z, 1 * ψ j z ∂μ := by
        simpa [sub_mul] using integral_sub (hg_mem.integrable_mul (hψ_mem j))
          ((memLp_const (p := 2) (1 : ℝ)).integrable_mul (hψ_mem j))
      rw [hsub, hgj]
      by_cases h0 : lam j = 0
      · simp [h0]
      · simp [hck_zero j h0]
    have hsq0 : ∫ z, (g z - 1) ^ 2 ∂μ = 0 := by
      have hp : HasSum (fun k => (∫ z, (g z - 1) * ψ k z ∂μ) ^ 2) (∫ z, (g z - 1) ^ 2 ∂μ) :=
        hparseval (fun z => g z - 1) (hg_mem.sub (memLp_const 1))
      simp_rw [hg_coeff, zero_pow two_ne_zero] at hp
      exact hp.unique hasSum_zero
    have hae0 : (fun z => (g z - 1) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
        (integrable_sq_of_memLp_two (hg_mem.sub (memLp_const 1)))).mp hsq0
    have hfeq : g = fun _ => (1 : ℝ) :=
      eq_of_ae_eq_speedMeasure zero_lt_one hg_cb.1 continuous_const
        (hae0.mono fun z hz => by linarith [sq_eq_zero_iff.mp hz])
    simpa [g, applyKernel] using congr_fun hfeq x
  have hK_ck : ∀ s t : ℝ, 0 < s → 0 < t → ∀ x z, K (s + t) x z = ∫ y, K s x y * K t y z ∂μ := by
    intro s t hs ht x z
    have hKtz_int : Integrable (fun y => K t y z) μ := by
      simpa [hK_symm t] using (hK_int_one t ht z).1
    change K (s + t) x z = applyKernel μ K s (fun y => K t y z) x
    rw [spectral_apply_tsum hψ_cont hψ_bound hM_nn (hterm_sum s hs) hKtz_int x]
    have h2 : ∀ k, ∫ y, ψ k y * K t y z ∂μ = Real.exp (-lam k * t) * ψ k z := by
      intro k
      have hcomm : ∫ y, ψ k y * K t y z ∂μ = applyKernel μ K t (ψ k) z := by
        dsimp [applyKernel]; congr 1; ext y; rw [hK_symm t z y, mul_comm]
      rw [hcomm, spectral_apply_tsum hψ_cont hψ_bound hM_nn (hterm_sum t ht)
        ((hψ_mem k).integrable one_le_two) z, tsum_eq_single k]
      · rw [hψ_orth k k]; simp
      · intro j hj; rw [hψ_orth j k, if_neg hj, mul_zero]
    simp_rw [h2]; dsimp [K]; congr 1; ext k
    rw [show -lam k * (s + t) = -lam k * s + -lam k * t by ring, Real.exp_add]; ring
  refine ⟨K, ⟨fun t ht => ⟨hK_cont t ht, fun x y =>
      ⟨spectral_kernel_nonneg hG_props hGα_eig hψ_mem hψ_cont hψ_bound hM_nn hψ_orth hparseval
        hlam_nn ht (hterm_sum t ht) x y, hK_symm t x y⟩, hK_int_one t ht⟩,
    hK_ck, fun φ hφ hsupp => spectral_kernel_gen hG1.1 (fun x y => (hG1.2.1 x y).2) hG1.2.2.2.1
      (hG_gen 1 zero_lt_one) hν_ne (fun _ => rfl) hlam_nn hψ_mem hψ_cont hψ_bound hM_nn hψ_orth
      hψ_eig hparseval hterm_sum φ hφ hsupp⟩,
    fun t ht p hp => spectral_kernel_compact_Lp hψ_cont hψ_bound hM_nn (hterm_sum t ht) hp⟩

/-! Section 5: Scaling from `a = 1` to all `a > 0` -/

private lemma memLp_smul_measure_iff' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) {p : ℝ≥0∞} {f : α → ℝ} :
    MemLp f p (c • μ) ↔ MemLp f p μ := by
  have h_ae : AEStronglyMeasurable f (c • μ) ↔ AEStronglyMeasurable f μ := by
    constructor
    · intro h
      have h1 : μ = c⁻¹ • (c • μ) := by
        rw [smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul]
      rw [h1]; exact h.smul_measure c⁻¹
    · intro h; exact h.smul_measure c
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨h_ae.mp h1, ?_⟩
    rw [eLpNorm_smul_measure_of_ne_zero hc0] at h2
    have hcp : 0 < c ^ (1 / p).toReal := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) hctop
    have hctop' : c ^ (1 / p).toReal ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hctop
    by_contra hinf
    push Not at hinf
    have heq : eLpNorm f p μ = ⊤ := top_unique hinf
    rw [heq, smul_eq_mul, ENNReal.mul_top hcp.ne'] at h2
    exact lt_irrefl ⊤ h2
  · intro ⟨h1, h2⟩
    refine ⟨h_ae.mpr h1, ?_⟩
    rw [eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg hctop) h2

private lemma speedMeasure_eq_scale {a : ℝ} (ha : 0 < a) :
    speedMeasure a = ENNReal.ofReal (a ^ (-(1 / 4 : ℝ))) •
      Measure.map (fun y => a ^ (-(1 / 4 : ℝ)) * y) (speedMeasure 1) := by
  set c : ℝ := a ^ (-(1 / 4 : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos ha _
  have hac4 : a * c ^ 4 = 1 := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ ha.ne'
  ext s hs
  rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_const_mul c) hs]
  unfold speedMeasure
  rw [withDensity_apply _ hs, withDensity_apply _ ((measurable_const_mul c) hs)]
  rw [← lintegral_indicator hs, ← lintegral_indicator ((measurable_const_mul c) hs)]
  have hmap : Measure.map (fun y : ℝ => c * y) volume = ENNReal.ofReal c⁻¹ • volume := by
    have := Real.map_volume_mul_left hc.ne'
    simpa [abs_of_pos hc] using this
  have h1 := lintegral_map (f := s.indicator (fun x => ENNReal.ofReal (Real.exp (-a * x ^ 4 / 4))))
    (μ := volume) (g := fun y : ℝ => c * y)
    ((Measurable.indicator (by fun_prop) hs)) (measurable_const_mul c)
  rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
  have h2 : ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ *
      ∫⁻ x, s.indicator (fun x => ENNReal.ofReal (Real.exp (-a * x ^ 4 / 4))) x ∂volume) =
      ∫⁻ x, s.indicator (fun x => ENNReal.ofReal (Real.exp (-a * x ^ 4 / 4))) x ∂volume := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one, one_mul]
  rw [← h2, h1]
  congr 1; congr 1; ext y
  by_cases hy : c * y ∈ s
  · simp only [Set.mem_preimage, hy, indicator_of_mem]
    congr 2
    calc -a * (c * y) ^ 4 / 4 = -(a * c ^ 4) * y ^ 4 / 4 := by ring
      _ = -1 * y ^ 4 / 4 := by rw [hac4]
  · simp [hy]

private lemma integral_speedMeasure_scale {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ x, f x ∂(speedMeasure a) =
      a ^ (-(1 / 4 : ℝ)) * ∫ y, f (a ^ (-(1 / 4 : ℝ)) * y) ∂(speedMeasure 1) := by
  set c : ℝ := a ^ (-(1 / 4 : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos ha _
  rw [speedMeasure_eq_scale ha, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
  congr 1
  exact (Homeomorph.mulLeft₀ c hc.ne').measurableEmbedding.integral_map f

private lemma integrable_speedMeasure_scale_iff {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    Integrable f (speedMeasure a) ↔
      Integrable (fun y => f (a ^ (-(1 / 4 : ℝ)) * y)) (speedMeasure 1) := by
  set c : ℝ := a ^ (-(1 / 4 : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos ha _
  rw [speedMeasure_eq_scale ha,
    integrable_smul_measure (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
  exact (Homeomorph.mulLeft₀ c hc.ne').measurableEmbedding.integrable_map_iff

private lemma memLp_speedMeasure_scale_iff {a : ℝ} (ha : 0 < a) (p : ℝ≥0∞) (f : ℝ → ℝ) :
    MemLp f p (speedMeasure a) ↔
      MemLp (fun y => f (a ^ (-(1 / 4 : ℝ)) * y)) p (speedMeasure 1) := by
  set c : ℝ := a ^ (-(1 / 4 : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos ha _
  have hme : MeasurableEmbedding (fun y : ℝ => c * y) :=
    (Homeomorph.mulLeft₀ c hc.ne').measurableEmbedding
  rw [speedMeasure_eq_scale ha,
    memLp_smul_measure_iff' (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
  have hqmp : Measure.QuasiMeasurePreserving (fun x : ℝ => c⁻¹ * x)
      (Measure.map (fun y => c * y) (speedMeasure 1)) (speedMeasure 1) :=
    ⟨measurable_const_mul c⁻¹, by
      rw [Measure.map_map (measurable_const_mul c⁻¹) hme.measurable]
      have : (fun x : ℝ => c⁻¹ * x) ∘ (fun y : ℝ => c * y) = id := by
        ext y; simp [inv_mul_cancel_left₀ hc.ne']
      rw [this, Measure.map_id]⟩
  constructor
  · intro hf
    refine ⟨hf.aestronglyMeasurable.comp_measurable hme.measurable, ?_⟩
    have heq : (fun y => f (c * y)) = f ∘ (fun y => c * y) := rfl
    rw [heq, ← eLpNorm_map_measure hf.aestronglyMeasurable hme.measurable.aemeasurable]
    exact hf.eLpNorm_lt_top
  · intro hf
    have haes : AEStronglyMeasurable f (Measure.map (fun y => c * y) (speedMeasure 1)) := by
      have : f = (fun y => f (c * y)) ∘ (fun x => c⁻¹ * x) := by
        ext x; simp [mul_inv_cancel_left₀ hc.ne']
      rw [this]
      exact hf.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp
    refine ⟨haes, ?_⟩
    rw [eLpNorm_map_measure haes hme.measurable.aemeasurable]
    exact hf.eLpNorm_lt_top

private lemma lpNorm_speedMeasure_scale {a : ℝ} (ha : 0 < a) {p : ℝ≥0∞} (hp : p ≠ 0)
    (f : ℝ → ℝ) :
    lpNorm f p (speedMeasure a) =
      (a ^ (-(1 / 4 : ℝ))) ^ p.toReal⁻¹ *
        lpNorm (fun y => f (a ^ (-(1 / 4 : ℝ)) * y)) p (speedMeasure 1) := by
  set c : ℝ := a ^ (-(1 / 4 : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos ha _
  by_cases hf : MemLp f p (speedMeasure a)
  · have hf1 : MemLp (fun y => f (c * y)) p (speedMeasure 1) :=
      (memLp_speedMeasure_scale_iff ha p f).mp hf
    have hme : MeasurableEmbedding (fun y : ℝ => c * y) :=
      (Homeomorph.mulLeft₀ c hc.ne').measurableEmbedding
    have haes : AEStronglyMeasurable f (Measure.map (fun y => c * y) (speedMeasure 1)) := by
      have hsm := (memLp_smul_measure_iff' (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top).mp
        (by rwa [← speedMeasure_eq_scale ha])
      exact hsm.aestronglyMeasurable
    have h1 : eLpNorm f p (speedMeasure a) =
        ENNReal.ofReal c ^ p.toReal⁻¹ * eLpNorm (fun y => f (c * y)) p (speedMeasure 1) := by
      rw [speedMeasure_eq_scale ha, eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hc).ne',
        eLpNorm_map_measure haes hme.measurable.aemeasurable, smul_eq_mul]
      have hinv : (1 / p).toReal = p.toReal⁻¹ := by simp [one_div]
      rw [hinv]; rfl
    rw [← toReal_eLpNorm hf.aestronglyMeasurable, ← toReal_eLpNorm hf1.aestronglyMeasurable, h1,
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hc.le]
  · have hf1 : ¬ MemLp (fun y => f (c * y)) p (speedMeasure 1) := by
      rwa [← memLp_speedMeasure_scale_iff ha p f]
    rw [lpNorm_of_not_memLp hf, lpNorm_of_not_memLp hf1, mul_zero]

end Helpers

/-! Section 6: Main Reduction Theorem -/

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_299043.main := by
  intro h1 h2 h3 a ha
  obtain ⟨K₁, hK₁_diff, hK₁_comp⟩ := main_one h1 h2 h3
  set c : ℝ := a ^ (-(1 / 4 : ℝ))
  have hc : 0 < c := Real.rpow_pos_of_pos ha _
  have hc_ne : c ≠ 0 := hc.ne'
  have hac4 : a * c ^ 4 = 1 := by
    dsimp [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
    norm_num
    rw [Real.rpow_neg_one]
    exact mul_inv_cancel₀ ha.ne'
  set α_t : ℝ := c⁻¹ ^ 2
  have hα_t : 0 < α_t := by positivity
  let K : ℝ → ℝ → ℝ → ℝ := fun t x y => c⁻¹ * K₁ (α_t * t) (c⁻¹ * x) (c⁻¹ * y)
  have happly_scale : ∀ t u x,
      applyKernel (speedMeasure a) K t u x =
        applyKernel (speedMeasure 1) K₁ (α_t * t) (fun y => u (c * y)) (c⁻¹ * x) := by
    intro t u x
    dsimp [applyKernel, K]
    rw [integral_speedMeasure_scale ha]
    have hsimp : ∀ y, c⁻¹ * K₁ (α_t * t) (c⁻¹ * x) (c⁻¹ * (a ^ (-(1 / 4 : ℝ)) * y)) * u (a ^ (-(1 / 4 : ℝ)) * y) =
        c⁻¹ * (K₁ (α_t * t) (c⁻¹ * x) y * u (c * y)) := by
      intro y; change c⁻¹ * K₁ (α_t * t) (c⁻¹ * x) (c⁻¹ * (c * y)) * u (c * y) = _
      rw [inv_mul_cancel_left₀ hc_ne]; ring
    simp_rw [hsimp]
    rw [integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  refine ⟨K, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have h1 := hK₁_diff.1 (α_t * t) (mul_pos hα_t ht)
      refine ⟨?_, ?_, ?_⟩
      · exact continuous_const.mul (h1.1.comp ((continuous_const.mul continuous_fst).prodMk
          (continuous_const.mul continuous_snd)))
      · intro x y
        exact ⟨mul_nonneg (inv_nonneg.mpr hc.le) (h1.2.1 _ _).1, by dsimp [K]; rw [(h1.2.1 _ _).2]⟩
      · intro x
        have h1x := h1.2.2 (c⁻¹ * x)
        refine ⟨?_, ?_⟩
        · rw [integrable_speedMeasure_scale_iff ha]
          have : (fun y => K t x (c * y)) = fun y => c⁻¹ * K₁ (α_t * t) (c⁻¹ * x) y := by
            ext y; dsimp [K]; rw [inv_mul_cancel_left₀ hc_ne]
          rw [this]; exact h1x.1.const_mul c⁻¹
        · rw [integral_speedMeasure_scale ha]
          have : (fun y => K t x (c * y)) = fun y => c⁻¹ * K₁ (α_t * t) (c⁻¹ * x) y := by
            ext y; dsimp [K]; rw [inv_mul_cancel_left₀ hc_ne]
          rw [this, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul, h1x.2]
    · intro s t hs ht x z
      rw [integral_speedMeasure_scale ha]
      have hsimp : (fun y => K s x (c * y) * K t (c * y) z) =
          fun y => c⁻¹ * (c⁻¹ * (K₁ (α_t * s) (c⁻¹ * x) y * K₁ (α_t * t) y (c⁻¹ * z))) := by
        ext y; dsimp [K]; rw [inv_mul_cancel_left₀ hc_ne]; ring
      rw [hsimp, integral_const_mul, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
      dsimp [K]
      rw [mul_add, hK₁_diff.2.1 (α_t * s) (α_t * t) (mul_pos hα_t hs) (mul_pos hα_t ht) (c⁻¹ * x) (c⁻¹ * z)]
    · intro φ hφ hsupp
      let φ₁ : ℝ → ℝ := fun y => φ (c * y)
      have hφ₁ : ContDiff ℝ ∞ φ₁ := hφ.comp (contDiff_const.mul contDiff_id)
      have hsupp₁ : HasCompactSupport φ₁ :=
        hsupp.comp_homeomorph (Homeomorph.mulLeft₀ c hc_ne)
      have hgen₁ := hK₁_diff.2.2 φ₁ hφ₁ hsupp₁
      have hderiv1 : ∀ y, deriv φ₁ y = c * deriv φ (c * y) := by
        intro y
        have h := ((hφ.differentiable (by simp) (c * y)).hasDerivAt.comp y
          ((hasDerivAt_id y).const_mul c))
        have heq : (φ ∘ fun z => c * z) = φ₁ := rfl
        rw [heq] at h
        simpa [mul_comm] using h.deriv
      have hderiv2 : ∀ y, deriv (deriv φ₁) y = c ^ 2 * deriv (deriv φ) (c * y) := by
        intro y
        have hd1 : Differentiable ℝ (deriv φ) :=
          ((contDiff_infty_iff_deriv.mp hφ).2).differentiable (by simp)
        have h := ((hd1 (c * y)).hasDerivAt.comp y ((hasDerivAt_id y).const_mul c)).const_mul c
        have heq : (fun z => c * (deriv φ ∘ fun w => c * w) z) = deriv φ₁ := by
          ext z; exact (hderiv1 z).symm
        rw [heq] at h
        simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using h.deriv
      have hscale_gen : ∀ t : ℝ, 0 < t →
          lpNorm (fun x => (applyKernel (speedMeasure a) K t φ x - φ x) / t -
            (deriv (deriv φ) x - a * x ^ 3 * deriv φ x)) 2 (speedMeasure a) =
          c ^ ((2 : ℝ≥0∞).toReal⁻¹) * α_t *
            lpNorm (fun y => (applyKernel (speedMeasure 1) K₁ (α_t * t) φ₁ y - φ₁ y) / (α_t * t) -
              (deriv (deriv φ₁) y - 1 * y ^ 3 * deriv φ₁ y)) 2 (speedMeasure 1) := by
        intro t ht
        rw [lpNorm_speedMeasure_scale ha (by norm_num)]
        have hfun : (fun y => (applyKernel (speedMeasure a) K t φ (c * y) - φ (c * y)) / t -
            (deriv (deriv φ) (c * y) - a * (c * y) ^ 3 * deriv φ (c * y))) =
            α_t • (fun y => (applyKernel (speedMeasure 1) K₁ (α_t * t) φ₁ y - φ₁ y) / (α_t * t) -
              (deriv (deriv φ₁) y - 1 * y ^ 3 * deriv φ₁ y)) := by
          ext y
          rw [Pi.smul_apply, smul_eq_mul, happly_scale, inv_mul_cancel_left₀ hc_ne, hderiv1, hderiv2]
          dsimp [φ₁, α_t]
          have hac3 : a * c ^ 3 = c⁻¹ := by
            have : a * c ^ 4 = 1 := hac4
            field_simp; linarith
          have h1 : (applyKernel (speedMeasure 1) K₁ (c⁻¹ ^ 2 * t) (fun y => φ (c * y)) y - φ (c * y)) / t =
              c⁻¹ ^ 2 * ((applyKernel (speedMeasure 1) K₁ (c⁻¹ ^ 2 * t) (fun y => φ (c * y)) y - φ (c * y)) /
                (c⁻¹ ^ 2 * t)) := by field_simp
          have h2 : deriv (deriv φ) (c * y) - a * (c * y) ^ 3 * deriv φ (c * y) =
              c⁻¹ ^ 2 * (c ^ 2 * deriv (deriv φ) (c * y) - 1 * y ^ 3 * (c * deriv φ (c * y))) := by
            have h3 : a * (c * y) ^ 3 = c⁻¹ * y ^ 3 := by
              calc a * (c * y) ^ 3 = (a * c ^ 3) * y ^ 3 := by ring
                _ = c⁻¹ * y ^ 3 := by rw [hac3]
            rw [h3]; field_simp
          linarith
        rw [hfun, lpNorm_const_smul, Real.nnnorm_of_nonneg hα_t.le]
        simp only [NNReal.coe_mk]
        ring
      have hmul_tendsto : Tendsto (fun t : ℝ => α_t * t) (𝓝[Ioi 0] 0) (𝓝[Ioi 0] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · simpa using ((continuous_const_mul α_t).tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_pos hα_t ht
      have hcomp_t := (hgen₁.comp hmul_tendsto).const_mul (c ^ ((2 : ℝ≥0∞).toReal⁻¹) * α_t)
      rw [mul_zero] at hcomp_t
      refine hcomp_t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hscale_gen t ht).symm
  · dsimp only
    intro t ht p hp
    have hp0 : p ≠ 0 := (lt_of_lt_of_le (zero_lt_one : (0 : ℝ≥0∞) < 1) hp).ne'
    have h1 := hK₁_comp (α_t * t) (mul_pos hα_t ht) p hp
    refine ⟨fun u hu => ?_, ?_⟩
    · rw [memLp_speedMeasure_scale_iff ha p]
      have hu1 := (memLp_speedMeasure_scale_iff ha p u).mp hu
      have heq : (fun y => applyKernel (speedMeasure a) K t u (c * y)) =
          applyKernel (speedMeasure 1) K₁ (α_t * t) (fun y => u (c * y)) := by
        ext y; rw [happly_scale, inv_mul_cancel_left₀ hc_ne]
      rw [heq]; exact h1.1 _ hu1
    · intro f hf ⟨B, hB⟩
      let f₁ : ℕ → ℝ → ℝ := fun n y => f n (c * y)
      have hf₁ : ∀ n, MemLp (f₁ n) p (speedMeasure 1) := fun n =>
        (memLp_speedMeasure_scale_iff ha p (f n)).mp (hf n)
      have hcp_pos : 0 < c ^ p.toReal⁻¹ := Real.rpow_pos_of_pos hc _
      have hB₁ : ∃ B₁ : ℝ, ∀ n, lpNorm (f₁ n) p (speedMeasure 1) ≤ B₁ := by
        refine ⟨B / c ^ p.toReal⁻¹, fun n => ?_⟩
        have hsc := lpNorm_speedMeasure_scale ha hp0 (f n)
        have hle := hB n
        rw [hsc] at hle
        exact (le_div_iff₀' hcp_pos).mpr hle
      obtain ⟨σ, hσ_mono, hσ_cauchy⟩ := h1.2 f₁ hf₁ hB₁
      refine ⟨σ, hσ_mono, fun ε hε => ?_⟩
      obtain ⟨N, hN⟩ := hσ_cauchy (ε / c ^ p.toReal⁻¹) (div_pos hε hcp_pos)
      refine ⟨N, fun i j hi hj => ?_⟩
      rw [lpNorm_speedMeasure_scale ha hp0]
      have heq : (fun y => (applyKernel (speedMeasure a) K t (f (σ i)) -
          applyKernel (speedMeasure a) K t (f (σ j))) (c * y)) =
          applyKernel (speedMeasure 1) K₁ (α_t * t) (f₁ (σ i)) -
            applyKernel (speedMeasure 1) K₁ (α_t * t) (f₁ (σ j)) := by
        ext y; simp only [Pi.sub_apply, happly_scale, inv_mul_cancel_left₀ hc_ne, f₁]
      rw [heq]
      exact (lt_div_iff₀' hcp_pos).mp (hN i j hi hj)

end

end OMA.R_mo_299043_R1
