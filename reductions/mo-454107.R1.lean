import OMAStatements.S_mo_454107
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Laguerre-Gaussian self-dual reduction for planar Cohn-Elkies magic functions

We rescale the planar Cohn-Elkies target to the self-dual hexagonal lattice
normalization `λ = √(2 / √3)` (so `λ² = 2 / √3` and `2π λ² = 4π / √3`) and
expand the self-dual radial auxiliary function in the 2D Laguerre-Gaussian
eigenbasis `φ_k(x) = L_k(2π ‖x‖²) exp(-π ‖x‖²)`.

- `H1`: Each `φ_k` is a 2D Fourier eigenfunction with eigenvalue `(-1)^k`.
- `H2`: Uniform decay bounds `|L_k(u)| exp(-u/2) ≤ A` and
  `u² |L_k(u)| exp(-u/2) ≤ A (k+1)²` for all `u ≥ 0`.
- `H3`: Existence of rapidly decaying Laguerre coefficients `c_k` yielding
  a sharp 1D radial sign-constrained expansion at threshold `u₁ = 4π / √3`.
-/

namespace OMA.R_mo_454107_R1

open OMA.S_mo_454107 MeasureTheory Real
open scoped FourierTransform RealInnerProductSpace

private lemma laguerre_zero (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * (0 : ℝ) ^ j / (Nat.factorial j : ℝ)) = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [zero_pow hj]
  · simp

private lemma continuous_laguerre (k : ℕ) :
    Continuous (fun u : ℝ => ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)) := by
  refine continuous_finsetSum _ fun j _ => ?_
  fun_prop

private lemma one_add_pow_four_le (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ 4 ≤ 8 * (1 + r ^ 4) := by
  have h1 : 0 ≤ (1 - r) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (1 - r ^ 2) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ r * (1 - r) ^ 2 := by positivity
  nlinarith

private lemma fourier_rescale (g : Plane → ℝ) (lam : ℝ) (hlam : 0 < lam) (ξ : Plane) :
    OMA.S_mo_454107.fourier (fun x => lam ^ 2 * g (lam • x)) ξ =
      OMA.S_mo_454107.fourier g (lam⁻¹ • ξ) := by
  unfold OMA.S_mo_454107.fourier
  rw [Real.fourier_eq, Real.fourier_eq]
  have hinner : ∀ x : Plane, ⟪x, ξ⟫ = ⟪lam • x, lam⁻¹ • ξ⟫ := by
    intro x
    rw [real_inner_smul_left, real_inner_smul_right]
    field_simp [hlam.ne']
  have hrew : (fun x : Plane =>
      Real.fourierChar (-⟪x, ξ⟫) • (((lam ^ 2 * g (lam • x) : ℝ) : ℂ))) =
      fun x : Plane => (lam ^ 2 : ℂ) *
        (Real.fourierChar (-⟪lam • x, lam⁻¹ • ξ⟫) • (g (lam • x) : ℂ)) := by
    ext x
    rw [hinner x]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Circle.smul_def, smul_eq_mul]
    ring
  rw [hrew, integral_const_mul]
  have hcomp := MeasureTheory.Measure.integral_comp_smul
    (μ := (volume : Measure Plane))
    (fun y : Plane => Real.fourierChar (-⟪y, lam⁻¹ • ξ⟫) • (g y : ℂ)) lam
  rw [hcomp]
  have hdim : Module.finrank ℝ Plane = 2 := by
    simp [Plane]
  rw [hdim, abs_of_pos (by positivity : 0 < (lam ^ 2)⁻¹)]
  rw [Complex.real_smul]
  simp only [Complex.ofReal_inv, Complex.ofReal_pow]
  rw [← mul_assoc]
  have hne : (lam : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hlam 2).ne'
  rw [mul_inv_cancel₀ hne, one_mul]

/-- `H1`: Each radial Laguerre-Gaussian is a 2D Fourier eigenfunction with eigenvalue `(-1)^k`. -/
def H1 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∀ (k : ℕ) (ξ : Plane),
    OMA.S_mo_454107.fourier
      (fun x : Plane => L k (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2)) ξ =
    (((-1 : ℝ) ^ k * (L k (2 * Real.pi * ‖ξ‖ ^ 2) * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ)

/-- `H2`: Uniform `L∞` and `u²`-weighted bounds for `L_k(u) exp(-u/2)` on `[0, ∞)`. -/
def H2 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (u : ℝ), 0 ≤ u →
    |L k u| * Real.exp (-(u / 2)) ≤ A ∧
    u ^ 2 * |L k u| * Real.exp (-(u / 2)) ≤ A * ((k : ℝ) + 1) ^ 2

/-- `H3`: Existence of Laguerre coefficients for a sharp self-dual 2D Cohn-Elkies function. -/
def H3 : Prop :=
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  ∃ c : ℕ → ℝ,
    Summable (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * |c k|) ∧
    (∑' k : ℕ, c k) = 1 ∧
    (∑' k : ℕ, (-1 : ℝ) ^ k * c k) = 1 ∧
    (∀ u : ℝ, 4 * Real.pi / Real.sqrt 3 ≤ u →
      (∑' k : ℕ, c k * L k u * Real.exp (-(u / 2))) ≤ 0) ∧
    (∀ u : ℝ, 0 ≤ u →
      0 ≤ (∑' k : ℕ, (-1 : ℝ) ^ k * c k * L k u * Real.exp (-(u / 2))))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_454107.main := by
  intro hH1 hH2 hH3
  let L : ℕ → ℝ → ℝ := fun k u =>
    ∑ j ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)
  let phi : ℕ → Plane → ℝ := fun k x =>
    L k (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2)
  have hphi_zero : ∀ k : ℕ, phi k 0 = 1 := fun k => by
    simp [phi, L, laguerre_zero]
  have hphi_cont : ∀ k : ℕ, Continuous (phi k) := fun k =>
    ((continuous_laguerre k).comp (by fun_prop)).mul (by fun_prop)
  obtain ⟨A, hA, hA_bound⟩ := hH2
  obtain ⟨c, hc_sum, hc_val, hc_fval, hc_le, hc_ge⟩ := hH3
  have hphi_decay : ∀ (k : ℕ) (x : Plane),
      |phi k x| ≤ 16 * A * ((k : ℝ) + 1) ^ 2 * (1 + ‖x‖) ^ (-4 : ℝ) := by
    intro k x
    let u : ℝ := 2 * Real.pi * ‖x‖ ^ 2
    have hu : 0 ≤ u := by positivity
    have hphi_abs : |phi k x| = |L k u| * Real.exp (-(u / 2)) := by
      have harg : -Real.pi * ‖x‖ ^ 2 = -(u / 2) := by
        dsimp [u]
        ring
      dsimp [phi]
      rw [abs_mul, abs_of_pos (Real.exp_pos _), harg]
    obtain ⟨hb0, hb2⟩ := hA_bound k u hu
    have hpi4 : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    have hnorm4 : ‖x‖ ^ 4 * |phi k x| ≤ A * ((k : ℝ) + 1) ^ 2 := by
      have hu2 : u ^ 2 = 4 * Real.pi ^ 2 * ‖x‖ ^ 4 := by
        dsimp [u]
        ring
      rw [hphi_abs]
      calc
        ‖x‖ ^ 4 * (|L k u| * Real.exp (-(u / 2)))
            ≤ (4 * Real.pi ^ 2) * (‖x‖ ^ 4 * (|L k u| * Real.exp (-(u / 2)))) := by
              have hnn : 0 ≤ ‖x‖ ^ 4 * (|L k u| * Real.exp (-(u / 2))) := by positivity
              nlinarith
        _ = u ^ 2 * |L k u| * Real.exp (-(u / 2)) := by
              rw [hu2]
              ring
        _ ≤ A * ((k : ℝ) + 1) ^ 2 := hb2
    have h1le : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hpos1 : 0 < 1 + ‖x‖ := by positivity
    have hmul : (1 + ‖x‖) ^ 4 * |phi k x| ≤ 16 * A * ((k : ℝ) + 1) ^ 2 := by
      calc
        (1 + ‖x‖) ^ 4 * |phi k x|
            ≤ 8 * (1 + ‖x‖ ^ 4) * |phi k x| := by
              gcongr
              exact one_add_pow_four_le ‖x‖ (norm_nonneg x)
        _ = 8 * (|phi k x| + ‖x‖ ^ 4 * |phi k x|) := by ring
        _ ≤ 8 * (A + A * ((k : ℝ) + 1) ^ 2) := by
              rw [hphi_abs] at *
              linarith
        _ ≤ 8 * (A * ((k : ℝ) + 1) ^ 2 + A * ((k : ℝ) + 1) ^ 2) := by
              nlinarith
        _ = 16 * A * ((k : ℝ) + 1) ^ 2 := by ring
    have hrpow : (1 + ‖x‖) ^ (-4 : ℝ) = ((1 + ‖x‖) ^ (4 : ℕ))⁻¹ := by
      rw [Real.rpow_neg hpos1.le]
      norm_cast
    rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    linarith
  have hc_abs_sum : Summable (fun k : ℕ => |c k|) := by
    refine Summable.of_nonneg_of_le (fun k => abs_nonneg _) (fun k => ?_) hc_sum
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith [abs_nonneg (c k)]
  have hphi_abs_le : ∀ (k : ℕ) (x : Plane), |phi k x| ≤ A := by
    intro k x
    have harg : -Real.pi * ‖x‖ ^ 2 = -((2 * Real.pi * ‖x‖ ^ 2) / 2) := by ring
    dsimp [phi]
    rw [abs_mul, abs_of_pos (Real.exp_pos _), harg]
    exact (hA_bound k (2 * Real.pi * ‖x‖ ^ 2) (by positivity)).1
  let g : Plane → ℝ := fun x => ∑' k : ℕ, c k * phi k x
  have hg_summable : ∀ x : Plane, Summable (fun k : ℕ => c k * phi k x) := by
    intro x
    refine Summable.of_norm_bounded (hc_abs_sum.mul_left A) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |c k| * |phi k x| ≤ |c k| * A := by gcongr; exact hphi_abs_le k x
      _ = A * |c k| := mul_comm _ _
  have hg_cont : Continuous g := by
    refine continuous_tsum (fun k => continuous_const.mul (hphi_cont k))
      (hc_abs_sum.mul_left A) fun k x => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |c k| * |phi k x| ≤ |c k| * A := by gcongr; exact hphi_abs_le k x
      _ = A * |c k| := mul_comm _ _
  let S : ℝ := ∑' k : ℕ, ((k : ℝ) + 1) ^ 2 * |c k|
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun k => by positivity
  have hg_decay : ∀ x : Plane, |g x| ≤ 16 * A * S * (1 + ‖x‖) ^ (-4 : ℝ) := by
    intro x
    have hterm : ∀ k : ℕ, |c k * phi k x| ≤
        16 * A * (1 + ‖x‖) ^ (-4 : ℝ) * (((k : ℝ) + 1) ^ 2 * |c k|) := by
      intro k
      rw [abs_mul]
      calc
        |c k| * |phi k x|
            ≤ |c k| * (16 * A * ((k : ℝ) + 1) ^ 2 * (1 + ‖x‖) ^ (-4 : ℝ)) := by
              gcongr
              exact hphi_decay k x
        _ = 16 * A * (1 + ‖x‖) ^ (-4 : ℝ) * (((k : ℝ) + 1) ^ 2 * |c k|) := by ring
    have hsum_bound : Summable (fun k : ℕ =>
        16 * A * (1 + ‖x‖) ^ (-4 : ℝ) * (((k : ℝ) + 1) ^ 2 * |c k|)) :=
      hc_sum.mul_left _
    calc
      |g x| = ‖∑' k : ℕ, c k * phi k x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖c k * phi k x‖ := norm_tsum_le_tsum_norm (hg_summable x).norm
      _ = ∑' k : ℕ, |c k * phi k x| := by simp only [Real.norm_eq_abs]
      _ ≤ ∑' k : ℕ, 16 * A * (1 + ‖x‖) ^ (-4 : ℝ) * (((k : ℝ) + 1) ^ 2 * |c k|) :=
            Summable.tsum_le_tsum hterm (hg_summable x).abs hsum_bound
      _ = 16 * A * (1 + ‖x‖) ^ (-4 : ℝ) * S := tsum_mul_left
      _ = 16 * A * S * (1 + ‖x‖) ^ (-4 : ℝ) := by ring
  have h4_int : Integrable (fun x : Plane => (1 + ‖x‖) ^ (-4 : ℝ)) := by
    have hdim : (Module.finrank ℝ Plane : ℝ) < (4 : ℝ) := by
      simp [Plane]
      norm_num
    exact integrable_one_add_norm hdim
  have hfourier_g : ∀ ξ : Plane,
      OMA.S_mo_454107.fourier g ξ = ((∑' k : ℕ, (-1 : ℝ) ^ k * c k * phi k ξ : ℝ) : ℂ) := by
    intro ξ
    let F : ℕ → Plane → ℂ := fun k x =>
      Real.fourierChar (-⟪x, ξ⟫) • ((c k * phi k x : ℝ) : ℂ)
    have hF_sum_pt : ∀ x : Plane,
        Real.fourierChar (-⟪x, ξ⟫) • (g x : ℂ) = ∑' k : ℕ, F k x := by
      intro x
      dsimp [g, F]
      simp only [Circle.smul_def, smul_eq_mul]
      rw [Complex.ofReal_tsum, ← tsum_mul_left]
    have hF_norm : ∀ k x, ‖F k x‖ = |c k * phi k x| := by
      intro k x
      dsimp [F]
      rw [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hF_int : ∀ k, Integrable (F k) := by
      intro k
      have hmeas : AEStronglyMeasurable (F k) volume := by
        have hcont : Continuous (F k) := by
          dsimp [F]
          have h1 : Continuous (fun x : Plane => Real.fourierChar (-⟪x, ξ⟫)) :=
            Real.continuous_fourierChar.comp
              (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg
          have h2 : Continuous (fun x : Plane => ((c k * phi k x : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp (continuous_const.mul (hphi_cont k))
          exact h1.smul h2
        exact hcont.aestronglyMeasurable
      refine (h4_int.const_mul (16 * A * (((k : ℝ) + 1) ^ 2 * |c k|))).mono' hmeas
        (Filter.Eventually.of_forall fun x => ?_)
      rw [hF_norm k x, abs_mul]
      calc
        |c k| * |phi k x|
            ≤ |c k| * (16 * A * ((k : ℝ) + 1) ^ 2 * (1 + ‖x‖) ^ (-4 : ℝ)) := by
              gcongr
              exact hphi_decay k x
        _ = 16 * A * (((k : ℝ) + 1) ^ 2 * |c k|) * (1 + ‖x‖) ^ (-4 : ℝ) := by ring
    have hF_int_sum : Summable (fun k : ℕ => ∫ x : Plane, ‖F k x‖) := by
      let I4 : ℝ := ∫ x : Plane, (1 + ‖x‖) ^ (-4 : ℝ)
      refine Summable.of_nonneg_of_le
        (fun k => integral_nonneg fun x => norm_nonneg _)
        (fun k => ?_)
        (hc_sum.mul_left (16 * A * I4))
      have hle_pt : ∀ x : Plane, ‖F k x‖ ≤
          (16 * A * (((k : ℝ) + 1) ^ 2 * |c k|)) * (1 + ‖x‖) ^ (-4 : ℝ) := by
        intro x
        rw [hF_norm k x, abs_mul]
        calc
          |c k| * |phi k x|
              ≤ |c k| * (16 * A * ((k : ℝ) + 1) ^ 2 * (1 + ‖x‖) ^ (-4 : ℝ)) := by
                gcongr
                exact hphi_decay k x
          _ = 16 * A * (((k : ℝ) + 1) ^ 2 * |c k|) * (1 + ‖x‖) ^ (-4 : ℝ) := by ring
      calc
        ∫ x : Plane, ‖F k x‖
            ≤ ∫ x : Plane, (16 * A * (((k : ℝ) + 1) ^ 2 * |c k|)) * (1 + ‖x‖) ^ (-4 : ℝ) :=
              integral_mono (hF_int k).norm (h4_int.const_mul _) hle_pt
        _ = (16 * A * (((k : ℝ) + 1) ^ 2 * |c k|)) * I4 := integral_const_mul _ _
        _ = 16 * A * I4 * (((k : ℝ) + 1) ^ 2 * |c k|) := by ring
    have hterm_int : ∀ k : ℕ, ∫ x : Plane, F k x = (((-1 : ℝ) ^ k * c k * phi k ξ : ℝ) : ℂ) := by
      intro k
      have hrew : (fun x : Plane => F k x) =
          fun x : Plane => (c k : ℂ) * (Real.fourierChar (-⟪x, ξ⟫) • (phi k x : ℂ)) := by
        ext x
        dsimp [F]
        simp only [Complex.ofReal_mul, Circle.smul_def, smul_eq_mul]
        ring
      rw [hrew, integral_const_mul]
      have hfk : ∫ x : Plane, Real.fourierChar (-⟪x, ξ⟫) • (phi k x : ℂ) =
          OMA.S_mo_454107.fourier (phi k) ξ := by
        rw [OMA.S_mo_454107.fourier, Real.fourier_eq]
      have hh1 : OMA.S_mo_454107.fourier (phi k) ξ = (((-1 : ℝ) ^ k * phi k ξ : ℝ) : ℂ) :=
        hH1 k ξ
      rw [hfk, hh1]
      rw [← Complex.ofReal_mul]
      congr 1
      ring
    unfold OMA.S_mo_454107.fourier
    rw [Real.fourier_eq]
    simp_rw [hF_sum_pt]
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_int_sum]
    simp_rw [hterm_int]
    exact (Complex.ofReal_tsum (f := fun k => (-1 : ℝ) ^ k * c k * phi k ξ)).symm
  have hfg_decay : ∀ ξ : Plane, ‖OMA.S_mo_454107.fourier g ξ‖ ≤ 16 * A * S * (1 + ‖ξ‖) ^ (-4 : ℝ) := by
    intro ξ
    rw [hfourier_g ξ, Complex.norm_real, Real.norm_eq_abs]
    have hfg_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * c k * phi k ξ) := by
      refine Summable.of_norm_bounded (hc_abs_sum.mul_left A) fun k => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc
        |c k| * |phi k ξ| ≤ |c k| * A := by gcongr; exact hphi_abs_le k ξ
        _ = A * |c k| := mul_comm _ _
    have hterm : ∀ k : ℕ, |(-1 : ℝ) ^ k * c k * phi k ξ| ≤
        16 * A * (1 + ‖ξ‖) ^ (-4 : ℝ) * (((k : ℝ) + 1) ^ 2 * |c k|) := by
      intro k
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc
        |c k| * |phi k ξ|
            ≤ |c k| * (16 * A * ((k : ℝ) + 1) ^ 2 * (1 + ‖ξ‖) ^ (-4 : ℝ)) := by
              gcongr
              exact hphi_decay k ξ
        _ = 16 * A * (1 + ‖ξ‖) ^ (-4 : ℝ) * (((k : ℝ) + 1) ^ 2 * |c k|) := by ring
    calc
      |∑' k : ℕ, (-1 : ℝ) ^ k * c k * phi k ξ|
          = ‖∑' k : ℕ, (-1 : ℝ) ^ k * c k * phi k ξ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ, ‖(-1 : ℝ) ^ k * c k * phi k ξ‖ := norm_tsum_le_tsum_norm hfg_sum.norm
      _ = ∑' k : ℕ, |(-1 : ℝ) ^ k * c k * phi k ξ| := by simp only [Real.norm_eq_abs]
      _ ≤ ∑' k : ℕ, 16 * A * (1 + ‖ξ‖) ^ (-4 : ℝ) * (((k : ℝ) + 1) ^ 2 * |c k|) :=
            Summable.tsum_le_tsum hterm hfg_sum.abs (hc_sum.mul_left _)
      _ = 16 * A * (1 + ‖ξ‖) ^ (-4 : ℝ) * S := tsum_mul_left
      _ = 16 * A * S * (1 + ‖ξ‖) ^ (-4 : ℝ) := by ring
  let lam : ℝ := Real.sqrt (2 / Real.sqrt 3)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2div_pos : 0 < 2 / Real.sqrt 3 := by positivity
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr h2div_pos
  have hlam_sq : lam ^ 2 = 2 / Real.sqrt 3 := Real.sq_sqrt h2div_pos.le
  have hlam_ge_one : 1 ≤ lam := by
    have hsq3_lt2 : Real.sqrt 3 < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h1 : 1 ≤ 2 / Real.sqrt 3 := by
      rw [le_div_iff₀ hsqrt3_pos]
      linarith
    exact Real.one_le_sqrt.mpr h1
  let f : Plane → ℝ := fun x => lam ^ 2 * g (lam • x)
  have hf_fourier : ∀ ξ : Plane, OMA.S_mo_454107.fourier f ξ = OMA.S_mo_454107.fourier g (lam⁻¹ • ξ) :=
    fun ξ => fourier_rescale g lam hlam_pos ξ
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- admissible f
    refine ⟨continuous_const.mul (hg_cont.comp (continuous_const_smul lam)),
      max 1 (lam ^ 4 * (16 * A * S)), 2, by positivity, by norm_num, fun x => ?_⟩
    have hpow_eq : (-(2 + 2 : ℝ)) = (-4 : ℝ) := by norm_num
    rw [hpow_eq]
    constructor
    · have hnorm_smul : ‖lam • x‖ = lam * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
      have h1_le : 1 + ‖x‖ ≤ 1 + ‖lam • x‖ := by
        rw [hnorm_smul]
        nlinarith [norm_nonneg x]
      have hrpow_le : (1 + ‖lam • x‖) ^ (-4 : ℝ) ≤ (1 + ‖x‖) ^ (-4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1_le (by norm_num)
      have hlam2_le : lam ^ 2 ≤ lam ^ 4 := by
        have h1 : 1 ≤ lam ^ 2 := by nlinarith
        nlinarith
      calc
        |f x| = lam ^ 2 * |g (lam • x)| := by
          dsimp [f]
          rw [abs_mul, abs_of_pos (pow_pos hlam_pos 2)]
        _ ≤ lam ^ 2 * (16 * A * S * (1 + ‖lam • x‖) ^ (-4 : ℝ)) := by
          gcongr
          exact hg_decay (lam • x)
        _ ≤ lam ^ 2 * (16 * A * S * (1 + ‖x‖) ^ (-4 : ℝ)) := by
          gcongr
        _ = (lam ^ 2 * (16 * A * S)) * (1 + ‖x‖) ^ (-4 : ℝ) := by ring
        _ ≤ (lam ^ 4 * (16 * A * S)) * (1 + ‖x‖) ^ (-4 : ℝ) := by
          gcongr
        _ ≤ max 1 (lam ^ 4 * (16 * A * S)) * (1 + ‖x‖) ^ (-4 : ℝ) := by
          gcongr
          exact le_max_right _ _
    · rw [hf_fourier x]
      have hnorm_smul : ‖lam⁻¹ • x‖ = lam⁻¹ * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
      have h1_le : (1 + ‖x‖) / lam ≤ 1 + ‖lam⁻¹ • x‖ := by
        rw [hnorm_smul, div_le_iff₀ hlam_pos]
        have hcancel : lam⁻¹ * ‖x‖ * lam = ‖x‖ := by field_simp [hlam_pos.ne']
        nlinarith
      have hrpow_le : (1 + ‖lam⁻¹ • x‖) ^ (-4 : ℝ) ≤ lam ^ 4 * (1 + ‖x‖) ^ (-4 : ℝ) := by
        have hstep := Real.rpow_le_rpow_of_nonpos (by positivity) h1_le (by norm_num : (-4 : ℝ) ≤ 0)
        have hdiv : ((1 + ‖x‖) / lam) ^ (-4 : ℝ) = lam ^ 4 * (1 + ‖x‖) ^ (-4 : ℝ) := by
          rw [Real.div_rpow (by positivity) hlam_pos.le, div_eq_mul_inv,
            Real.rpow_neg hlam_pos.le, inv_inv, mul_comm]
          norm_cast
        linarith
      calc
        ‖OMA.S_mo_454107.fourier g (lam⁻¹ • x)‖
            ≤ 16 * A * S * (1 + ‖lam⁻¹ • x‖) ^ (-4 : ℝ) := hfg_decay (lam⁻¹ • x)
        _ ≤ 16 * A * S * (lam ^ 4 * (1 + ‖x‖) ^ (-4 : ℝ)) := by
            gcongr
        _ = (lam ^ 4 * (16 * A * S)) * (1 + ‖x‖) ^ (-4 : ℝ) := by ring
        _ ≤ max 1 (lam ^ 4 * (16 * A * S)) * (1 + ‖x‖) ^ (-4 : ℝ) := by
            gcongr
            exact le_max_right _ _
  · -- radial
    intro x y hxy
    dsimp [f, g, phi]
    have hns : ‖lam • x‖ = ‖lam • y‖ := by
      simp [norm_smul, hxy]
    simp [hns]
  · -- f x ≤ 0 for 1 ≤ ‖x‖
    intro x hx
    dsimp [f]
    refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hlam_pos.le 2) ?_
    have hu : 4 * Real.pi / Real.sqrt 3 ≤ 2 * Real.pi * ‖lam • x‖ ^ 2 := by
      have hnorm : ‖lam • x‖ = lam * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hlam_pos.le]
      rw [hnorm, mul_pow, hlam_sq]
      have hx2 : (1 : ℝ) ≤ ‖x‖ ^ 2 := by nlinarith
      have h2pi : 0 ≤ 2 * Real.pi * (2 / Real.sqrt 3) := by positivity
      calc
        4 * Real.pi / Real.sqrt 3 = 2 * Real.pi * (2 / Real.sqrt 3) * 1 := by ring
        _ ≤ 2 * Real.pi * (2 / Real.sqrt 3) * ‖x‖ ^ 2 := by gcongr
        _ = 2 * Real.pi * (2 / Real.sqrt 3 * ‖x‖ ^ 2) := by ring
    have hrew : g (lam • x) = ∑' k : ℕ, c k * L k (2 * Real.pi * ‖lam • x‖ ^ 2) *
        Real.exp (-((2 * Real.pi * ‖lam • x‖ ^ 2) / 2)) := by
      dsimp [g, phi]
      congr 1 with k
      have harg : -Real.pi * ‖lam • x‖ ^ 2 = -((2 * Real.pi * ‖lam • x‖ ^ 2) / 2) := by ring
      rw [harg]
      ring
    rw [hrew]
    exact hc_le (2 * Real.pi * ‖lam • x‖ ^ 2) hu
  · -- fourier f ξ real and nonnegative
    intro ξ
    rw [hf_fourier ξ, hfourier_g (lam⁻¹ • ξ)]
    refine ⟨by simp, ?_⟩
    simp only [Complex.ofReal_re]
    have hrew : (∑' k : ℕ, (-1 : ℝ) ^ k * c k * phi k (lam⁻¹ • ξ)) =
        ∑' k : ℕ, (-1 : ℝ) ^ k * c k * L k (2 * Real.pi * ‖lam⁻¹ • ξ‖ ^ 2) *
          Real.exp (-((2 * Real.pi * ‖lam⁻¹ • ξ‖ ^ 2) / 2)) := by
      dsimp [phi]
      congr 1 with k
      have harg : -Real.pi * ‖lam⁻¹ • ξ‖ ^ 2 = -((2 * Real.pi * ‖lam⁻¹ • ξ‖ ^ 2) / 2) := by ring
      rw [harg]
      ring
    rw [hrew]
    exact hc_ge (2 * Real.pi * ‖lam⁻¹ • ξ‖ ^ 2) (by positivity)
  · -- fourier f 0 = 1
    rw [hf_fourier 0, smul_zero, hfourier_g 0]
    simp [hphi_zero, hc_fval]
  · -- f 0 = 2 / √3
    dsimp [f, g]
    simp [smul_zero, hphi_zero, hc_val, hlam_sq]

end OMA.R_mo_454107_R1
