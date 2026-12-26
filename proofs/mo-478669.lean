import OMAStatements.S_mo_478669
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.NumberTheory.ModularForms.Derivative
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.ProperlyDiscontinuous
import Mathlib.NumberTheory.Pell
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Projections of closed geodesics under the modular lambda function

We prove `OMA.S_mo_478669.main` (MathOverflow 478669): for every hyperbolic matrix `A ∈ Γ(2)`,
the projection `λ(γ_A)` of its hyperbolic geodesic axis under the modular lambda function
`λ(τ) = ϑ₂(τ)⁴ / ϑ₃(τ)⁴` lies in a proper planar real algebraic curve defined over `ℚ`, and
its punctured real algebraic closure over `ℚ` in `ℂ \ {0, 1}` equals a finite union of
projections `λ(γ_B)` of closed geodesics attached to hyperbolic matrices `B ∈ Γ(2)`.
-/

noncomputable section

namespace MO478669P1

open Complex Filter Topology UpperHalfPlane ModularForm ModularGroup MatrixGroups
  EisensteinSeries CongruenceSubgroup
open scoped BigOperators Real Manifold MatrixGroups

/-! ## Part 1A: Theta constants `ϑ₂, ϑ₃, ϑ₄` and their `S, T`, conjugation, and `q`-properties -/

def th2 (τ : ℍ) : ℂ :=
  cexp (π * Complex.I * (τ : ℂ) / 4) * jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ)

def th3 (τ : ℍ) : ℂ := jacobiTheta (τ : ℂ)

def th4 (τ : ℍ) : ℂ := jacobiTheta₂ (1 / 2 : ℂ) (τ : ℂ)

def mLambda (τ : ℍ) : ℂ := th2 τ ^ 4 / th3 τ ^ 4

def negConj (τ : ℍ) : ℍ :=
  ⟨-starRingEnd ℂ (τ : ℂ), by simpa using τ.2⟩

lemma mLambda_negConj (τ : ℍ) : mLambda (negConj τ) = starRingEnd ℂ (mLambda τ) := by
  simp only [mLambda, map_div₀, map_pow]
  congr 2
  · simp only [th2, negConj, coe_mk, map_mul, ← exp_conj]
    congr 1
    · congr 1
      simp only [map_div₀, map_mul, conj_ofReal, conj_I, map_ofNat]
      ring
    · rw [jacobiTheta₂_conj]
      have harg : starRingEnd ℂ ((τ : ℂ) / 2) = -((-starRingEnd ℂ (τ : ℂ)) / 2) := by
        simp only [map_div₀, map_ofNat]; ring
      rw [harg, jacobiTheta₂_neg_left]
  · simp only [th3, negConj, coe_mk, jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_conj,
      map_zero]

lemma th2_diff : DifferentiableOn ℂ (fun z : ℂ => cexp (π * Complex.I * z / 4) * jacobiTheta₂ (z / 2) z)
    {z : ℂ | 0 < z.im} := by
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.mul ?_ ?_
  · exact (((differentiableAt_id.const_mul (π * Complex.I)).div_const 4)).cexp
  · let hf := (hasFDerivAt_jacobiTheta₂ (z / 2) hz).differentiableAt
    let hg : DifferentiableAt ℂ (fun w : ℂ => (w / 2, w)) z :=
      (differentiableAt_id.div_const 2).prodMk differentiableAt_id
    exact DifferentiableAt.comp (f := fun w : ℂ => (w / 2, w))
      (g := Function.uncurry jacobiTheta₂) z hf hg

lemma th3_diff : DifferentiableOn ℂ jacobiTheta {z : ℂ | 0 < z.im} :=
  fun _ hz => (differentiableAt_jacobiTheta hz).differentiableWithinAt

lemma th4_diff : DifferentiableOn ℂ (fun z : ℂ => jacobiTheta₂ (1 / 2 : ℂ) z)
    {z : ℂ | 0 < z.im} :=
  fun _ hz => (differentiableAt_jacobiTheta₂_snd (1 / 2 : ℂ) hz).differentiableWithinAt

lemma th2_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) th2 := by
  intro τ
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  exact (th2_diff.differentiableAt (hopen.mem_nhds τ.2)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hopen.mem_nhds τ.2) fun z hz => by
      simp [th2, ofComplex_apply_of_im_pos hz])

lemma th3_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) th3 := by
  intro τ
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  exact (th3_diff.differentiableAt (hopen.mem_nhds τ.2)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hopen.mem_nhds τ.2) fun z hz => by
      simp [th3, ofComplex_apply_of_im_pos hz])

lemma th4_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) th4 := by
  intro τ
  rw [UpperHalfPlane.mdifferentiableAt_iff]
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const continuous_im
  exact (th4_diff.differentiableAt (hopen.mem_nhds τ.2)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hopen.mem_nhds τ.2) fun z hz => by
      simp [th4, ofComplex_apply_of_im_pos hz])

private lemma exp_pi_I_mul_even {m : ℤ} (hm : Even m) : cexp (π * Complex.I * (m : ℂ)) = 1 := by
  rcases hm with ⟨k, rfl⟩
  have h : (π : ℂ) * Complex.I * ((k + k : ℤ) : ℂ) = (k : ℂ) * (2 * π * Complex.I) := by push_cast; ring
  rw [h, exp_int_mul_two_pi_mul_I]

private lemma cpow_half_sq {w : ℂ} : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [sq, ← cpow_add _ _ hw]
    norm_num

lemma T_smul_coe (τ : ℍ) : ((ModularGroup.T • τ : ℍ) : ℂ) = (τ : ℂ) + 1 := by
  rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
  simp [add_comm]

lemma S_smul_coe (τ : ℍ) : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
  rw [UpperHalfPlane.modular_S_smul]
  simp [neg_div, one_div]

lemma th2_pow4_T (τ : ℍ) : th2 (ModularGroup.T • τ) ^ 4 = -th2 τ ^ 4 := by
  have hstep : th2 (ModularGroup.T • τ) = cexp (π * Complex.I / 4) * th2 τ := by
    simp only [th2, T_smul_coe, jacobiTheta₂]
    have hexp : π * Complex.I * ((τ : ℂ) + 1) / 4 = π * Complex.I / 4 + π * Complex.I * (τ : ℂ) / 4 := by ring
    rw [hexp, Complex.exp_add, mul_assoc]
    congr 2
    refine tsum_congr fun n => ?_
    simp only [jacobiTheta₂_term]
    have hdiff : 2 * π * Complex.I * (n : ℂ) * (((τ : ℂ) + 1) / 2) + π * Complex.I * (n : ℂ) ^ 2 * ((τ : ℂ) + 1) =
        (2 * π * Complex.I * (n : ℂ) * ((τ : ℂ) / 2) + π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) +
          π * Complex.I * ((n * (n + 1) : ℤ) : ℂ) := by push_cast; ring
    rw [hdiff, Complex.exp_add, exp_pi_I_mul_even (Int.even_mul_succ_self n), mul_one]
  rw [hstep, mul_pow, ← Complex.exp_nat_mul]
  have h4 : (4 : ℕ) * (π * Complex.I / 4) = π * Complex.I := by push_cast; ring
  rw [h4, exp_pi_mul_I, neg_one_mul]

lemma th3_T (τ : ℍ) : th3 (ModularGroup.T • τ) = th4 τ := by
  simp only [th3, th4, T_smul_coe, jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂]
  refine tsum_congr fun n => ?_
  simp only [jacobiTheta₂_term, mul_zero, zero_add]
  have hdiff : π * Complex.I * (n : ℂ) ^ 2 * ((τ : ℂ) + 1) =
      (2 * π * Complex.I * (n : ℂ) * (1 / 2 : ℂ) + π * Complex.I * (n : ℂ) ^ 2 * (τ : ℂ)) +
        π * Complex.I * ((n * (n - 1) : ℤ) : ℂ) := by push_cast; ring
  have hev : Even (n * (n - 1)) := by
    have h := Int.even_mul_succ_self (n - 1)
    have heq : (n - 1) * (n - 1 + 1) = n * (n - 1) := by ring
    rwa [heq] at h
  rw [hdiff, Complex.exp_add, exp_pi_I_mul_even hev, mul_one]

lemma th4_T (τ : ℍ) : th4 (ModularGroup.T • τ) = th3 τ := by
  have h2 : ((ModularGroup.T • (ModularGroup.T • τ) : ℍ) : ℂ) = (τ : ℂ) + 2 := by
    rw [T_smul_coe, T_smul_coe]; ring
  rw [← th3_T (ModularGroup.T • τ)]
  simp only [th3, h2, jacobiTheta_eq_jacobiTheta₂, jacobiTheta₂_add_right]

lemma th3_pow4_S (τ : ℍ) : th3 (ModularGroup.S • τ) ^ 4 = -((τ : ℂ) ^ 2) * th3 τ ^ 4 := by
  have h := jacobiTheta_S_smul τ
  change th3 (ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * th3 τ at h
  rw [h, mul_pow]
  have hsq : ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 4 = -((τ : ℂ) ^ 2) := by
    calc ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 4
        = (((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 := by ring
      _ = (-Complex.I * (τ : ℂ)) ^ 2 := by rw [cpow_half_sq]
      _ = -((τ : ℂ) ^ 2) := by rw [mul_pow]; simp
  rw [hsq]

lemma th4_pow4_S (τ : ℍ) : th4 (ModularGroup.S • τ) ^ 4 = -((τ : ℂ) ^ 2) * th2 τ ^ 4 := by
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hfe := jacobiTheta₂_functional_equation ((τ : ℂ) / 2) (τ : ℂ)
  have hdiv : (τ : ℂ) / 2 / (τ : ℂ) = 1 / 2 := by field_simp
  have hexp : -π * Complex.I * ((τ : ℂ) / 2) ^ 2 / (τ : ℂ) = -(π * Complex.I * (τ : ℂ) / 4) := by
    field_simp; ring
  rw [hdiv, hexp, ← S_smul_coe τ] at hfe
  have hne1 : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) ≠ 0 := by
    intro h0
    have : (-Complex.I * (τ : ℂ)) = 0 := by rw [← @cpow_half_sq (-Complex.I * (τ : ℂ)), h0]; norm_num
    exact mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ this
  have hth4 : th4 (ModularGroup.S • τ) = (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * th2 τ := by
    simp only [th4, th2]
    have hmul := congrArg (((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * (τ : ℂ) / 4)) * ·) hfe
    have hrhs : (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (π * Complex.I * (τ : ℂ) / 4) *
        (1 / (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * cexp (-(π * Complex.I * (τ : ℂ) / 4)) *
          jacobiTheta₂ (1 / 2) (ModularGroup.S • τ : ℍ)) =
        jacobiTheta₂ (1 / 2) (ModularGroup.S • τ : ℍ) := by
      have he : cexp (π * Complex.I * (τ : ℂ) / 4) * cexp (-(π * Complex.I * (τ : ℂ) / 4)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      calc _ = ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ) * (1 / (-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ))) *
            (cexp (π * Complex.I * (τ : ℂ) / 4) * cexp (-(π * Complex.I * (τ : ℂ) / 4))) *
            jacobiTheta₂ (1 / 2) (ModularGroup.S • τ : ℍ) := by ring
        _ = _ := by rw [mul_one_div_cancel hne1, he, one_mul, one_mul]
    rw [hrhs, mul_assoc] at hmul
    exact hmul.symm
  rw [hth4, mul_pow]
  congr 1
  calc ((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 4
      = (((-Complex.I * (τ : ℂ)) ^ (1 / 2 : ℂ)) ^ 2) ^ 2 := by ring
    _ = (-Complex.I * (τ : ℂ)) ^ 2 := by rw [cpow_half_sq]
    _ = -((τ : ℂ) ^ 2) := by rw [mul_pow]; simp

lemma th2_pow4_S (τ : ℍ) : th2 (ModularGroup.S • τ) ^ 4 = -((τ : ℂ) ^ 2) * th4 τ ^ 4 := by
  have hτ : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hSS : ModularGroup.S • (ModularGroup.S • τ) = τ := by
    apply UpperHalfPlane.ext
    rw [S_smul_coe, S_smul_coe]
    field_simp
  have h := th4_pow4_S (ModularGroup.S • τ)
  rw [hSS, S_smul_coe] at h
  have hmul := congrArg (fun z => -((τ : ℂ) ^ 2) * z) h
  have hrhs : -((τ : ℂ) ^ 2) * (-((-1 / (τ : ℂ)) ^ 2) * th2 (ModularGroup.S • τ) ^ 4) =
      th2 (ModularGroup.S • τ) ^ 4 := by field_simp
  rw [hrhs] at hmul
  exact hmul.symm

/-! ## Part 1B: Limits at `i∞`, Jacobi's four-square identity, `Δ`, `E₄`, `E₆`, and `j` -/

def qHalf (τ : ℍ) : ℂ := cexp (π * Complex.I * (τ : ℂ))

lemma norm_qHalf (τ : ℍ) : ‖qHalf τ‖ = Real.exp (-π * τ.im) := by
  simp only [qHalf, norm_exp]
  congr 1
  have h : (π : ℂ) * Complex.I * (τ : ℂ) = ((τ : ℂ) * (π : ℂ)) * Complex.I := by ring
  rw [h, mul_I_re]
  simp [mul_comm]

lemma norm_qHalf_lt_one (τ : ℍ) : ‖qHalf τ‖ < 1 := by
  rw [norm_qHalf, Real.exp_lt_one_iff]
  have : 0 < π * τ.im := mul_pos Real.pi_pos τ.2
  linarith

lemma tendsto_qHalf_atImInfty : Tendsto qHalf atImInfty (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_qHalf]
  rw [atImInfty]
  refine (Real.tendsto_exp_atBot.comp ?_).comp tendsto_comap
  exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id

-- Analytic functions G2, G3, G4 on the unit disk `{w : ℂ | ‖w‖ < 1}` giving theta constants:
def g2Series (w : ℂ) : ℂ := ∑' n : ℕ, (2 : ℂ) * w ^ (n * (n + 1))
def g3Series (w : ℂ) : ℂ := 1 + ∑' n : ℕ, (2 : ℂ) * w ^ ((n + 1) ^ 2)
def g4Series (w : ℂ) : ℂ := 1 + ∑' n : ℕ, (2 : ℂ) * ((-1 : ℂ) ^ (n + 1)) * w ^ ((n + 1) ^ 2)

lemma summable_g2 {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ => (2 : ℂ) * w ^ (n * (n + 1))) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => 2 * ‖w‖ ^ n)
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left 2) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg w) hw.le ?_) (by norm_num)
  nlinarith

lemma summable_g3 {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ => (2 : ℂ) * w ^ ((n + 1) ^ 2)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => 2 * ‖w‖ ^ n)
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left 2) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_ofNat]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg w) hw.le ?_) (by norm_num)
  nlinarith

lemma summable_g4 {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun n : ℕ => (2 : ℂ) * ((-1 : ℂ) ^ (n + 1)) * w ^ ((n + 1) ^ 2)) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => 2 * ‖w‖ ^ n)
    ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left 2) fun n => ?_
  simp only [norm_mul, norm_pow, Complex.norm_ofNat, norm_neg, norm_one, one_pow, mul_one]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (norm_nonneg w) hw.le ?_) (by norm_num)
  nlinarith

lemma jacobiTheta₂_half_tau_eq (τ : ℍ) :
    jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ) = g2Series (qHalf τ) := by
  have hsum := hasSum_jacobiTheta₂_term ((τ : ℂ) / 2) τ.2
  have hpair : ∀ n : ℕ,
      jacobiTheta₂_term (n : ℤ) ((τ : ℂ) / 2) (τ : ℂ) +
        jacobiTheta₂_term (-(n + 1 : ℤ)) ((τ : ℂ) / 2) (τ : ℂ) =
        (2 : ℂ) * qHalf τ ^ (n * (n + 1)) := by
    intro n
    have ht1 : jacobiTheta₂_term (n : ℤ) ((τ : ℂ) / 2) (τ : ℂ) = qHalf τ ^ (n * (n + 1)) := by
      simp only [jacobiTheta₂_term, qHalf, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    have ht2 : jacobiTheta₂_term (-(n + 1 : ℤ)) ((τ : ℂ) / 2) (τ : ℂ) =
        qHalf τ ^ (n * (n + 1)) := by
      simp only [jacobiTheta₂_term, qHalf, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [ht1, ht2]; ring
  have hs1 : Summable (fun n : ℕ => jacobiTheta₂_term (n : ℤ) ((τ : ℂ) / 2) (τ : ℂ)) :=
    hsum.summable.comp_injective Nat.cast_injective
  have hs2 : Summable (fun n : ℕ => jacobiTheta₂_term (-((n : ℤ) + 1)) ((τ : ℂ) / 2) (τ : ℂ)) :=
    hsum.summable.comp_injective fun a b (h : -((a : ℤ) + 1) = -((b : ℤ) + 1)) =>
      Nat.cast_injective (R := ℤ) (add_right_cancel (neg_injective h))
  have hadd : HasSum (fun n : ℕ => jacobiTheta₂_term (n : ℤ) ((τ : ℂ) / 2) (τ : ℂ) +
      jacobiTheta₂_term (-((n : ℤ) + 1)) ((τ : ℂ) / 2) (τ : ℂ))
      ((∑' n : ℕ, jacobiTheta₂_term (n : ℤ) ((τ : ℂ) / 2) (τ : ℂ)) +
       (∑' n : ℕ, jacobiTheta₂_term (-((n : ℤ) + 1)) ((τ : ℂ) / 2) (τ : ℂ))) :=
    hs1.hasSum.add hs2.hasSum
  have hts : jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ) =
      (∑' n : ℕ, jacobiTheta₂_term (n : ℤ) ((τ : ℂ) / 2) (τ : ℂ)) +
      (∑' n : ℕ, jacobiTheta₂_term (-((n : ℤ) + 1)) ((τ : ℂ) / 2) (τ : ℂ)) := by
    rw [← hsum.tsum_eq]
    exact @tsum_of_nat_of_neg_add_one ℂ _ _ _ _ (fun n : ℤ => jacobiTheta₂_term n ((τ : ℂ) / 2) (τ : ℂ)) hs1 hs2
  rw [hts, ← hadd.tsum_eq]
  refine tsum_congr fun n => ?_
  exact hpair n

lemma th2_pow4_eq_qHalf (τ : ℍ) : th2 τ ^ 4 = qHalf τ * g2Series (qHalf τ) ^ 4 := by
  simp only [th2, mul_pow, jacobiTheta₂_half_tau_eq, ← Complex.exp_nat_mul, qHalf]
  congr 2; push_cast; ring

lemma th3_eq_qHalf (τ : ℍ) : th3 τ = g3Series (qHalf τ) := by
  simp only [th3, g3Series]
  have hsum := (hasSum_nat_jacobiTheta τ.2).mul_left (2 : ℂ)
  have hval : (2 : ℂ) * ((jacobiTheta (τ : ℂ) - 1) / 2) = jacobiTheta (τ : ℂ) - 1 := by ring
  rw [hval] at hsum
  have heq : jacobiTheta (τ : ℂ) = 1 + (jacobiTheta (τ : ℂ) - 1) := by ring
  rw [heq, ← hsum.tsum_eq]
  congr 1
  refine tsum_congr fun n => ?_
  congr 1
  rw [qHalf, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma th4_eq_qHalf (τ : ℍ) : th4 τ = g4Series (qHalf τ) := by
  have hT : qHalf (ModularGroup.T • τ) = -qHalf τ := by
    simp only [qHalf, T_smul_coe]
    have : π * Complex.I * ((τ : ℂ) + 1) = π * Complex.I * (τ : ℂ) + π * Complex.I := by ring
    rw [this, Complex.exp_add, exp_pi_mul_I, mul_neg_one]
  rw [← th3_T τ, th3_eq_qHalf (ModularGroup.T • τ), hT]
  simp only [g3Series, g4Series]
  congr 1
  refine tsum_congr fun n => ?_
  have hsign : (-qHalf τ) ^ ((n + 1) ^ 2) = (-1 : ℂ) ^ (n + 1) * qHalf τ ^ ((n + 1) ^ 2) := by
    rw [neg_eq_neg_one_mul, mul_pow]
    congr 1
    have hev : Even ((n + 1) ^ 2 - (n + 1)) := by
      have hsub : (n + 1) ^ 2 - (n + 1) = n * (n + 1) := by
        have : (n + 1) ^ 2 = n * (n + 1) + (n + 1) := by ring
        omega
      rw [hsub]
      exact Nat.even_mul_succ_self n
    rcases hev with ⟨k, hk⟩
    have hadd : (n + 1) ^ 2 = (n + 1) + (k + k) := by
      have : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
      omega
    rw [hadd, pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hsign, ← mul_assoc]

lemma continuousOn_g2 : ContinuousOn g2Series (Metric.ball 0 1) := by
  rw [Metric.continuousOn_iff]
  intro w hw
  have hw1 : ‖w‖ < 1 := by simpa using hw
  set r : ℝ := (‖w‖ + 1) / 2 with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr_def]; linarith
  have hwr : ‖w‖ < r := by rw [hr_def]; linarith
  have hcont : ContinuousOn g2Series (Metric.ball 0 r) :=
    continuousOn_tsum (fun n => (continuous_const.mul (continuous_pow _)).continuousOn)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left 2) fun n z hz => by
        have hzr : ‖z‖ ≤ r := le_of_lt (by simpa using hz)
        rw [norm_mul, norm_pow, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left
          (le_trans (pow_le_pow_left₀ (norm_nonneg z) hzr _)
            (pow_le_pow_of_le_one hr0 hr1.le (by nlinarith))) (by norm_num)
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont w (by simpa using hwr) ε hε
  refine ⟨min δ (r - ‖w‖), lt_min hδ (sub_pos.mpr hwr), fun z _ hzw => hball z ?_ (lt_of_lt_of_le hzw (min_le_left _ _))⟩
  simp only [Metric.mem_ball, dist_zero_right]
  have h1 : dist z w < r - ‖w‖ := lt_of_lt_of_le hzw (min_le_right _ _)
  have h2 : ‖z‖ ≤ ‖w‖ + dist z w := by simpa [dist_eq_norm, norm_sub_rev] using norm_le_insert' z w
  linarith

lemma continuousOn_g3 : ContinuousOn g3Series (Metric.ball 0 1) := by
  refine continuousOn_const.add ?_
  rw [Metric.continuousOn_iff]
  intro w hw
  have hw1 : ‖w‖ < 1 := by simpa using hw
  set r : ℝ := (‖w‖ + 1) / 2 with hr_def
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr_def]; linarith
  have hwr : ‖w‖ < r := by rw [hr_def]; linarith
  have hcont : ContinuousOn (fun z : ℂ => ∑' n : ℕ, (2 : ℂ) * z ^ ((n + 1) ^ 2))
      (Metric.ball 0 r) :=
    continuousOn_tsum (fun n => (continuous_const.mul (continuous_pow _)).continuousOn)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left 2) fun n z hz => by
        have hzr : ‖z‖ ≤ r := le_of_lt (by simpa using hz)
        rw [norm_mul, norm_pow, Complex.norm_ofNat]
        exact mul_le_mul_of_nonneg_left
          (le_trans (pow_le_pow_left₀ (norm_nonneg z) hzr _)
            (pow_le_pow_of_le_one hr0 hr1.le (by nlinarith))) (by norm_num)
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousOn_iff.mp hcont w (by simpa using hwr) ε hε
  refine ⟨min δ (r - ‖w‖), lt_min hδ (sub_pos.mpr hwr), fun z _ hzw => hball z ?_ (lt_of_lt_of_le hzw (min_le_left _ _))⟩
  simp only [Metric.mem_ball, dist_zero_right]
  have h1 : dist z w < r - ‖w‖ := lt_of_lt_of_le hzw (min_le_right _ _)
  have h2 : ‖z‖ ≤ ‖w‖ + dist z w := by simpa [dist_eq_norm, norm_sub_rev] using norm_le_insert' z w
  linarith

lemma g2_zero : g2Series 0 = 2 := by
  simp only [g2Series]
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    have : n * (n + 1) ≠ 0 := mul_ne_zero hn (Nat.succ_ne_zero n)
    simp [zero_pow this]

lemma g3_zero : g3Series 0 = 1 := by simp [g3Series]

lemma g4_eq_g3_neg (w : ℂ) : g4Series w = g3Series (-w) := by
  simp only [g3Series, g4Series]
  congr 1
  refine tsum_congr fun n => ?_
  have hev : Even ((n + 1) ^ 2 - (n + 1)) := by
    have : (n + 1) ^ 2 - (n + 1) = n * (n + 1) := by
      have : (n + 1) ^ 2 = n * (n + 1) + (n + 1) := by ring
      omega
    rw [this]; exact Nat.even_mul_succ_self n
  rcases hev with ⟨k, hk⟩
  have hadd : (n + 1) ^ 2 = (n + 1) + 2 * k := by
    have : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
    omega
  have h1 : (-w) ^ ((n + 1) ^ 2) = (-1 : ℂ) ^ (n + 1) * w ^ ((n + 1) ^ 2) := by
    rw [neg_eq_neg_one_mul, mul_pow]
    congr 1
    rw [hadd, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [h1, ← mul_assoc]

lemma tendsto_th2_pow4 : Tendsto (fun τ : ℍ => th2 τ ^ 4) atImInfty (𝓝 0) := by
  have h1 : Tendsto (fun τ : ℍ => g2Series (qHalf τ)) atImInfty (𝓝 2) := by
    rw [← g2_zero]
    exact (continuousOn_g2.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto.comp
      tendsto_qHalf_atImInfty
  have h2 := tendsto_qHalf_atImInfty.mul (h1.pow 4)
  simpa [← th2_pow4_eq_qHalf] using h2

lemma tendsto_th2_pow4_div_qHalf :
    Tendsto (fun τ : ℍ => th2 τ ^ 4 / qHalf τ) atImInfty (𝓝 16) := by
  have h1 : Tendsto (fun τ : ℍ => g2Series (qHalf τ) ^ 4) atImInfty (𝓝 ((2 : ℂ) ^ 4)) := by
    rw [← g2_zero]
    exact ((continuousOn_g2.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto.comp
      tendsto_qHalf_atImInfty).pow 4
  have heq : (fun τ : ℍ => th2 τ ^ 4 / qHalf τ) = fun τ : ℍ => g2Series (qHalf τ) ^ 4 := by
    ext τ
    rw [th2_pow4_eq_qHalf, mul_div_cancel_left₀ _ (by simp [qHalf, Complex.exp_ne_zero])]
  rw [heq]
  norm_num at h1
  exact h1

lemma tendsto_th3 : Tendsto th3 atImInfty (𝓝 1) := by
  have h1 : Tendsto (fun τ : ℍ => g3Series (qHalf τ)) atImInfty (𝓝 1) := by
    rw [← g3_zero]
    exact (continuousOn_g3.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto.comp
      tendsto_qHalf_atImInfty
  simpa [← th3_eq_qHalf] using h1

lemma tendsto_th4 : Tendsto th4 atImInfty (𝓝 1) := by
  have h1 : Tendsto (fun τ : ℍ => g3Series (-qHalf τ)) atImInfty (𝓝 1) := by
    have hz : (1 : ℂ) = g3Series 0 := g3_zero.symm
    rw [hz]
    exact (continuousOn_g3.continuousAt (Metric.ball_mem_nhds 0 one_pos)).tendsto.comp
      (by simpa using tendsto_qHalf_atImInfty.neg)
  refine h1.congr fun τ => ?_
  rw [th4_eq_qHalf, g4_eq_g3_neg _]

-- Helper to construct a level-1 ModularForm from S, T invariance and limit at infinity!
private lemma denom_T_eq (τ : ℍ) : UpperHalfPlane.denom ModularGroup.T τ = 1 := by
  change (((ModularGroup.T.1 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) +
    (((ModularGroup.T.1 1 1 : ℤ) : ℝ) : ℂ) = 1
  simp [ModularGroup.T]

private lemma denom_S_eq (τ : ℍ) : UpperHalfPlane.denom ModularGroup.S τ = (τ : ℂ) := by
  change (((ModularGroup.S.1 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) +
    (((ModularGroup.S.1 1 1 : ℤ) : ℝ) : ℂ) = (τ : ℂ)
  simp [ModularGroup.S]

def mkLevelOneModForm (k : ℤ) (f : ℍ → ℂ) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hT : ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ)
    (hS : ∀ τ : ℍ, f (ModularGroup.S • τ) = ((τ : ℂ) ^ k) * f τ)
    (c : ℂ) (hlim : Tendsto f atImInfty (𝓝 c)) : ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ, rfl⟩
    refine SlashInvariantForm.slash_action_generators_SL2Z ?_ ?_ γ
    · ext τ
      rw [SL_slash_apply, denom_S_eq τ, hS τ, mul_comm, ← mul_assoc, ← zpow_add₀ (ne_zero τ),
        neg_add_cancel, zpow_zero, one_mul]
    · ext τ
      rw [SL_slash_apply, denom_T_eq τ, one_zpow, mul_one, hT τ]
  holo' := hf
  bdd_at_cusps' := by
    intro p hp
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hp
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hp]
    intro γ _
    have hslash : f ∣[k] γ = f := by
      refine SlashInvariantForm.slash_action_generators_SL2Z ?_ ?_ γ
      · ext τ
        rw [SL_slash_apply, denom_S_eq τ, hS τ, mul_comm, ← mul_assoc, ← zpow_add₀ (ne_zero τ), neg_add_cancel, zpow_zero, one_mul]
      · ext τ
        rw [SL_slash_apply, denom_T_eq τ, one_zpow, mul_one, hT τ]
    rw [hslash]
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    have hev := Metric.tendsto_nhds.mp hlim 1 one_pos
    rw [UpperHalfPlane.atImInfty, Filter.eventually_comap] at hev
    rcases Filter.eventually_atTop.mp hev with ⟨A, hA⟩
    refine ⟨‖c‖ + 1, A, fun z hz => ?_⟩
    have hlt : dist (f z) c < 1 := hA z.im hz z rfl
    have hle : ‖f z‖ ≤ ‖c‖ + dist (f z) c := by
      simpa [dist_eq_norm, norm_sub_rev] using norm_le_insert' (f z) c
    linarith

def mkLevelOneCuspForm (k : ℤ) (f : ℍ → ℂ) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hT : ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ)
    (hS : ∀ τ : ℍ, f (ModularGroup.S • τ) = ((τ : ℂ) ^ k) * f τ)
    (hlim : Tendsto f atImInfty (𝓝 0)) : CuspForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := (mkLevelOneModForm k f hf hT hS 0 hlim).slash_action_eq'
  holo' := hf
  zero_at_cusps' := by
    intro p hp
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hp
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hp]
    intro γ _
    have hslash : f ∣[k] γ = f := by
      have := (mkLevelOneModForm k f hf hT hS 0 hlim).slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩
      exact this
    rw [hslash]
    exact hlim

lemma levelOne_eq_of_rank_one {k : ℤ} (hrank : Module.rank ℂ (ModularForm 𝒮ℒ k) = 1)
    (f g : ModularForm 𝒮ℒ k) {c : ℂ} (hc : c ≠ 0)
    (hf : Tendsto (⇑f) atImInfty (𝓝 c)) (hg : Tendsto (⇑g) atImInfty (𝓝 c)) : f = g := by
  have hg0 : g ≠ 0 := by
    intro h0
    have : Tendsto (⇑g) atImInfty (𝓝 0) := by rw [h0]; exact tendsto_const_nhds
    exact hc (tendsto_nhds_unique hg this)
  have hfin : Module.finrank ℂ (ModularForm 𝒮ℒ k) = 1 := Module.finrank_eq_of_rank_eq hrank
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' g hg0).mp hfin f
  have hlim : Tendsto (⇑(a • g)) atImInfty (𝓝 (a * c)) := hg.const_mul a
  rw [ha] at hlim
  have hac : a * c = c := tendsto_nhds_unique hlim hf
  have ha1 : a = 1 := mul_right_cancel₀ hc (by simpa using hac)
  rw [← ha, ha1, one_smul]

/-- Jacobi's identity `ϑ₃(τ)⁴ = ϑ₂(τ)⁴ + ϑ₄(τ)⁴`. -/
theorem jacobi_quartic (τ : ℍ) : th3 τ ^ 4 = th2 τ ^ 4 + th4 τ ^ 4 := by
  let F := mkLevelOneCuspForm 4 (fun z => (th3 z ^ 4 - th2 z ^ 4 - th4 z ^ 4) ^ 2)
    ((((th3_mdiff.pow 4).sub (th2_mdiff.pow 4)).sub (th4_mdiff.pow 4)).pow 2)
    (fun z => by rw [th3_T, th4_T, th2_pow4_T]; ring)
    (fun z => by rw [th3_pow4_S, th2_pow4_S, th4_pow4_S]; norm_cast; ring)
    (by
      have h := (((tendsto_th3.pow 4).sub tendsto_th2_pow4).sub (tendsto_th4.pow 4)).pow 2
      simpa using h)
  have hsub : Subsingleton (CuspForm 𝒮ℒ 4) :=
    Module.subsingleton_of_rank_zero (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))
  have hF0 : F = 0 := Subsingleton.elim F 0
  have hz : (th3 τ ^ 4 - th2 τ ^ 4 - th4 τ ^ 4) ^ 2 = 0 := congrArg (fun G : CuspForm 𝒮ℒ 4 => G τ) hF0
  linear_combination sq_eq_zero_iff.mp hz

/-- Jacobi's product identity `ϑ₂(τ)⁸ ϑ₃(τ)⁸ ϑ₄(τ)⁸ = 256 Δ(τ)`. -/
theorem theta_pow8_eq_discriminant (τ : ℍ) :
    th2 τ ^ 8 * th3 τ ^ 8 * th4 τ ^ 8 = 256 * ModularForm.discriminant τ := by
  let F := mkLevelOneCuspForm 12 (fun z => th2 z ^ 8 * th3 z ^ 8 * th4 z ^ 8)
    (((th2_mdiff.pow 8).mul (th3_mdiff.pow 8)).mul (th4_mdiff.pow 8))
    (fun z => by
      have h2 : th2 (ModularGroup.T • z) ^ 8 = th2 z ^ 8 := by
        calc th2 (ModularGroup.T • z) ^ 8 = (th2 (ModularGroup.T • z) ^ 4) ^ 2 := by ring
          _ = (-th2 z ^ 4) ^ 2 := by rw [th2_pow4_T]
          _ = th2 z ^ 8 := by ring
      rw [h2, th3_T, th4_T]; ring)
    (fun z => by
      have h2 : th2 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * th4 z ^ 8 := by
        calc _ = (th2 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
          _ = _ := by rw [th2_pow4_S]; ring
      have h3 : th3 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * th3 z ^ 8 := by
        calc _ = (th3 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
          _ = _ := by rw [th3_pow4_S]; ring
      have h4 : th4 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * th2 z ^ 8 := by
        calc _ = (th4 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
          _ = _ := by rw [th4_pow4_S]; ring
      rw [h2, h3, h4]; norm_cast; ring)
    (by
      have h2 : Tendsto (fun z : ℍ => th2 z ^ 8) atImInfty (𝓝 0) := by
        simpa [show ∀ z : ℍ, th2 z ^ 8 = (th2 z ^ 4) ^ 2 from fun _ => by ring] using
          tendsto_th2_pow4.pow 2
      simpa using (h2.mul (tendsto_th3.pow 8)).mul (tendsto_th4.pow 8))
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve F
  have hF_lim : Tendsto (fun z : ℍ => F z / cexp (2 * π * Complex.I * (z : ℂ))) atImInfty (𝓝 256) := by
    have heq : (fun z : ℍ => F z / cexp (2 * π * Complex.I * (z : ℂ))) =
        fun z : ℍ => (th2 z ^ 4 / qHalf z) ^ 2 * th3 z ^ 8 * th4 z ^ 8 := by
      ext z
      change th2 z ^ 8 * th3 z ^ 8 * th4 z ^ 8 / cexp (2 * π * Complex.I * (z : ℂ)) = _
      have hq2 : cexp (2 * π * Complex.I * (z : ℂ)) = qHalf z ^ 2 := by
        simp only [qHalf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hq2]; field_simp
    rw [heq]
    have h := ((tendsto_th2_pow4_div_qHalf.pow 2).mul (tendsto_th3.pow 8)).mul (tendsto_th4.pow 8)
    norm_num at h; exact h
  have hD_lim : Tendsto (fun z : ℍ => ModularForm.discriminant z / cexp (2 * π * Complex.I * (z : ℂ)))
      atImInfty (𝓝 1) := by
    have hprod := tendsto_atImInfty_tprod_one_sub_eta_q_pow
    refine hprod.congr fun z => ?_
    have hne : cexp (2 * π * Complex.I * (z : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    symm
    rw [div_eq_iff hne, mul_comm]
    have hqp : Function.Periodic.qParam 1 (z : ℂ) = cexp (2 * π * Complex.I * (z : ℂ)) := by
      simp [Function.Periodic.qParam]
    simpa [hqp] using discriminant_eq_q_prod z
  have hc_lim : Tendsto (fun z : ℍ => F z / cexp (2 * π * Complex.I * (z : ℂ))) atImInfty (𝓝 c) := by
    have := hD_lim.const_mul c
    simp only [mul_one] at this
    refine this.congr fun z => ?_
    have hcz : c * ModularForm.discriminant z = F z :=
      congrArg (fun G : CuspForm 𝒮ℒ 12 => G z) hc
    rw [← hcz, mul_div_assoc]
  have hc256 : c = 256 := tendsto_nhds_unique hc_lim hF_lim
  have hcz : c * ModularForm.discriminant τ = F τ :=
    congrArg (fun G : CuspForm 𝒮ℒ 12 => G τ) hc
  rw [hc256] at hcz
  exact hcz.symm

lemma th2_ne_zero (τ : ℍ) : th2 τ ≠ 0 := by
  intro h
  have hd := theta_pow8_eq_discriminant τ
  simp [h, discriminant_ne_zero τ] at hd

lemma th3_ne_zero (τ : ℍ) : th3 τ ≠ 0 := by
  intro h
  have hd := theta_pow8_eq_discriminant τ
  simp [h, discriminant_ne_zero τ] at hd

lemma th4_ne_zero (τ : ℍ) : th4 τ ≠ 0 := by
  intro h
  have hd := theta_pow8_eq_discriminant τ
  simp [h, discriminant_ne_zero τ] at hd

lemma mLambda_ne_zero (τ : ℍ) : mLambda τ ≠ 0 :=
  div_ne_zero (pow_ne_zero 4 (th2_ne_zero τ)) (pow_ne_zero 4 (th3_ne_zero τ))

lemma one_sub_mLambda (τ : ℍ) : 1 - mLambda τ = th4 τ ^ 4 / th3 τ ^ 4 := by
  have h3 : th3 τ ^ 4 ≠ 0 := pow_ne_zero 4 (th3_ne_zero τ)
  simp only [mLambda]
  rw [one_sub_div h3, jacobi_quartic τ]
  ring

lemma mLambda_ne_one (τ : ℍ) : mLambda τ ≠ 1 := by
  intro h
  have h1 : 1 - mLambda τ = 0 := sub_eq_zero.mpr h.symm
  rw [one_sub_mLambda] at h1
  exact div_ne_zero (pow_ne_zero 4 (th4_ne_zero τ)) (pow_ne_zero 4 (th3_ne_zero τ)) h1

lemma mLambda_S (τ : ℍ) : mLambda (ModularGroup.S • τ) = 1 - mLambda τ := by
  rw [one_sub_mLambda]
  simp only [mLambda, th2_pow4_S, th3_pow4_S]
  have hτ : -((τ : ℂ) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (ne_zero τ))
  exact mul_div_mul_left _ _ hτ

lemma mLambda_T (τ : ℍ) : mLambda (ModularGroup.T • τ) = mLambda τ / (mLambda τ - 1) := by
  have h1 : mLambda τ - 1 = -(th4 τ ^ 4 / th3 τ ^ 4) := by
    rw [← one_sub_mLambda]; ring
  rw [h1]
  simp only [mLambda, th2_pow4_T, th3_T]
  have h3 : th3 τ ≠ 0 := th3_ne_zero τ
  have h4 : th4 τ ≠ 0 := th4_ne_zero τ
  field_simp

def jRat (w : ℂ) : ℂ := 256 * (1 - w + w ^ 2) ^ 3 / (w ^ 2 * (1 - w) ^ 2)

def jInv (τ : ℍ) : ℂ := E₄ τ ^ 3 / ModularForm.discriminant τ

lemma tendsto_E₄_atImInfty : Tendsto (⇑E₄) atImInfty (𝓝 1) := by
  have hana := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
  have hc0 : cuspFunction 1 (⇑E₄) 0 = 1 := by
    have hE := E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
    rwa [qExpansion_coeff_zero one_pos hana hper,
      ← cuspFunction_apply_zero one_pos hana hper] at hE
  have hlim : Tendsto (fun τ : ℍ => cuspFunction 1 (⇑E₄)
      (Function.Periodic.qParam 1 (τ : ℂ))) atImInfty (𝓝 1) := by
    rw [← hc0]
    exact hana.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  exact hlim.congr fun τ =>
    SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero

theorem theta_eq_E₄ (τ : ℍ) :
    (1 / 2 : ℂ) * (th2 τ ^ 8 + th3 τ ^ 8 + th4 τ ^ 8) = E₄ τ := by
  let F := mkLevelOneModForm 4 (fun z => (1 / 2 : ℂ) * (th2 z ^ 8 + th3 z ^ 8 + th4 z ^ 8))
    (mdifferentiable_const.mul (((th2_mdiff.pow 8).add (th3_mdiff.pow 8)).add (th4_mdiff.pow 8)))
    (fun z => by
      have h2 : th2 (ModularGroup.T • z) ^ 8 = th2 z ^ 8 := by
        calc _ = (th2 (ModularGroup.T • z) ^ 4) ^ 2 := by ring
          _ = _ := by rw [th2_pow4_T]; ring
      rw [h2, th3_T, th4_T]; ring)
    (fun z => by
      have h2 : th2 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * th4 z ^ 8 := by
        calc _ = (th2 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
          _ = _ := by rw [th2_pow4_S]; ring
      have h3 : th3 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * th3 z ^ 8 := by
        calc _ = (th3 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
          _ = _ := by rw [th3_pow4_S]; ring
      have h4 : th4 (ModularGroup.S • z) ^ 8 = (z : ℂ) ^ 4 * th2 z ^ 8 := by
        calc _ = (th4 (ModularGroup.S • z) ^ 4) ^ 2 := by ring
          _ = _ := by rw [th4_pow4_S]; ring
      rw [h2, h3, h4]; norm_cast; ring)
    1
    (by
      have h2 : Tendsto (fun z : ℍ => th2 z ^ 8) atImInfty (𝓝 0) := by
        simpa [show ∀ z : ℍ, th2 z ^ 8 = (th2 z ^ 4) ^ 2 from fun _ => by ring] using
          tendsto_th2_pow4.pow 2
      have h := (((h2.add (tendsto_th3.pow 8)).add (tendsto_th4.pow 8))).const_mul (1 / 2 : ℂ)
      simpa only [one_pow, zero_add, show (1 / 2 : ℂ) * (1 + 1) = 1 by norm_num] using h)
  have hE4 : Tendsto (⇑E₄) atImInfty (𝓝 1) := tendsto_E₄_atImInfty
  have hF : Tendsto (⇑F) atImInfty (𝓝 1) := by
    have h2 : Tendsto (fun z : ℍ => th2 z ^ 8) atImInfty (𝓝 0) := by
      simpa [show ∀ z : ℍ, th2 z ^ 8 = (th2 z ^ 4) ^ 2 from fun _ => by ring] using
        tendsto_th2_pow4.pow 2
    have h := (((h2.add (tendsto_th3.pow 8)).add (tendsto_th4.pow 8))).const_mul (1 / 2 : ℂ)
    have hv : (1 / 2 : ℂ) * (0 + 1 ^ 8 + 1 ^ 8) = 1 := by norm_num
    rw [hv] at h; exact h
  exact congrArg (fun G : ModularForm 𝒮ℒ 4 => G τ)
    (levelOne_eq_of_rank_one levelOne_weight_four_rank_one F E₄ one_ne_zero hF hE4)

theorem jRat_mLambda (τ : ℍ) : jRat (mLambda τ) = jInv τ := by
  have h3 : th3 τ ≠ 0 := th3_ne_zero τ
  have hd : ModularForm.discriminant τ ≠ 0 := discriminant_ne_zero τ
  have h256 : 256 * ModularForm.discriminant τ = th2 τ ^ 8 * th3 τ ^ 8 * th4 τ ^ 8 :=
    (theta_pow8_eq_discriminant τ).symm
  have hE4 : E₄ τ = th3 τ ^ 8 - th2 τ ^ 4 * th3 τ ^ 4 + th2 τ ^ 8 := by
    rw [← theta_eq_E₄ τ]
    have h4 : th4 τ ^ 4 = th3 τ ^ 4 - th2 τ ^ 4 := eq_sub_of_add_eq' (jacobi_quartic τ).symm
    have h48 : th4 τ ^ 8 = (th3 τ ^ 4 - th2 τ ^ 4) ^ 2 := by rw [← h4]; ring
    rw [h48]; ring
  simp only [jRat, jInv]
  have h1m : 1 - mLambda τ = th4 τ ^ 4 / th3 τ ^ 4 := one_sub_mLambda τ
  have hnum : 1 - mLambda τ + mLambda τ ^ 2 = E₄ τ / th3 τ ^ 8 := by
    rw [hE4]; simp only [mLambda]; field_simp
  have hden : mLambda τ ^ 2 * (1 - mLambda τ) ^ 2 =
      256 * ModularForm.discriminant τ / th3 τ ^ 24 := by
    rw [h1m, h256]; simp only [mLambda]; field_simp
  rw [hnum, hden]
  field_simp

lemma modform_T_eq {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [SlashInvariantFormClass F 𝒮ℒ k]
    (f : F) (τ : ℍ) : f (ModularGroup.T • τ) = f τ := by
  have h := congrFun (SlashInvariantFormClass.slash_action_eq f
    (ModularGroup.T : GL (Fin 2) ℝ) ⟨ModularGroup.T, rfl⟩) τ
  change (⇑f ∣[k] ModularGroup.T) τ = f τ at h
  rw [SL_slash_apply, denom_T_eq τ, one_zpow, mul_one] at h
  exact h

lemma modform_S_eq {F : Type*} [FunLike F ℍ ℂ] {k : ℕ} [SlashInvariantFormClass F 𝒮ℒ (k : ℤ)]
    (f : F) (τ : ℍ) : f (ModularGroup.S • τ) = (τ : ℂ) ^ k * f τ := by
  have h := congrFun (SlashInvariantFormClass.slash_action_eq f
    (ModularGroup.S : GL (Fin 2) ℝ) ⟨ModularGroup.S, rfl⟩) τ
  change (⇑f ∣[(k : ℤ)] ModularGroup.S) τ = f τ at h
  rw [SL_slash_apply, denom_S_eq τ, zpow_neg, zpow_natCast] at h
  rw [mul_comm]
  exact ((eq_mul_inv_iff_mul_eq₀ (pow_ne_zero k (ne_zero τ))).mp h.symm).symm

theorem jInv_surjective (c : ℂ) : ∃ τ : ℍ, jInv τ = c := by
  by_contra hno
  have hne : ∀ τ : ℍ, E₄ τ ^ 3 - c * ModularForm.discriminant τ ≠ 0 := by
    intro τ h0
    apply hno
    refine ⟨τ, ?_⟩
    simp only [jInv]
    rw [div_eq_iff (discriminant_ne_zero τ)]
    linear_combination h0
  have hE4 : Tendsto (⇑E₄) atImInfty (𝓝 1) := tendsto_E₄_atImInfty
  have hD : Tendsto ModularForm.discriminant atImInfty (𝓝 0) := discriminant_isZeroAtImInfty
  have hlim_den : Tendsto (fun τ : ℍ => E₄ τ ^ 3 - c * ModularForm.discriminant τ)
      atImInfty (𝓝 1) := by
    simpa using (hE4.pow 3).sub (hD.const_mul c)
  let G : ModularForm 𝒮ℒ 0 := mkLevelOneModForm 0
    (fun τ => ModularForm.discriminant τ / (E₄ τ ^ 3 - c * ModularForm.discriminant τ))
    (CuspForm.discriminant.holo'.div
      ((E₄.holo'.pow 3).sub (mdifferentiable_const.mul CuspForm.discriminant.holo')) hne)
    (fun τ => by
      have hET : E₄ (ModularGroup.T • τ) = E₄ τ := modform_T_eq E₄ τ
      have hDT : ModularForm.discriminant (ModularGroup.T • τ) = ModularForm.discriminant τ :=
        modform_T_eq CuspForm.discriminant τ
      rw [hET, hDT])
    (fun τ => by
      have hτ : (τ : ℂ) ≠ 0 := ne_zero τ
      have hES : E₄ (ModularGroup.S • τ) = (τ : ℂ) ^ 4 * E₄ τ := modform_S_eq (k := 4) E₄ τ
      have hDS : ModularForm.discriminant (ModularGroup.S • τ) =
          (τ : ℂ) ^ 12 * ModularForm.discriminant τ :=
        modform_S_eq (k := 12) CuspForm.discriminant τ
      rw [zpow_zero, one_mul, hES, hDS]
      have h12 : ((τ : ℂ) ^ 4) ^ 3 = (τ : ℂ) ^ 12 := by ring
      rw [mul_pow, h12, show (τ : ℂ) ^ 12 * E₄ τ ^ 3 - c * ((τ : ℂ) ^ 12 *
        ModularForm.discriminant τ) = (τ : ℂ) ^ 12 *
        (E₄ τ ^ 3 - c * ModularForm.discriminant τ) by ring]
      exact mul_div_mul_left _ _ (pow_ne_zero 12 hτ))
    0 (by have h := Filter.Tendsto.div hD hlim_den one_ne_zero; rw [zero_div] at h; exact h)
  obtain ⟨k, hk⟩ := ModularFormClass.levelOne_weight_zero_const G
  have hk0 : k = 0 := by
    have h1 : Tendsto (⇑G) atImInfty (𝓝 0) := by
      have h := Filter.Tendsto.div hD hlim_den one_ne_zero; rw [zero_div] at h; exact h
    have h2 : Tendsto (⇑G) atImInfty (𝓝 k) := by rw [hk]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h2 h1
  have hGi : G UpperHalfPlane.I = 0 := by rw [hk, hk0]; rfl
  change ModularForm.discriminant UpperHalfPlane.I / _ = 0 at hGi
  exact div_ne_zero (discriminant_ne_zero UpperHalfPlane.I) (hne UpperHalfPlane.I) hGi

theorem mLambda_surjective {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    ∃ τ : ℍ, mLambda τ = w := by
  obtain ⟨τ, hτ⟩ := jInv_surjective (jRat w)
  rw [← jRat_mLambda τ] at hτ
  set u := mLambda τ
  have hu0 : u ≠ 0 := mLambda_ne_zero τ
  have hu1 : u ≠ 1 := mLambda_ne_one τ
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have h1u : 1 - u ≠ 0 := sub_ne_zero.mpr hu1.symm
  simp only [jRat] at hτ
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hu0) (pow_ne_zero 2 h1u))
    (mul_ne_zero (pow_ne_zero 2 hw0) (pow_ne_zero 2 h1w))] at hτ
  have hfac : (u - w) * (1 - u - w) * (1 - u * w) * (1 - (1 - u) * w) *
      (u - (u - 1) * w) * ((u - 1) - u * w) = 0 := by
    have : 256 * ((u - w) * (1 - u - w) * (1 - u * w) * (1 - (1 - u) * w) *
        (u - (u - 1) * w) * ((u - 1) - u * w)) = 0 := by
      linear_combination hτ
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  simp only [mul_eq_zero] at hfac
  rcases hfac with (((((h | h) | h) | h) | h) | h)
  · exact ⟨τ, sub_eq_zero.mp h⟩
  · exact ⟨ModularGroup.S • τ, by rw [mLambda_S]; exact sub_eq_zero.mp h⟩
  · refine ⟨ModularGroup.S • (ModularGroup.T • (ModularGroup.S • τ)), ?_⟩
    rw [mLambda_S, mLambda_T, mLambda_S]
    change 1 - (1 - u) / (1 - u - 1) = w
    have hu' : 1 - u - 1 = -u := by ring
    rw [hu']; field_simp; linear_combination h
  · refine ⟨ModularGroup.S • (ModularGroup.T • τ), ?_⟩
    rw [mLambda_S, mLambda_T]
    change 1 - u / (u - 1) = w
    have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
    field_simp
    linear_combination -h
  · refine ⟨ModularGroup.T • τ, ?_⟩
    rw [mLambda_T]
    change u / (u - 1) = w
    rw [div_eq_iff (sub_ne_zero.mpr hu1)]
    linear_combination h
  · refine ⟨ModularGroup.T • (ModularGroup.S • τ), ?_⟩
    rw [mLambda_T, mLambda_S]
    change (1 - u) / (1 - u - 1) = w
    have hu' : 1 - u - 1 = -u := by ring
    rw [hu']; field_simp; linear_combination h

end MO478669P1

noncomputable section

namespace MO478669P1B

open Complex UpperHalfPlane ModularForm EisensteinSeries SlashInvariantForm Derivative
open CongruenceSubgroup ModularGroup Filter Asymptotics
open scoped BigOperators Real Topology Manifold MatrixGroups ModularForm Pointwise

/-! ## Part 1B.1: `jInv` injectivity up to `SL(2, ℤ)` -/

def jInv (τ : ℍ) : ℂ := E₄ τ ^ 3 / ModularForm.discriminant τ

def jRat (w : ℂ) : ℂ := 256 * (1 - w + w ^ 2) ^ 3 / (w ^ 2 * (1 - w) ^ 2)

private lemma denom_T_eq (τ : ℍ) : UpperHalfPlane.denom ModularGroup.T τ = 1 := by
  change (((ModularGroup.T.1 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) +
    (((ModularGroup.T.1 1 1 : ℤ) : ℝ) : ℂ) = 1
  simp [ModularGroup.T]

private lemma denom_S_eq (τ : ℍ) : UpperHalfPlane.denom ModularGroup.S τ = (τ : ℂ) := by
  change (((ModularGroup.S.1 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) +
    (((ModularGroup.S.1 1 1 : ℤ) : ℝ) : ℂ) = (τ : ℂ)
  simp [ModularGroup.S]

lemma modform_T_eq {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [SlashInvariantFormClass F 𝒮ℒ k]
    (f : F) (τ : ℍ) : f (ModularGroup.T • τ) = f τ := by
  have h := congrFun (SlashInvariantFormClass.slash_action_eq f
    (ModularGroup.T : GL (Fin 2) ℝ) ⟨ModularGroup.T, rfl⟩) τ
  change (⇑f ∣[k] ModularGroup.T) τ = f τ at h
  rw [SL_slash_apply, denom_T_eq τ, one_zpow, mul_one] at h
  exact h

lemma modform_S_eq {F : Type*} [FunLike F ℍ ℂ] {k : ℕ} [SlashInvariantFormClass F 𝒮ℒ (k : ℤ)]
    (f : F) (τ : ℍ) : f (ModularGroup.S • τ) = (τ : ℂ) ^ k * f τ := by
  have h := congrFun (SlashInvariantFormClass.slash_action_eq f
    (ModularGroup.S : GL (Fin 2) ℝ) ⟨ModularGroup.S, rfl⟩) τ
  change (⇑f ∣[(k : ℤ)] ModularGroup.S) τ = f τ at h
  rw [SL_slash_apply, denom_S_eq τ, zpow_neg, zpow_natCast] at h
  rw [mul_comm]
  exact ((eq_mul_inv_iff_mul_eq₀ (pow_ne_zero k (ne_zero τ))).mp h.symm).symm

lemma eventually_atImInfty_iff {P : ℍ → Prop} :
    (∀ᶠ τ in atImInfty, P τ) ↔ ∃ A : ℝ, ∀ τ : ℍ, A ≤ τ.im → P τ := by
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop]
  exact ⟨fun ⟨A, hA⟩ => ⟨A, fun τ hτ => hA τ.im hτ τ rfl⟩,
    fun ⟨A, hA⟩ => ⟨A, fun _ hb τ hτ => hA τ (hτ ▸ hb)⟩⟩

def mkLevelOneModForm' (k : ℤ) (f : ℍ → ℂ) (hf : MDiff f)
    (hT : ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ)
    (hS : ∀ τ : ℍ, f (ModularGroup.S • τ) = (τ : ℂ) ^ k * f τ)
    (c : ℂ) (hlim : Tendsto f atImInfty (𝓝 c)) : ModularForm 𝒮ℒ k where
  toFun := f
  slash_action_eq' := by
    have hT' : f ∣[k] ModularGroup.T = f := by
      ext τ; rw [SL_slash_apply, hT, denom_T_eq τ, one_zpow, mul_one]
    have hS' : f ∣[k] ModularGroup.S = f := by
      ext τ; rw [SL_slash_apply, denom_S_eq τ, hS, mul_comm, ← mul_assoc,
        ← zpow_add₀ (ne_zero τ), neg_add_cancel, zpow_zero, one_mul]
    rintro _ ⟨γ, rfl⟩
    exact SlashInvariantForm.slash_action_generators_SL2Z hS' hT' γ
  holo' := hf
  bdd_at_cusps' := by
    have hT' : f ∣[k] ModularGroup.T = f := by
      ext τ; rw [SL_slash_apply, hT, denom_T_eq τ, one_zpow, mul_one]
    have hS' : f ∣[k] ModularGroup.S = f := by
      ext τ; rw [SL_slash_apply, denom_S_eq τ, hS, mul_comm, ← mul_assoc,
        ← zpow_add₀ (ne_zero τ), neg_add_cancel, zpow_zero, one_mul]
    intro p hp
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hp
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hp]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z hS' hT' γ,
      UpperHalfPlane.isBoundedAtImInfty_iff]
    obtain ⟨A, hA⟩ := eventually_atImInfty_iff.mp
      (hlim.eventually (Metric.ball_mem_nhds c zero_lt_one))
    refine ⟨‖c‖ + 1, A, fun τ hτ => ?_⟩
    have hd : dist (f τ) c < 1 := hA τ hτ
    rw [dist_eq_norm] at hd
    linarith [norm_sub_norm_le (f τ) c]

lemma levelOne_eq_of_rank_one' {k : ℤ} (hrank : Module.rank ℂ (ModularForm 𝒮ℒ k) = 1)
    (F G : ModularForm 𝒮ℒ k) {c : ℂ} (hc : c ≠ 0)
    (hF : Tendsto (⇑F) atImInfty (𝓝 c)) (hG : Tendsto (⇑G) atImInfty (𝓝 c)) : F = G := by
  have hG0 : G ≠ 0 := by
    intro h0
    have : Tendsto (⇑G) atImInfty (𝓝 0) := by rw [h0]; exact tendsto_const_nhds
    exact hc (tendsto_nhds_unique hG this)
  have hfin : Module.finrank ℂ (ModularForm 𝒮ℒ k) = 1 := Module.finrank_eq_of_rank_eq hrank
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' G hG0).mp hfin F
  have haG : Tendsto (⇑(a • G)) atImInfty (𝓝 (a * c)) := hG.const_mul a
  rw [ha] at haG
  have hac : a * c = c := tendsto_nhds_unique haG hF
  have ha1 : a = 1 := mul_right_cancel₀ hc (hac.trans (one_mul c).symm)
  rw [← ha, ha1, one_smul]

lemma tendsto_E₄_atImInfty' : Tendsto (⇑E₄) atImInfty (𝓝 1) := by
  have hana := ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
  have hc0 : cuspFunction 1 (⇑E₄) 0 = 1 := by
    have hE := E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
    rwa [qExpansion_coeff_zero one_pos hana hper,
      ← cuspFunction_apply_zero one_pos hana hper] at hE
  have hlim : Tendsto (fun τ : ℍ => cuspFunction 1 (⇑E₄)
      (Function.Periodic.qParam 1 (τ : ℂ))) atImInfty (𝓝 1) := by
    rw [← hc0]
    exact hana.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  exact hlim.congr fun τ =>
    SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero

lemma tendsto_E₆_atImInfty : Tendsto (⇑E₆) atImInfty (𝓝 1) := by
  have hana := ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL
  have hc0 : cuspFunction 1 (⇑E₆) 0 = 1 := by
    have hE := E_qExpansion_coeff_zero (k := 6) (by norm_num) ⟨3, rfl⟩
    rwa [qExpansion_coeff_zero one_pos hana hper,
      ← cuspFunction_apply_zero one_pos hana hper] at hE
  have hlim : Tendsto (fun τ : ℍ => cuspFunction 1 (⇑E₆)
      (Function.Periodic.qParam 1 (τ : ℂ))) atImInfty (𝓝 1) := by
    rw [← hc0]
    exact hana.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty one_pos)
  exact hlim.congr fun τ =>
    SlashInvariantFormClass.eq_cuspFunction E₆ τ one_mem_strictPeriods_SL one_ne_zero

lemma jInv_mdiff : MDiff jInv :=
  (E₄.holo'.pow 3).div CuspForm.discriminant.holo' discriminant_ne_zero

lemma jInv_T (τ : ℍ) : jInv (ModularGroup.T • τ) = jInv τ := by
  have hE : E₄ (ModularGroup.T • τ) = E₄ τ := modform_T_eq E₄ τ
  have hD : ModularForm.discriminant (ModularGroup.T • τ) = ModularForm.discriminant τ :=
    modform_T_eq CuspForm.discriminant τ
  simp only [jInv, hE, hD]

lemma jInv_S (τ : ℍ) : jInv (ModularGroup.S • τ) = jInv τ := by
  have hE : E₄ (ModularGroup.S • τ) = (τ : ℂ) ^ 4 * E₄ τ := modform_S_eq (k := 4) E₄ τ
  have hD : ModularForm.discriminant (ModularGroup.S • τ) =
      (τ : ℂ) ^ 12 * ModularForm.discriminant τ := modform_S_eq (k := 12) CuspForm.discriminant τ
  simp only [jInv, hE, hD, mul_pow, show ((τ : ℂ) ^ 4) ^ 3 = (τ : ℂ) ^ 12 by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 12 (ne_zero τ))

lemma jInv_slash (γ : SL(2, ℤ)) : jInv ∣[(0 : ℤ)] γ = jInv := by
  refine SlashInvariantForm.slash_action_generators_SL2Z ?_ ?_ γ
  · ext τ; rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, jInv_S]
  · ext τ; rw [SL_slash_apply, neg_zero, zpow_zero, mul_one, jInv_T]

lemma jInv_sl2 (g : SL(2, ℤ)) (τ : ℍ) : jInv (g • τ) = jInv τ := by
  have h := congrFun (jInv_slash g) τ
  rwa [SL_slash_apply, neg_zero, zpow_zero, mul_one] at h

lemma uhp_analyticAt {f : ℍ → ℂ} (hf : MDiff f) (τ : ℍ) :
    AnalyticAt ℂ (f ∘ ofComplex) (τ : ℂ) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  exact (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd hopen (τ : ℂ) τ.2

lemma uhp_not_locally_const {f : ℍ → ℂ} (hf : MDiff f)
    (hnc : ∃ τ₁ τ₂ : ℍ, f τ₁ ≠ f τ₂) (τ₀ : ℍ) :
    ¬ (∀ᶠ z in 𝓝 (τ₀ : ℂ), (f ∘ ofComplex) z = f τ₀) := by
  intro hev
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hpre : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
  have hana : AnalyticOnNhd ℂ (fun z => (f ∘ ofComplex) z - f τ₀) {z : ℂ | 0 < z.im} :=
    ((UpperHalfPlane.mdifferentiable_iff.mp hf).sub
      (differentiableOn_const _)).analyticOnNhd hopen
  have hfreq : ∃ᶠ z in 𝓝[≠] (τ₀ : ℂ), (f ∘ ofComplex) z - f τ₀ = 0 :=
    (eventually_nhdsWithin_of_eventually_nhds (hev.mono fun z hz => sub_eq_zero.mpr hz)).frequently
  have heq := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre τ₀.2 hfreq
  have hall : ∀ τ : ℍ, f τ = f τ₀ := fun τ => by
    have h0 : (f ∘ ofComplex) (τ : ℂ) - f τ₀ = 0 := heq τ.2
    simp only [Function.comp_apply, ofComplex_apply] at h0
    exact sub_eq_zero.mp h0
  obtain ⟨τ₁, τ₂, hne⟩ := hnc
  exact hne ((hall τ₁).trans (hall τ₂).symm)

lemma uhp_isolated_fiber {f : ℍ → ℂ} (hf : MDiff f)
    (hnc : ∃ τ₁ τ₂ : ℍ, f τ₁ ≠ f τ₂) (c : ℂ) (τ₀ : ℍ) :
    ∀ᶠ z in 𝓝[≠] τ₀, f z ≠ c := by
  by_cases hc : f τ₀ = c
  · subst hc
    have hana : AnalyticAt ℂ (fun z => (f ∘ ofComplex) z - f τ₀) (τ₀ : ℂ) :=
      (uhp_analyticAt hf τ₀).sub analyticAt_const
    rcases hana.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
    · exfalso
      exact uhp_not_locally_const hf hnc τ₀ (h0.mono fun z hz => sub_eq_zero.mp hz)
    · rw [eventually_nhdsWithin_iff] at hne ⊢
      have hcont : ContinuousAt ((↑) : ℍ → ℂ) τ₀ := UpperHalfPlane.continuous_coe.continuousAt
      refine (hcont.eventually hne).mono fun z hz hzne => ?_
      have hzc : (z : ℂ) ≠ (τ₀ : ℂ) := fun h => hzne (UpperHalfPlane.ext h)
      have := hz hzc
      simp only [Function.comp_apply, ofComplex_apply] at this
      exact fun heq => this (sub_eq_zero.mpr heq)
  · have hcont : ContinuousAt f τ₀ := hf.continuous.continuousAt
    exact eventually_nhdsWithin_of_eventually_nhds
      ((hcont.eventually (isOpen_ne.mem_nhds hc)).mono fun _ h => h)

lemma uhp_nhds_le_map {f : ℍ → ℂ} (hf : MDiff f)
    (hnc : ∃ τ₁ τ₂ : ℍ, f τ₁ ≠ f τ₂) (τ₀ : ℍ) :
    ∀ V ∈ 𝓝 τ₀, f '' V ∈ 𝓝 (f τ₀) := by
  intro V hV
  have hana : AnalyticAt ℂ (f ∘ ofComplex) (τ₀ : ℂ) := uhp_analyticAt hf τ₀
  have hf0 : (f ∘ ofComplex) (τ₀ : ℂ) = f τ₀ := by simp
  rcases hana.eventually_constant_or_nhds_le_map_nhds with hconst | hopen
  · exfalso
    rw [hf0] at hconst
    exact uhp_not_locally_const hf hnc τ₀ hconst
  · rw [hf0] at hopen
    obtain ⟨U, hU_sub, hU_open, hτU⟩ := mem_nhds_iff.mp hV
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hU_open
    have hτW : (τ₀ : ℂ) ∈ W := by
      have : τ₀ ∈ ((↑) : ℍ → ℂ) ⁻¹' W := by rwa [hW_eq]
      exact this
    have hpos : {z : ℂ | 0 < z.im} ∈ 𝓝 (τ₀ : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds τ₀.2
    have hpre : (f ∘ ofComplex) ⁻¹' (f '' V) ∈ 𝓝 (τ₀ : ℂ) :=
      Filter.mem_of_superset (Filter.inter_mem (hW_open.mem_nhds hτW) hpos) fun z ⟨hzW, hzim⟩ => by
        let w : ℍ := ⟨z, hzim⟩
        have hwU : w ∈ U := by rw [← hW_eq]; exact hzW
        refine ⟨w, hU_sub hwU, ?_⟩
        change f w = f (ofComplex z)
        rw [ofComplex_apply_of_im_pos hzim]
    exact hopen (Filter.mem_map.mpr hpre)

lemma normalizedDeriv_eq_qParam_mul_deriv {F : ℍ → ℂ}
    (hper : Function.Periodic (F ∘ ofComplex) 1)
    (hana : AnalyticAt ℂ (cuspFunction 1 F) 0) :
    ∀ᶠ τ : ℍ in atImInfty,
      normalizedDerivOfComplex F τ =
        Function.Periodic.qParam 1 (τ : ℂ) * deriv (cuspFunction 1 F) (Function.Periodic.qParam 1 (τ : ℂ)) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hana.eventually_analyticAt
  have hq0 := UpperHalfPlane.qParam_tendsto_atImInfty one_pos
  refine (hq0.eventually (Metric.ball_mem_nhds 0 hr)).mono fun τ hτ => ?_
  have hdiff_h : DifferentiableAt ℂ (cuspFunction 1 F) (Function.Periodic.qParam 1 (τ : ℂ)) :=
    (hball hτ).differentiableAt
  have hq_deriv : HasDerivAt (Function.Periodic.qParam 1)
      (2 * ↑π * Complex.I * Function.Periodic.qParam 1 (τ : ℂ)) (τ : ℂ) := by
    have hlin : HasDerivAt (fun z : ℂ => (2 * ↑π * Complex.I) * z)
        (2 * ↑π * Complex.I) (τ : ℂ) := by
      simpa using (hasDerivAt_id (τ : ℂ)).const_mul (2 * ↑π * Complex.I)
    have hexp := hlin.cexp
    have hfun : Function.Periodic.qParam 1 = fun z : ℂ => cexp ((2 * ↑π * Complex.I) * z) := by
      ext z; simp only [Function.Periodic.qParam, ofReal_one, div_one]
    rw [hfun]
    exact hexp.congr_deriv (by ring)
  have hcomp : HasDerivAt (fun z : ℂ => cuspFunction 1 F (Function.Periodic.qParam 1 z))
      (deriv (cuspFunction 1 F) (Function.Periodic.qParam 1 (τ : ℂ)) *
        (2 * ↑π * Complex.I * Function.Periodic.qParam 1 (τ : ℂ))) (τ : ℂ) :=
    hdiff_h.hasDerivAt.comp (τ : ℂ) hq_deriv
  have heq : (F ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
      (fun z : ℂ => cuspFunction 1 F (Function.Periodic.qParam 1 z)) := by
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    refine Filter.mem_of_superset (hopen.mem_nhds τ.2) fun z hz => ?_
    let w : ℍ := ⟨z, hz⟩
    have hw : ofComplex z = w := ofComplex_apply_of_im_pos hz
    change F (ofComplex z) = cuspFunction 1 F (Function.Periodic.qParam 1 z)
    rw [hw]
    exact (eq_cuspFunction w one_ne_zero hper).symm
  have hd : deriv (F ∘ ofComplex) (τ : ℂ) =
      deriv (cuspFunction 1 F) (Function.Periodic.qParam 1 (τ : ℂ)) *
        (2 * ↑π * Complex.I * Function.Periodic.qParam 1 (τ : ℂ)) :=
    (hcomp.congr_of_eventuallyEq heq).deriv
  have h2pi : (2 : ℂ) * ↑π * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  change (2 * ↑π * Complex.I)⁻¹ * deriv (F ∘ ofComplex) (τ : ℂ) = _
  rw [hd]
  field_simp

lemma rank_modform_14 : Module.rank ℂ (ModularForm 𝒮ℒ 14) = 1 := by
  have h := ModularForm.dimension_level_one 14 ⟨7, rfl⟩
  have h1 : (if 14 ≡ 2 [MOD 12] then ((14 / 12 : ℕ) : Cardinal.{0})
      else ((14 / 12 : ℕ) : Cardinal.{0}) + 1) = 1 := by
    have hmod : 14 ≡ 2 [MOD 12] := rfl
    have hdiv : (14 / 12 : ℕ) = 1 := rfl
    rw [if_pos hmod, hdiv, Nat.cast_one]
  exact Eq.trans h h1

lemma discriminant_mul_deriv_jInv_lim :
    Tendsto (fun z : ℍ =>
      ModularForm.discriminant z * normalizedDerivOfComplex jInv z) atImInfty (𝓝 (-1)) := by
  have hD_ana := ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant
    one_pos one_mem_strictPeriods_SL
  have hD_per := SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
    one_mem_strictPeriods_SL
  have hE_ana := ModularFormClass.analyticAt_cuspFunction_zero E₄
    one_pos one_mem_strictPeriods_SL
  have hE_per := SlashInvariantFormClass.periodic_comp_ofComplex E₄
    one_mem_strictPeriods_SL
  have hD0 : cuspFunction 1 (⇑CuspForm.discriminant) 0 = 0 :=
    CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have hD1 : deriv (cuspFunction 1 (⇑CuspForm.discriminant)) 0 = 1 := by
    have h1 : (qExpansion 1 ModularForm.discriminant).coeff 1 = 1 :=
      ModularForm.discriminant_qExpansion_coeff_one
    rw [qExpansion_coeff, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      iteratedDeriv_one] at h1
    exact h1
  have hq0 := UpperHalfPlane.qParam_tendsto_atImInfty one_pos
  have hq_ne : ∀ z : ℍ, Function.Periodic.qParam 1 (z : ℂ) ≠ 0 := fun z => Complex.exp_ne_zero _
  have hq0_within : Tendsto (fun z : ℍ => Function.Periodic.qParam 1 (z : ℂ)) atImInfty (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq0, Eventually.of_forall hq_ne⟩
  have hslope : Tendsto (fun q : ℂ => q⁻¹ * cuspFunction 1 (⇑CuspForm.discriminant) q)
      (𝓝[≠] 0) (𝓝 1) := by
    have hd : HasDerivAt (cuspFunction 1 (⇑CuspForm.discriminant)) 1 0 := by
      rw [← hD1]; exact hD_ana.differentiableAt.hasDerivAt
    have hs := hasDerivAt_iff_tendsto_slope_zero.mp hd
    simpa only [smul_eq_mul, hD0, sub_zero, zero_add] using hs
  have hlogD : Tendsto (fun z : ℍ =>
      normalizedDerivOfComplex (⇑CuspForm.discriminant) z / ModularForm.discriminant z)
      atImInfty (𝓝 1) := by
    have hnum : Tendsto (fun z : ℍ =>
        deriv (cuspFunction 1 (⇑CuspForm.discriminant)) (Function.Periodic.qParam 1 (z : ℂ)))
        atImInfty (𝓝 1) := by
      rw [← hD1]; exact hD_ana.deriv.continuousAt.tendsto.comp hq0
    have hden : Tendsto (fun z : ℍ =>
        (Function.Periodic.qParam 1 (z : ℂ))⁻¹ *
          cuspFunction 1 (⇑CuspForm.discriminant) (Function.Periodic.qParam 1 (z : ℂ)))
        atImInfty (𝓝 1) := hslope.comp hq0_within
    have hquot : Tendsto (fun z : ℍ =>
        deriv (cuspFunction 1 (⇑CuspForm.discriminant)) (Function.Periodic.qParam 1 (z : ℂ)) /
          ((Function.Periodic.qParam 1 (z : ℂ))⁻¹ *
            cuspFunction 1 (⇑CuspForm.discriminant) (Function.Periodic.qParam 1 (z : ℂ))))
        atImInfty (𝓝 1) := by
      have h := Filter.Tendsto.div hnum hden one_ne_zero
      rwa [div_one] at h
    refine hquot.congr' ?_
    refine (normalizedDeriv_eq_qParam_mul_deriv hD_per hD_ana).mono fun z hz => ?_
    have heqD : cuspFunction 1 (⇑CuspForm.discriminant) (Function.Periodic.qParam 1 (z : ℂ)) =
        ModularForm.discriminant z :=
      SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant z
        one_mem_strictPeriods_SL one_ne_zero
    dsimp only
    rw [hz, heqD]
    have hqz := hq_ne z
    field_simp
  have hDE4 : Tendsto (normalizedDerivOfComplex (⇑E₄)) atImInfty (𝓝 0) := by
    have hlim : Tendsto (fun z : ℍ => Function.Periodic.qParam 1 (z : ℂ) *
        deriv (cuspFunction 1 (⇑E₄)) (Function.Periodic.qParam 1 (z : ℂ))) atImInfty (𝓝 0) := by
      simpa using hq0.mul (hE_ana.deriv.continuousAt.tendsto.comp hq0)
    exact hlim.congr' ((normalizedDeriv_eq_qParam_mul_deriv hE_per hE_ana).mono fun _ h => h.symm)
  have hDE4_3 : Tendsto (normalizedDerivOfComplex ((⇑E₄) ^ 3)) atImInfty (𝓝 0) := by
    rw [normalizedDerivOfComplex_pow (⇑E₄) 3 E₄.holo']
    change Tendsto (fun z : ℍ => (3 : ℂ) * E₄ z ^ 2 * normalizedDerivOfComplex (⇑E₄) z)
      atImInfty (𝓝 0)
    simpa using ((tendsto_E₄_atImInfty'.pow 2).const_mul (3 : ℂ)).mul hDE4
  have hident : ∀ z : ℍ, ModularForm.discriminant z * normalizedDerivOfComplex jInv z =
      normalizedDerivOfComplex ((⇑E₄) ^ 3) z -
        E₄ z ^ 3 * (normalizedDerivOfComplex (⇑CuspForm.discriminant) z /
          ModularForm.discriminant z) := by
    intro z
    have hprod : (⇑E₄) ^ 3 = jInv * (⇑CuspForm.discriminant) := by
      ext w; simp only [Pi.pow_apply, Pi.mul_apply, jInv]
      exact (div_mul_cancel₀ _ (discriminant_ne_zero w)).symm
    have hd : normalizedDerivOfComplex ((⇑E₄) ^ 3) z =
        (normalizedDerivOfComplex jInv * ⇑CuspForm.discriminant +
          jInv * normalizedDerivOfComplex (⇑CuspForm.discriminant)) z := by
      rw [hprod, normalizedDerivOfComplex_mul jInv (⇑CuspForm.discriminant)
        jInv_mdiff CuspForm.discriminant.holo']
    simp only [Pi.add_apply, Pi.mul_apply, jInv] at hd ⊢
    have hDz : ModularForm.discriminant z ≠ 0 := discriminant_ne_zero z
    have hCD : (CuspForm.discriminant : ℍ → ℂ) z = ModularForm.discriminant z := rfl
    rw [hCD] at hd
    rw [hd]
    field_simp
    ring
  have h := hDE4_3.sub ((tendsto_E₄_atImInfty'.pow 3).mul hlogD)
  have hv : (0 : ℂ) - 1 ^ 3 * 1 = -1 := by norm_num
  rw [hv] at h
  exact h.congr fun z => (hident z).symm

lemma discriminant_mul_deriv_jInv (τ : ℍ) :
    ModularForm.discriminant τ * normalizedDerivOfComplex jInv τ =
      -(E₄ τ ^ 2 * E₆ τ) := by
  have hlim_lhs := discriminant_mul_deriv_jInv_lim
  have hDj_slash : ∀ γ : SL(2, ℤ), (normalizedDerivOfComplex jInv) ∣[(2 : ℤ)] γ =
      normalizedDerivOfComplex jInv := by
    intro γ
    have h := normalizedDerivOfComplex_SL_slash (k := 0) jInv_mdiff (γ := γ)
    rw [jInv_slash γ] at h
    ext z
    have hz := congrFun h z
    simp only [zero_add, Int.cast_zero, zero_mul, Pi.sub_apply, sub_zero] at hz
    exact hz.symm
  let F : ModularForm 𝒮ℒ 14 := mkLevelOneModForm' 14
    (fun z => ModularForm.discriminant z * normalizedDerivOfComplex jInv z)
    (CuspForm.discriminant.holo'.mul (normalizedDerivOfComplex_mdifferentiable jInv_mdiff))
    (fun z => by
      have h1 : normalizedDerivOfComplex jInv (ModularGroup.T • z) =
          normalizedDerivOfComplex jInv z := by
        have h := congrFun (hDj_slash ModularGroup.T) z
        rwa [SL_slash_apply, denom_T_eq z, one_zpow, mul_one] at h
      have hD : ModularForm.discriminant (ModularGroup.T • z) = ModularForm.discriminant z :=
        modform_T_eq CuspForm.discriminant z
      rw [hD, h1])
    (fun z => by
      have h1 : normalizedDerivOfComplex jInv (ModularGroup.S • z) =
          (z : ℂ) ^ 2 * normalizedDerivOfComplex jInv z := by
        have h := congrFun (hDj_slash ModularGroup.S) z
        rw [SL_slash_apply, denom_S_eq z] at h
        have hz2 : (z : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_zero z)
        have h' : normalizedDerivOfComplex jInv (ModularGroup.S • z) * ((z : ℂ) ^ 2)⁻¹ =
            normalizedDerivOfComplex jInv z := by simpa using h
        rw [← h', mul_comm ((z : ℂ) ^ 2), mul_assoc, inv_mul_cancel₀ hz2, mul_one]
      have hD : ModularForm.discriminant (ModularGroup.S • z) =
          (z : ℂ) ^ 12 * ModularForm.discriminant z :=
        modform_S_eq (k := 12) CuspForm.discriminant z
      rw [hD, h1]; norm_cast; ring)
    (-1) hlim_lhs
  have hlim_rhs : Tendsto (fun z : ℍ => -(E₄ z ^ 2 * E₆ z)) atImInfty (𝓝 (-1)) := by
    simpa using ((tendsto_E₄_atImInfty'.pow 2).mul tendsto_E₆_atImInfty).neg
  let G : ModularForm 𝒮ℒ 14 := mkLevelOneModForm' 14
    (fun z => -(E₄ z ^ 2 * E₆ z))
    (((E₄.holo'.pow 2).mul E₆.holo').neg)
    (fun z => by rw [modform_T_eq E₄ z, modform_T_eq E₆ z])
    (fun z => by
      have h4 : E₄ (ModularGroup.S • z) = (z : ℂ) ^ 4 * E₄ z := modform_S_eq (k := 4) E₄ z
      have h6 : E₆ (ModularGroup.S • z) = (z : ℂ) ^ 6 * E₆ z := modform_S_eq (k := 6) E₆ z
      rw [h4, h6]; norm_cast; ring)
    (-1) hlim_rhs
  exact congrArg (fun H : ModularForm 𝒮ℒ 14 => H τ)
    (levelOne_eq_of_rank_one' rank_modform_14 F G (by norm_num) hlim_lhs hlim_rhs)

lemma locally_inj_of_hasStrictDerivAt {f : ℂ → ℂ} {d z₀ : ℂ}
    (hf : HasStrictDerivAt f d z₀) (hd : d ≠ 0) :
    ∃ δ > 0, ∀ z₁ z₂ : ℂ, dist z₁ z₀ < δ → dist z₂ z₀ < δ → f z₁ = f z₂ → z₁ = z₂ := by
  have hc : 0 < ‖d‖ / 2 := half_pos (norm_pos_iff.mpr hd)
  have hbound := hf.hasStrictFDerivAt.isLittleO.bound hc
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hbound
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := hbound
  obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.eventually_nhds_iff.mp hU₁
  obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.eventually_nhds_iff.mp hU₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z₁ z₂ hz₁ hz₂ heq => ?_⟩
  have hle := hU (hb₁ (lt_of_lt_of_le hz₁ (min_le_left _ _)))
    (hb₂ (lt_of_lt_of_le hz₂ (min_le_right _ _)))
  have happ : (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d) (z₁ - z₂) = d * (z₁ - z₂) := by
    simp [mul_comm]
  change ‖f z₁ - f z₂ - (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) d) (z₁ - z₂)‖ ≤
    ‖d‖ / 2 * ‖z₁ - z₂‖ at hle
  rw [heq, sub_self, zero_sub, norm_neg, happ, norm_mul] at hle
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have h0 : ‖z₁ - z₂‖ = 0 := by nlinarith [norm_nonneg (z₁ - z₂)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

lemma jInv_locally_inj {τ : ℍ} (h0 : jInv τ ≠ 0) (h1728 : jInv τ ≠ 1728) :
    ∃ V ∈ 𝓝 τ, ∀ z₁ ∈ V, ∀ z₂ ∈ V, jInv z₁ = jInv z₂ → z₁ = z₂ := by
  have hE4 : E₄ τ ≠ 0 := fun h => h0 (by simp [jInv, h])
  have hE6 : E₆ τ ≠ 0 := fun h => h1728 (by
    have hd := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
    rw [h, sq, mul_zero, sub_zero] at hd
    have hDz : ModularForm.discriminant τ ≠ 0 := discriminant_ne_zero τ
    simp only [jInv]
    rw [div_eq_iff hDz, hd]; ring)
  have hDj : normalizedDerivOfComplex jInv τ ≠ 0 := by
    intro h
    have hf := discriminant_mul_deriv_jInv τ
    rw [h, mul_zero] at hf
    exact mul_ne_zero (pow_ne_zero 2 hE4) hE6 (neg_eq_zero.mp hf.symm)
  have hderiv : deriv (jInv ∘ ofComplex) (τ : ℂ) ≠ 0 := fun h =>
    hDj (by change (2 * ↑π * Complex.I)⁻¹ * deriv (jInv ∘ ofComplex) (τ : ℂ) = 0; rw [h, mul_zero])
  have hsd : HasStrictDerivAt (jInv ∘ ofComplex) (deriv (jInv ∘ ofComplex) (τ : ℂ)) (τ : ℂ) :=
    (uhp_analyticAt jInv_mdiff τ).hasStrictDerivAt
  obtain ⟨δ, hδ, hinj⟩ := locally_inj_of_hasStrictDerivAt hsd hderiv
  let V : Set ℍ := {z : ℍ | dist (z : ℂ) (τ : ℂ) < δ}
  have hV : V ∈ 𝓝 τ :=
    UpperHalfPlane.continuous_coe.continuousAt.eventually (Metric.ball_mem_nhds (τ : ℂ) hδ)
  refine ⟨V, hV, fun z₁ hz₁ z₂ hz₂ heq => UpperHalfPlane.ext (hinj _ _ hz₁ hz₂ ?_)⟩
  simpa only [Function.comp_apply, ofComplex_apply] using heq

lemma tendsto_norm_jInv_atImInfty : Tendsto (fun τ : ℍ => ‖jInv τ‖) atImInfty atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  set M := max B 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hE : ∀ᶠ τ : ℍ in atImInfty, (1 / 2 : ℝ) ≤ ‖E₄ τ ^ 3‖ := by
    have h1 : Tendsto (fun τ : ℍ => ‖E₄ τ ^ 3‖) atImInfty (𝓝 1) := by
      simpa using (tendsto_E₄_atImInfty'.pow 3).norm
    exact h1.eventually (Ici_mem_nhds (by norm_num))
  have hD : ∀ᶠ τ : ℍ in atImInfty, ‖ModularForm.discriminant τ‖ < 1 / (2 * M) := by
    have h0 : Tendsto (fun τ : ℍ => ‖ModularForm.discriminant τ‖) atImInfty (𝓝 0) := by
      simpa using ModularForm.discriminant_isZeroAtImInfty.norm
    exact h0.eventually (Iio_mem_nhds (by positivity))
  refine (hE.and hD).mono fun τ ⟨h1, h2⟩ => ?_
  have hDpos : 0 < ‖ModularForm.discriminant τ‖ := norm_pos_iff.mpr (discriminant_ne_zero τ)
  have hle : B ≤ M := le_max_left _ _
  have hM_le : M ≤ ‖E₄ τ ^ 3‖ / ‖ModularForm.discriminant τ‖ := by
    rw [le_div_iff₀ hDpos]
    have : M * ‖ModularForm.discriminant τ‖ ≤ M * (1 / (2 * M)) :=
      mul_le_mul_of_nonneg_left h2.le hM_pos.le
    have hsimp : M * (1 / (2 * M)) = 1 / 2 := by field_simp
    linarith
  simpa only [jInv, norm_div] using le_trans hle hM_le

lemma jInv_inj_atImInfty :
    ∃ Y₀ : ℝ, 1 ≤ Y₀ ∧ ∀ τ₁ τ₂ : ℍ, Y₀ ≤ τ₁.im → Y₀ ≤ τ₂.im →
      jInv τ₁ = jInv τ₂ → ∃ k : ℤ, (ModularGroup.T ^ k) • τ₁ = τ₂ := by
  let hD := cuspFunction 1 (⇑CuspForm.discriminant)
  let hE := cuspFunction 1 (⇑E₄)
  have hD_ana : AnalyticAt ℂ hD 0 := ModularFormClass.analyticAt_cuspFunction_zero
    CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have hE_ana : AnalyticAt ℂ hE 0 := ModularFormClass.analyticAt_cuspFunction_zero
    E₄ one_pos one_mem_strictPeriods_SL
  have hD0 : hD 0 = 0 :=
    CuspFormClass.cuspFunction_apply_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have hD1 : deriv hD 0 = 1 := by
    have h1 := ModularForm.discriminant_qExpansion_coeff_one
    rw [qExpansion_coeff, Nat.factorial_one, Nat.cast_one, inv_one, one_mul,
      iteratedDeriv_one] at h1
    exact h1
  have hE0 : hE 0 = 1 := by
    have hper := SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL
    have hE' := E_qExpansion_coeff_zero (k := 4) (by norm_num) ⟨2, rfl⟩
    rwa [qExpansion_coeff_zero one_pos hE_ana hper,
      ← cuspFunction_apply_zero one_pos hE_ana hper] at hE'
  have hE3_ne : (hE 0) ^ 3 ≠ 0 := by rw [hE0]; norm_num
  let hinv : ℂ → ℂ := fun q => hD q * ((hE q) ^ 3)⁻¹
  have hinv_ana : AnalyticAt ℂ hinv 0 := hD_ana.mul ((hE_ana.pow 3).inv hE3_ne)
  have hinv_d : deriv hinv 0 = 1 := by
    have hd1 : HasDerivAt hD 1 0 := by rw [← hD1]; exact hD_ana.differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun q => (hE q ^ 3)⁻¹)
        (deriv (fun q => (hE q ^ 3)⁻¹) 0) 0 :=
      ((hE_ana.pow 3).inv hE3_ne).differentiableAt.hasDerivAt
    have hd : HasDerivAt hinv (1 * (hE 0 ^ 3)⁻¹ + hD 0 * deriv (fun q => (hE q ^ 3)⁻¹) 0) 0 :=
      hd1.mul hd2
    rw [hD0, hE0] at hd
    simpa using hd.deriv
  have hsd : HasStrictDerivAt hinv 1 0 := by
    rw [← hinv_d]; exact hinv_ana.hasStrictDerivAt
  obtain ⟨δ, hδ, hinj0⟩ := locally_inj_of_hasStrictDerivAt hsd one_ne_zero
  set Y₀ := max 1 (-Real.log (min (δ / 2) (1 / 2)) / (2 * π) + 1)
  have hY1 : 1 ≤ Y₀ := le_max_left _ _
  have hq_lt : ∀ τ : ℍ, Y₀ ≤ τ.im → dist (Function.Periodic.qParam 1 (τ : ℂ)) 0 < δ := by
    intro τ hτ
    rw [dist_zero_right]
    have hnorm : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ = Real.exp (-2 * π * τ.im) := by
      simp only [Function.Periodic.qParam, ofReal_one, div_one, Complex.norm_exp, mul_re, mul_im,
        ofReal_re, ofReal_im, Complex.I_re, Complex.I_im, re_ofNat, im_ofNat, coe_im]
      congr 1; ring
    rw [hnorm]
    set eps := min (δ / 2) (1 / 2)
    have heps_pos : 0 < eps := lt_min (half_pos hδ) (by norm_num)
    have h2pi : 0 < 2 * π := by positivity
    have hY_gt : -Real.log eps / (2 * π) < τ.im := by
      have : -Real.log eps / (2 * π) + 1 ≤ Y₀ := le_max_right _ _
      linarith
    have hexp_lt : -2 * π * τ.im < Real.log eps := by
      have := (div_lt_iff₀ h2pi).mp hY_gt
      linarith
    calc Real.exp (-2 * π * τ.im) < Real.exp (Real.log eps) := Real.exp_lt_exp.mpr hexp_lt
      _ = eps := Real.exp_log heps_pos
      _ ≤ δ / 2 := min_le_left _ _
      _ < δ := half_lt_self hδ
  refine ⟨Y₀, hY1, fun τ₁ τ₂ h1 h2 hj => ?_⟩
  have hinv_eq : ∀ τ : ℍ, hinv (Function.Periodic.qParam 1 (τ : ℂ)) = (jInv τ)⁻¹ := fun τ => by
    have heD : hD (Function.Periodic.qParam 1 (τ : ℂ)) = ModularForm.discriminant τ :=
      SlashInvariantFormClass.eq_cuspFunction CuspForm.discriminant τ
        one_mem_strictPeriods_SL one_ne_zero
    have heE : hE (Function.Periodic.qParam 1 (τ : ℂ)) = E₄ τ :=
      SlashInvariantFormClass.eq_cuspFunction E₄ τ one_mem_strictPeriods_SL one_ne_zero
    simp only [hinv, heD, heE, jInv, inv_div]; rfl
  have hqeq : Function.Periodic.qParam 1 (τ₁ : ℂ) = Function.Periodic.qParam 1 (τ₂ : ℂ) :=
    hinj0 _ _ (hq_lt τ₁ h1) (hq_lt τ₂ h2) (by rw [hinv_eq, hinv_eq, hj])
  simp only [Function.Periodic.qParam, ofReal_one, div_one] at hqeq
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hqeq.symm
  have h2pi : (2 : ℂ) * ↑π * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hτeq : (τ₂ : ℂ) = (τ₁ : ℂ) + (k : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hk)
  refine ⟨k, UpperHalfPlane.ext ?_⟩
  have hT1 : ∀ w : ℍ, ((ModularGroup.T • w : ℍ) : ℂ) = 1 + (w : ℂ) := fun w => by
    rw [UpperHalfPlane.specialLinearGroup_apply]; simp [ModularGroup.T, add_comm]
  have hTi : ∀ w : ℍ, ((ModularGroup.T⁻¹ • w : ℍ) : ℂ) = -1 + (w : ℂ) := fun w => by
    have := hT1 (ModularGroup.T⁻¹ • w); rw [smul_inv_smul] at this; linear_combination -this
  have hTk : ∀ (n : ℤ) (z : ℍ), ((ModularGroup.T ^ n • z : ℍ) : ℂ) = (n : ℂ) + (z : ℂ) := by
    intro n z
    induction n using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by ring, zpow_add, zpow_one, mul_smul, hT1, ih]
      push_cast; ring
    | pred m ih =>
      rw [show -(m : ℤ) - 1 = -1 + -(m : ℤ) by ring, zpow_add, zpow_neg_one, mul_smul, hTi, ih]
      push_cast; ring
  rw [hTk, hτeq, add_comm]

lemma uhp_compact_ball (τ : ℍ) :
    ∃ K : Set ℍ, IsCompact K ∧ K ∈ 𝓝 τ := by
  set r := τ.im / 2
  have hr : 0 < r := half_pos τ.2
  let S : Set ℂ := Metric.closedBall (τ : ℂ) r
  have hS_pos : ∀ z ∈ S, 0 < z.im := fun z hz => by
    have hd : |z.im - τ.im| ≤ r :=
      le_trans (Complex.abs_im_le_norm (z - (τ : ℂ)))
        (by rwa [Metric.mem_closedBall, dist_eq_norm] at hz)
    have h1 : -r ≤ z.im - τ.im := (abs_le.mp hd).1
    have h2 : r = τ.im / 2 := rfl
    linarith [τ.2]
  have hcont : ContinuousOn ofComplex S := fun z hz =>
    (UpperHalfPlane.mdifferentiableAt_ofComplex (hS_pos z hz)).continuousAt.continuousWithinAt
  refine ⟨ofComplex '' S, (isCompact_closedBall (τ : ℂ) r).image_of_continuousOn hcont, ?_⟩
  have hball_nhds : S ∈ 𝓝 (τ : ℂ) := Metric.closedBall_mem_nhds (τ : ℂ) hr
  exact (UpperHalfPlane.continuous_coe.continuousAt.eventually hball_nhds).mono fun z hz =>
    ⟨(z : ℂ), hz, ofComplex_apply z⟩

lemma sl2_orbit_sep {τ₁ τ₂ : ℍ} (hne : ∀ g : SL(2, ℤ), g • τ₁ ≠ τ₂) :
    ∃ V₁ ∈ 𝓝 τ₁, ∃ V₂ ∈ 𝓝 τ₂, ∀ g : SL(2, ℤ), ∀ z₁ ∈ V₁, ∀ z₂ ∈ V₂, g • z₁ ≠ z₂ := by
  obtain ⟨K₁, hK₁, hK₁_nhds⟩ := uhp_compact_ball τ₁
  obtain ⟨K₂, hK₂, hK₂_nhds⟩ := uhp_compact_ball τ₂
  have hfin : Set.Finite {γ : 𝒮ℒ | (γ • K₁ ∩ K₂).Nonempty} :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hK₁ hK₂
  have hpair : ∀ γ ∈ {γ : 𝒮ℒ | (γ • K₁ ∩ K₂).Nonempty},
      ∃ U₁ ∈ 𝓝 τ₁, ∃ U₂ ∈ 𝓝 τ₂, ∀ z₁ ∈ U₁, ∀ z₂ ∈ U₂, γ • z₁ ≠ z₂ := by
    rintro ⟨_, ⟨g, rfl⟩⟩ _
    have hne' : g • τ₁ ≠ τ₂ := hne g
    obtain ⟨W₁, W₂, hW₁, hW₂, h1, h2, hdisj⟩ := t2_separation hne'
    have hcont : Continuous (fun z : ℍ => g • z) :=
      continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)
    refine ⟨(fun z : ℍ => g • z) ⁻¹' W₁, (hW₁.preimage hcont).mem_nhds h1,
      W₂, hW₂.mem_nhds h2, fun z₁ hz₁ z₂ hz₂ heq => ?_⟩
    have h2' : g • z₁ ∈ W₂ := heq.symm ▸ hz₂
    exact Set.disjoint_left.mp hdisj hz₁ h2'
  choose U₁ hU₁ U₂ hU₂ hsep using hpair
  let V₁ : Set ℍ := K₁ ∩ ⋂ γ : ↥hfin.toFinset, U₁ γ.1 (hfin.mem_toFinset.mp γ.2)
  let V₂ : Set ℍ := K₂ ∩ ⋂ γ : ↥hfin.toFinset, U₂ γ.1 (hfin.mem_toFinset.mp γ.2)
  have hV₁ : V₁ ∈ 𝓝 τ₁ := Filter.inter_mem hK₁_nhds
    (Filter.iInter_mem.mpr fun γ => hU₁ γ.1 (hfin.mem_toFinset.mp γ.2))
  have hV₂ : V₂ ∈ 𝓝 τ₂ := Filter.inter_mem hK₂_nhds
    (Filter.iInter_mem.mpr fun γ => hU₂ γ.1 (hfin.mem_toFinset.mp γ.2))
  refine ⟨V₁, hV₁, V₂, hV₂, fun g z₁ hz₁ z₂ hz₂ heq => ?_⟩
  let γ : 𝒮ℒ := ⟨(Matrix.SpecialLinearGroup.mapGL ℝ)
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) g), ⟨g, rfl⟩⟩
  have hγz : γ • z₁ = g • z₁ := rfl
  have hγ_mem : γ ∈ {γ : 𝒮ℒ | (γ • K₁ ∩ K₂).Nonempty} :=
    ⟨z₂, ⟨z₁, hz₁.1, hγz.trans heq⟩, hz₂.1⟩
  have hγ_fs : γ ∈ hfin.toFinset := hfin.mem_toFinset.mpr hγ_mem
  have hz₁' : z₁ ∈ U₁ γ hγ_mem := Set.mem_iInter.mp hz₁.2 ⟨γ, hγ_fs⟩
  have hz₂' : z₂ ∈ U₂ γ hγ_mem := Set.mem_iInter.mp hz₂.2 ⟨γ, hγ_fs⟩
  exact hsep γ hγ_mem z₁ hz₁' z₂ hz₂' (hγz.trans heq)

def fdBox (Y : ℝ) : Set ℍ :=
  {z : ℍ | |(z : ℂ).re| ≤ 1 / 2 ∧ Real.sqrt 3 / 2 ≤ z.im ∧ z.im ≤ Y}

lemma isCompact_fdBox (Y : ℝ) : IsCompact (fdBox Y) := by
  let S : Set ℂ :=
    (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ''
      (Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (Real.sqrt 3 / 2) Y)
  have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).image
    ((continuous_ofReal.comp continuous_fst).add
      ((continuous_ofReal.comp continuous_snd).mul continuous_const))
  have hS_pos : ∀ z ∈ S, 0 < z.im := by
    rintro _ ⟨⟨x, y⟩, ⟨_, hy⟩, rfl⟩
    have h3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by
      simp [Complex.I_re, Complex.I_im]
    rw [him]; linarith [hy.1]
  have hcont : ContinuousOn ofComplex S := fun z hz =>
    (UpperHalfPlane.mdifferentiableAt_ofComplex (hS_pos z hz)).continuousAt.continuousWithinAt
  have heq : ofComplex '' S = fdBox Y := by
    ext z
    constructor
    · rintro ⟨w, ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, rfl⟩
      have hw : 0 < ((x : ℂ) + (y : ℂ) * Complex.I).im := by
        simp only [add_im, ofReal_im, mul_im, ofReal_re, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, add_zero, zero_add]
        have : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
        linarith [hy.1]
      have hcoe : ((ofComplex ((x : ℂ) + (y : ℂ) * Complex.I) : ℍ) : ℂ) =
          (x : ℂ) + (y : ℂ) * Complex.I := by
        rw [ofComplex_apply_of_im_pos hw]
      refine ⟨?_, ?_, ?_⟩
      · rw [hcoe]
        have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by
          simp [Complex.I_re, Complex.I_im]
        have hx1 : -(1 / 2 : ℝ) ≤ x := by linarith [hx.1]
        have hx2 : x ≤ 1 / 2 := hx.2
        rw [hre, abs_le]; exact ⟨hx1, hx2⟩
      · change Real.sqrt 3 / 2 ≤ ((ofComplex _) : ℂ).im
        rw [hcoe]
        have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp [Complex.I_re, Complex.I_im]
        rw [him]; exact hy.1
      · change ((ofComplex _) : ℂ).im ≤ Y
        rw [hcoe]
        have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp [Complex.I_re, Complex.I_im]
        rw [him]; exact hy.2
    · rintro ⟨hx, hy1, hy2⟩
      refine ⟨(z : ℂ), ⟨⟨(z : ℂ).re, z.im⟩, ⟨?_, hy1, hy2⟩, Complex.re_add_im (z : ℂ)⟩,
        ofComplex_apply z⟩
      rw [abs_le] at hx; exact ⟨by linarith [hx.1], hx.2⟩
  rw [← heq]
  exact hSc.image_of_continuousOn hcont

lemma mem_fdBox_of_mem_fd {z : ℍ} {Y : ℝ} (hz : z ∈ ModularGroup.fd) (hY : z.im ≤ Y) :
    z ∈ fdBox Y := by
  refine ⟨hz.2, ?_, hY⟩
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz
  have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ z.im ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; linarith
  have hpos : (0 : ℝ) < z.im := z.2
  nlinarith [hpos, Real.sqrt_nonneg 3]

lemma isPreconnected_compl_zero_1728 :
    IsPreconnected {c : ℂ | c ≠ 0 ∧ c ≠ 1728} := by
  set U : Set ℂ := {c : ℂ | c ≠ 0 ∧ c ≠ 1728}
  let H : Set ℂ := {c : ℂ | 0 < c.im}
  have hHU : H ⊆ U := fun c (hc : 0 < c.im) =>
    ⟨fun h => by simp [h] at hc, fun h => by rw [h] at hc; norm_num at hc⟩
  have hH_pre : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have hjoin : ∀ a ∈ U, ∃ S : Set ℂ, IsPreconnected S ∧ S ⊆ U ∧ a ∈ S ∧ (S ∩ H).Nonempty := by
    intro a ha
    by_cases him : 0 ≤ a.im
    · let γ : ℝ → ℂ := fun t => a + (t : ℂ) * Complex.I
      have hcont : Continuous γ :=
        continuous_const.add (continuous_ofReal.mul continuous_const)
      refine ⟨γ '' Set.Icc 0 1, isPreconnected_Icc.image γ hcont.continuousOn, ?_,
        ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp [γ]⟩,
        ⟨γ 1, ⟨1, Set.right_mem_Icc.mpr zero_le_one, rfl⟩, ?_⟩⟩
      · rintro _ ⟨t, ht, rfl⟩
        rcases eq_or_lt_of_le ht.1 with rfl | hpos
        · simpa [γ] using ha
        · apply hHU
          change 0 < (a + (t : ℂ) * Complex.I).im
          simp only [add_im, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im,
            mul_one, mul_zero, add_zero]
          linarith
      · change 0 < (a + (1 : ℂ) * Complex.I).im
        simp only [one_mul, add_im, Complex.I_im]; linarith
    · have hlt : a.im < 0 := not_le.mp him
      let b : ℂ := (-1 : ℂ) + (a.im : ℂ) * Complex.I
      let γ₁ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * a + (t : ℂ) * b
      let γ₂ : ℝ → ℂ := fun t => (-1 : ℂ) + (((1 - t) * a.im + t : ℝ) : ℂ) * Complex.I
      have hc1 : Continuous γ₁ :=
        ((continuous_ofReal.comp (continuous_const.sub continuous_id)).mul continuous_const).add
          (continuous_ofReal.mul continuous_const)
      have hc2 : Continuous γ₂ := continuous_const.add
        ((continuous_ofReal.comp
          (((continuous_const.sub continuous_id).mul continuous_const).add continuous_id)).mul
          continuous_const)
      let S₁ := γ₁ '' Set.Icc 0 1
      let S₂ := γ₂ '' Set.Icc 0 1
      have hS1_pre : IsPreconnected S₁ := isPreconnected_Icc.image γ₁ hc1.continuousOn
      have hS2_pre : IsPreconnected S₂ := isPreconnected_Icc.image γ₂ hc2.continuousOn
      have hb1 : b ∈ S₁ := ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simp [γ₁]⟩
      have hb2 : b ∈ S₂ := ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp [γ₂, b]⟩
      have hpre : IsPreconnected (S₁ ∪ S₂) := hS1_pre.union' ⟨b, hb1, hb2⟩ hS2_pre
      have hsub : S₁ ∪ S₂ ⊆ U := by
        rintro z (⟨t, _, rfl⟩ | ⟨t, _, rfl⟩)
        · have hz_im : (γ₁ t).im = a.im := by
            simp only [γ₁, b, add_im, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im,
              neg_im, one_im]; ring
          exact ⟨fun h => by rw [h] at hz_im; simp at hz_im; linarith,
                 fun h => by rw [h] at hz_im; norm_num at hz_im; linarith⟩
        · have hz_re : (γ₂ t).re = -1 := by
            simp only [γ₂, add_re, neg_re, one_re, mul_re, ofReal_re, ofReal_im,
              Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
          exact ⟨fun h => by rw [h] at hz_re; norm_num at hz_re,
                 fun h => by rw [h] at hz_re; norm_num at hz_re⟩
      refine ⟨S₁ ∪ S₂, hpre, hsub,
        Or.inl ⟨0, Set.left_mem_Icc.mpr zero_le_one, by simp [γ₁]⟩,
        ⟨γ₂ 1, Or.inr ⟨1, Set.right_mem_Icc.mpr zero_le_one, rfl⟩, ?_⟩⟩
      change 0 < (γ₂ 1).im
      simp [γ₂, Complex.I_im]
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨Sx, hSx_pre, hSx_sub, hxS, ⟨wx, hwxS, hwxH⟩⟩ := hjoin x hx
  obtain ⟨Sy, hSy_pre, hSy_sub, hyS, ⟨wy, hwyS, hwyH⟩⟩ := hjoin y hy
  have h1 : IsPreconnected (Sx ∪ H) := hSx_pre.union' ⟨wx, hwxS, hwxH⟩ hH_pre
  have h2 : IsPreconnected ((Sx ∪ H) ∪ Sy) := h1.union' ⟨wy, Or.inr hwyH, hwyS⟩ hSy_pre
  exact ⟨(Sx ∪ H) ∪ Sy, Set.union_subset (Set.union_subset hSx_sub hHU) hSy_sub,
    Or.inl (Or.inl hxS), Or.inr hyS, h2⟩

def sl2Setoid : Setoid ℍ where
  r a b := ∃ g : SL(2, ℤ), g • a = b
  iseqv := ⟨fun a => ⟨1, one_smul _ a⟩,
    fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
    fun ⟨g₁, h1⟩ ⟨g₂, h2⟩ => ⟨g₂ * g₁, by rw [mul_smul, h1, h2]⟩⟩

abbrev SL2Orb := Quotient sl2Setoid

def jOrb : SL2Orb → ℂ :=
  Quotient.lift jInv (fun _ _ ⟨g, hg⟩ => by rw [← hg, jInv_sl2])

def jFib (c : ℂ) : Set SL2Orb := {x | jOrb x = c}

theorem jInv_injective (hj_surj : Function.Surjective jInv)
    {τ₁ τ₂ : ℍ} (h : jInv τ₁ = jInv τ₂) :
    ∃ g : SL(2, ℤ), g • τ₁ = τ₂ := by
  have hj_nc : ∃ a b : ℍ, jInv a ≠ jInv b := by
    obtain ⟨a, ha⟩ := hj_surj 0
    obtain ⟨b, hb⟩ := hj_surj 1
    exact ⟨a, b, by rw [ha, hb]; exact zero_ne_one⟩
  have hY_bound : ∀ R : ℝ, ∃ Y : ℝ, 1 ≤ Y ∧ ∀ τ : ℍ, ‖jInv τ‖ ≤ R → τ.im ≤ Y := by
    intro R
    obtain ⟨A, hA⟩ := eventually_atImInfty_iff.mp
      (Filter.tendsto_atTop.mp tendsto_norm_jInv_atImInfty (R + 1))
    refine ⟨max 1 A, le_max_left _ _, fun τ hτ => ?_⟩
    by_contra hgt
    have hA' : A ≤ τ.im := le_trans (le_max_right _ _) (not_le.mp hgt).le
    linarith [hA τ hA']
  have hfib_fin : ∀ c : ℂ, (jFib c).Finite := by
    intro c
    obtain ⟨Y, _, hY⟩ := hY_bound ‖c‖
    let Sc : Set ℍ := {z ∈ fdBox Y | jInv z = c}
    have hSc_closed : IsClosed Sc :=
      (isCompact_fdBox Y).isClosed.inter (isClosed_eq jInv_mdiff.continuous continuous_const)
    have hSc_compact : IsCompact Sc := (isCompact_fdBox Y).of_isClosed_subset hSc_closed
      Set.inter_subset_left
    have hSc_disc : DiscreteTopology Sc := by
      rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨z, hz⟩
      have hisol := uhp_isolated_fiber jInv_mdiff hj_nc c z
      rw [eventually_nhdsWithin_iff] at hisol
      obtain ⟨U, hU, hU_open, hzU⟩ := mem_nhds_iff.mp hisol
      exact isOpen_induced_iff.mpr ⟨U, hU_open, Set.ext fun ⟨w, hw⟩ => by
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
        exact ⟨fun hwU => not_not.mp fun hne => hU hwU hne hw.2, fun heq => heq ▸ hzU⟩⟩
    have hSc_fin : Sc.Finite := hSc_compact.finite ⟨hSc_disc⟩
    refine (hSc_fin.image (Quotient.mk sl2Setoid)).subset ?_
    intro x hx
    obtain ⟨τ, rfl⟩ := Quotient.exists_rep x
    have hτc : jInv τ = c := hx
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
    have hgc : jInv (g • τ) = c := by rw [jInv_sl2, hτc]
    have hgY : (g • τ).im ≤ Y := hY (g • τ) (by rw [hgc])
    exact ⟨g • τ, ⟨mem_fdBox_of_mem_fd hg hgY, hgc⟩,
      Quotient.sound ⟨g⁻¹, inv_smul_smul g τ⟩⟩
  set U₀ : Set ℂ := {c : ℂ | c ≠ 0 ∧ c ≠ 1728}
  have hloc_const : ∀ c₀ ∈ U₀, ∀ᶠ c in 𝓝 c₀, (jFib c).ncard = (jFib c₀).ncard := by
    intro c₀ hc₀
    set m := (jFib c₀).ncard
    have hfin₀ : (jFib c₀).Finite := hfib_fin c₀
    have hcard_fs : hfin₀.toFinset.card = m := (Set.ncard_eq_toFinset_card (jFib c₀) hfin₀).symm
    have hge : ∀ᶠ c in 𝓝 c₀, m ≤ (jFib c).ncard := by
      let e : Fin m ≃ ↥hfin₀.toFinset :=
        (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_fs])).symm
      have hrep : ∀ i : Fin m, ∃ τ : ℍ,
          Quotient.mk sl2Setoid τ = (e i).1 :=
        fun i => Quotient.exists_rep (e i).1
      choose τ hτ using hrep
      have hτ_c : ∀ i : Fin m, jInv (τ i) = c₀ := fun i => by
        have hm : (e i).1 ∈ jFib c₀ := hfin₀.mem_toFinset.mp (e i).2
        rw [← hτ i] at hm; exact hm
      have hτ_sep : ∀ i j : Fin m, i ≠ j →
          ∃ V₁ ∈ 𝓝 (τ i), ∃ V₂ ∈ 𝓝 (τ j),
            ∀ g : SL(2, ℤ), ∀ z₁ ∈ V₁, ∀ z₂ ∈ V₂, g • z₁ ≠ z₂ := by
        intro i j hij
        refine sl2_orbit_sep fun g hg => hij (e.injective (Subtype.ext ?_))
        rw [← hτ i, ← hτ j]
        exact Quotient.sound ⟨g, hg⟩
      let V : Fin m → Set ℍ := fun i =>
        (⋂ (j : Fin m) (h : i ≠ j), (hτ_sep i j h).choose) ∩
        (⋂ (j : Fin m) (h : j ≠ i), (hτ_sep j i h).choose_spec.2.choose)
      have hV_nhds : ∀ i : Fin m, V i ∈ 𝓝 (τ i) := fun i => by
        refine Filter.inter_mem ?_ ?_
        · rw [Filter.iInter_mem]; intro j
          by_cases h : i ≠ j
          · simpa [h] using (hτ_sep i j h).choose_spec.1
          · simp [h]
        · rw [Filter.iInter_mem]; intro j
          by_cases h : j ≠ i
          · simpa [h] using (hτ_sep j i h).choose_spec.2.choose_spec.1
          · simp [h]
      have hV_disj : ∀ i j : Fin m, i ≠ j →
          ∀ g : SL(2, ℤ), ∀ z₁ ∈ V i, ∀ z₂ ∈ V j, g • z₁ ≠ z₂ := by
        intro i j hij g z₁ hz₁ z₂ hz₂
        have h1 : z₁ ∈ (hτ_sep i j hij).choose := (Set.mem_iInter₂.mp hz₁.1) j hij
        have h2 : z₂ ∈ (hτ_sep i j hij).choose_spec.2.choose :=
          (Set.mem_iInter₂.mp hz₂.2) i hij
        exact (hτ_sep i j hij).choose_spec.2.choose_spec.2 g z₁ h1 z₂ h2
      have himg : ∀ i : Fin m, jInv '' V i ∈ 𝓝 c₀ := fun i => by
        rw [← hτ_c i]
        exact uhp_nhds_le_map jInv_mdiff hj_nc (τ i) (V i) (hV_nhds i)
      have hall : (⋂ i : Fin m, jInv '' V i) ∈ 𝓝 c₀ := Filter.iInter_mem.mpr himg
      refine Filter.mem_of_superset hall fun c hc => ?_
      have hpick : ∀ i : Fin m, ∃ z ∈ V i, jInv z = c :=
        fun i => Set.mem_iInter.mp hc i
      choose z hzV hzc using hpick
      let f : Fin m → SL2Orb := fun i => Quotient.mk sl2Setoid (z i)
      have hfinj : Function.Injective f := by
        intro i j hij
        by_contra hne
        obtain ⟨g, hg⟩ := Quotient.exact hij
        exact hV_disj i j hne g (z i) (hzV i) (z j) (hzV j) hg
      have hsub : Set.range f ⊆ jFib c := by
        rintro _ ⟨i, rfl⟩; exact hzc i
      have hcard_r : (Set.range f).ncard = m := by
        rw [Set.ncard_range_of_injective hfinj, Nat.card_fin]
      rw [← hcard_r]
      exact Set.ncard_le_ncard hsub (hfib_fin c)
    have hle : ∀ᶠ c in 𝓝 c₀, (jFib c).ncard ≤ m := by
      by_contra hnot
      have hfreq : ∃ᶠ c in 𝓝 c₀, m + 1 ≤ (jFib c).ncard := by
        rw [Filter.not_eventually] at hnot
        exact hnot.mono fun c hc => Nat.succ_le_of_lt (not_le.mp hc)
      obtain ⟨cn, hcn_tend, hcn_freq⟩ := Filter.frequently_iff_seq_frequently.mp hfreq
      obtain ⟨ψ, hψ_mono, hψ_ge⟩ := Filter.extraction_of_frequently_atTop hcn_freq
      let cs : ℕ → ℂ := fun n => cn (ψ n)
      have hcs_tend : Tendsto cs atTop (𝓝 c₀) := hcn_tend.comp hψ_mono.tendsto_atTop
      have hcs_ge : ∀ n : ℕ, m + 1 ≤ (jFib (cs n)).ncard := hψ_ge
      obtain ⟨Y, _, hY⟩ := hY_bound (‖c₀‖ + 1)
      have hcn_ball : ∀ᶠ n : ℕ in atTop, dist (cs n) c₀ < 1 :=
        hcs_tend.eventually (Metric.ball_mem_nhds c₀ zero_lt_one)
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hcn_ball
      let c' : ℕ → ℂ := fun n => cs (n + N₀)
      have hc'_tend : Tendsto c' atTop (𝓝 c₀) := hcs_tend.comp (tendsto_add_atTop_nat N₀)
      have htuple : ∀ n : ℕ, ∃ z : Fin (m + 1) → fdBox Y,
          (∀ k, jInv (z k).1 = c' n) ∧
          (∀ k₁ k₂, k₁ ≠ k₂ → ∀ g : SL(2, ℤ), g • (z k₁).1 ≠ (z k₂).1) := by
        intro n
        have hfn := hfib_fin (c' n)
        have hge_n : m + 1 ≤ Fintype.card ↥hfn.toFinset := by
          rw [Fintype.card_coe, (Set.ncard_eq_toFinset_card (jFib (c' n)) hfn).symm]
          exact hcs_ge (n + N₀)
        let emb : Fin (m + 1) ↪ ↥hfn.toFinset :=
          (Fin.castLEEmb hge_n).trans (Fintype.equivFin ↥hfn.toFinset).symm.toEmbedding
        have hpt : ∀ k : Fin (m + 1), ∃ w : fdBox Y,
            Quotient.mk sl2Setoid w.1 = (emb k).1 ∧ jInv w.1 = c' n := by
          intro k
          obtain ⟨τ, hτ⟩ := Quotient.exists_rep (emb k).1
          have hτc : jInv τ = c' n := by
            have hm : (emb k).1 ∈ jFib (c' n) := hfn.mem_toFinset.mp (emb k).2
            rwa [← hτ] at hm
          obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd τ
          have hgc : jInv (g • τ) = c' n := by rw [jInv_sl2, hτc]
          have hnorm : ‖jInv (g • τ)‖ ≤ ‖c₀‖ + 1 := by
            rw [hgc]
            have hd : dist (c' n) c₀ < 1 := hN₀ (n + N₀) (Nat.le_add_left _ _)
            rw [dist_eq_norm] at hd
            linarith [norm_sub_norm_le (c' n) c₀]
          have hq1 : Quotient.mk sl2Setoid (g • τ) = Quotient.mk sl2Setoid τ :=
            Quotient.sound ⟨g⁻¹, inv_smul_smul g τ⟩
          exact ⟨⟨g • τ, mem_fdBox_of_mem_fd hg (hY (g • τ) hnorm)⟩, hq1.trans hτ, hgc⟩
        choose w hw_orb hw_c using hpt
        refine ⟨w, hw_c, fun k₁ k₂ hne g hg => hne (emb.injective (Subtype.ext ?_))⟩
        rw [← hw_orb k₁, ← hw_orb k₂]
        exact Quotient.sound ⟨g, hg⟩
      choose z hz_c hz_sep using htuple
      have : CompactSpace (fdBox Y) := isCompact_iff_compactSpace.mp (isCompact_fdBox Y)
      have hKpi : IsCompact (Set.univ : Set (Fin (m + 1) → fdBox Y)) := isCompact_univ
      obtain ⟨w, _, φ, hφ_mono, hφ_tend⟩ := hKpi.tendsto_subseq (fun n => Set.mem_univ (z n))
      have hw_tend : ∀ k : Fin (m + 1),
          Tendsto (fun n => (z (φ n) k).1) atTop (𝓝 (w k).1) := fun k =>
        continuous_subtype_val.continuousAt.tendsto.comp
          ((continuous_apply k).continuousAt.tendsto.comp hφ_tend)
      have hw_c : ∀ k : Fin (m + 1), jInv (w k).1 = c₀ := fun k => by
        have h1 : Tendsto (fun n => jInv (z (φ n) k).1) atTop (𝓝 (jInv (w k).1)) :=
          jInv_mdiff.continuous.continuousAt.tendsto.comp (hw_tend k)
        have h2 : Tendsto (fun n => jInv (z (φ n) k).1) atTop (𝓝 c₀) :=
          (hc'_tend.comp hφ_mono.tendsto_atTop).congr fun n => (hz_c (φ n) k).symm
        exact tendsto_nhds_unique h1 h2
      let qmap : Fin (m + 1) → ↥hfin₀.toFinset := fun k =>
        ⟨Quotient.mk sl2Setoid (w k).1, hfin₀.mem_toFinset.mpr (hw_c k)⟩
      have hlt_card : Fintype.card ↥hfin₀.toFinset < Fintype.card (Fin (m + 1)) := by
        rw [Fintype.card_coe, hcard_fs, Fintype.card_fin]; omega
      obtain ⟨k₁, k₂, hne, hqeq⟩ := Fintype.exists_ne_map_eq_of_card_lt qmap hlt_card
      obtain ⟨g, hg⟩ : ∃ g : SL(2, ℤ), g • (w k₁).1 = (w k₂).1 :=
        Quotient.exact (congrArg Subtype.val hqeq)
      obtain ⟨W, hW, hinj⟩ := jInv_locally_inj (by rw [hw_c k₂]; exact hc₀.1)
        (by rw [hw_c k₂]; exact hc₀.2)
      have ht1 : Tendsto (fun n => g • (z (φ n) k₁).1) atTop (𝓝 (w k₂).1) := by
        rw [← hg]
        exact (continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)).continuousAt.tendsto.comp
          (hw_tend k₁)
      have hev1 := ht1.eventually hW
      have hev2 := (hw_tend k₂).eventually hW
      obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
      have heq_z : g • (z (φ n) k₁).1 = (z (φ n) k₂).1 :=
        hinj _ hn1 _ hn2 (by rw [jInv_sl2, hz_c, hz_c])
      exact hz_sep (φ n) k₁ k₂ hne g heq_z
    exact (hge.and hle).mono fun c ⟨h1, h2⟩ => le_antisymm h2 h1
  -- Show `(jFib c*).ncard = 1` for a large `c* ∈ U₀`.
  obtain ⟨Y₀, _, hY₀_inj⟩ := jInv_inj_atImInfty
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ z ∈ fdBox Y₀, ‖jInv z‖ ≤ B := by
    have hK := (isCompact_fdBox Y₀).image jInv_mdiff.continuous
    obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall 0
    exact ⟨B, fun z hz => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hB ⟨z, hz, rfl⟩⟩
  set M : ℝ := max 1729 (B + 1)
  let cstar : ℂ := (M : ℂ)
  have hcstar_U : cstar ∈ U₀ := by
    have hM : (1729 : ℝ) ≤ M := le_max_left _ _
    refine ⟨?_, ?_⟩
    · exact Complex.ofReal_ne_zero.mpr (by linarith)
    · intro h
      have : (M : ℂ) = ((1728 : ℝ) : ℂ) := by simpa [cstar] using h
      have : M = 1728 := Complex.ofReal_injective this
      linarith
  have hcstar_one : (jFib cstar).ncard = 1 := by
    obtain ⟨τ₀, hτ₀⟩ := hj_surj cstar
    have hsing : jFib cstar = {Quotient.mk sl2Setoid τ₀} := by
      ext x
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hx => ?_, fun hx => by rw [hx]; exact hτ₀⟩
      obtain ⟨τ, rfl⟩ := Quotient.exists_rep x
      have hτc : jInv τ = cstar := hx
      obtain ⟨g₁, hg₁⟩ := ModularGroup.exists_smul_mem_fd τ₀
      obtain ⟨g₂, hg₂⟩ := ModularGroup.exists_smul_mem_fd τ
      have him_gt : ∀ z : ℍ, z ∈ ModularGroup.fd → jInv z = cstar → Y₀ ≤ z.im := by
        intro z hzf hzc
        by_contra hlt
        have hbox : z ∈ fdBox Y₀ := mem_fdBox_of_mem_fd hzf (not_le.mp hlt).le
        have hle : ‖jInv z‖ ≤ B := hB z hbox
        have hnm : ‖cstar‖ = M := by
          rw [Complex.norm_real, Real.norm_of_nonneg (le_trans (by norm_num) (le_max_left 1729 _))]
        rw [hzc, hnm] at hle
        have : B + 1 ≤ M := le_max_right _ _
        linarith
      obtain ⟨k, hk⟩ := hY₀_inj (g₁ • τ₀) (g₂ • τ)
        (him_gt _ hg₁ (by rw [jInv_sl2, hτ₀]))
        (him_gt _ hg₂ (by rw [jInv_sl2, hτc]))
        (by rw [jInv_sl2, jInv_sl2, hτ₀, hτc])
      refine Quotient.sound ⟨g₁⁻¹ * (ModularGroup.T ^ k)⁻¹ * g₂, ?_⟩
      rw [mul_smul, mul_smul, ← hk, inv_smul_smul, inv_smul_smul]
    rw [hsing, Set.ncard_singleton]
  -- Connectedness of `U₀` gives `(jFib c).ncard = 1` for all `c ∈ U₀`.
  have hU_one : ∀ c ∈ U₀, (jFib c).ncard = 1 := by
    let S₁ : Set ℂ := {c ∈ U₀ | (jFib c).ncard = 1}
    let S₂ : Set ℂ := {c ∈ U₀ | (jFib c).ncard ≠ 1}
    have hU_open : IsOpen U₀ := isOpen_ne.inter isOpen_ne
    have hS1_open : IsOpen S₁ := by
      rw [isOpen_iff_mem_nhds]
      rintro c ⟨hcU, hc1⟩
      exact Filter.mem_of_superset (Filter.inter_mem (hU_open.mem_nhds hcU) (hloc_const c hcU))
        fun w ⟨hwU, hw⟩ => ⟨hwU, hw.trans hc1⟩
    have hS2_open : IsOpen S₂ := by
      rw [isOpen_iff_mem_nhds]
      rintro c ⟨hcU, hc1⟩
      exact Filter.mem_of_superset (Filter.inter_mem (hU_open.mem_nhds hcU) (hloc_const c hcU))
        fun w ⟨hwU, hw⟩ => ⟨hwU, fun h1 => hc1 (hw.symm.trans h1)⟩
    intro c hcU
    by_contra hne1
    obtain ⟨w, _, hw1, hw2⟩ := isPreconnected_compl_zero_1728 S₁ S₂ hS1_open hS2_open
      (fun z hz => by
        by_cases h1 : (jFib z).ncard = 1
        · exact Or.inl ⟨hz, h1⟩
        · exact Or.inr ⟨hz, h1⟩)
      ⟨cstar, hcstar_U, ⟨hcstar_U, hcstar_one⟩⟩ ⟨c, hcU, ⟨hcU, hne1⟩⟩
    exact hw2.2 hw1.2
  -- Deduce `∃ g, g • τ₁ = τ₂` for ALL `c = jInv τ₁` (including `0` and `1728`) by open mapping!
  by_contra hno
  push Not at hno
  have hno' : ∀ g : SL(2, ℤ), g • τ₁ ≠ τ₂ := hno
  obtain ⟨V₁, hV₁, V₂, hV₂, hdisj⟩ := sl2_orbit_sep hno'
  set c := jInv τ₁
  have hW₁ : jInv '' V₁ ∈ 𝓝 c := uhp_nhds_le_map jInv_mdiff hj_nc τ₁ V₁ hV₁
  have hW₂ : jInv '' V₂ ∈ 𝓝 c := by
    rw [h]; exact uhp_nhds_le_map jInv_mdiff hj_nc τ₂ V₂ hV₂
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (Filter.inter_mem hW₁ hW₂)
  let sgn : ℝ := if 0 ≤ c.im then 1 else -1
  let c' : ℂ := c + ((sgn * (δ / 2) : ℝ) : ℂ) * Complex.I
  have hc'_dist : dist c' c < δ := by
    rw [dist_eq_norm]
    have hsub : c' - c = ((sgn * (δ / 2) : ℝ) : ℂ) * Complex.I := by simp [c']
    have hsgn : |sgn| = 1 := by
      by_cases hs : 0 ≤ c.im <;> simp [sgn, hs]
    rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, hsgn, one_mul, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ
  have hc'_im : c'.im ≠ 0 := by
    have him : c'.im = c.im + sgn * (δ / 2) := by
      simp [c', Complex.I_re, Complex.I_im]
    rw [him]
    by_cases hs : 0 ≤ c.im
    · simp only [sgn, if_pos hs, one_mul]; linarith [half_pos hδ]
    · simp only [sgn, if_neg hs, neg_one_mul]; linarith [half_pos hδ]
  obtain ⟨⟨z₁, hz₁V, hz₁c⟩, ⟨z₂, hz₂V, hz₂c⟩⟩ := hball hc'_dist
  have hc'_U : c' ∈ U₀ :=
    ⟨fun h0 => hc'_im (by simp [h0]), fun h0 => hc'_im (by rw [h0]; norm_num)⟩
  let q₁ : SL2Orb := Quotient.mk sl2Setoid z₁
  let q₂ : SL2Orb := Quotient.mk sl2Setoid z₂
  have hne_q : q₁ ≠ q₂ := fun heq => by
    obtain ⟨g, hg⟩ := Quotient.exact heq
    exact hdisj g z₁ hz₁V z₂ hz₂V hg
  have hsub : ({q₁, q₂} : Set SL2Orb) ⊆ jFib c' := by
    intro q hq
    rcases hq with rfl | rfl
    · exact hz₁c
    · exact hz₂c
  have h2 : 2 ≤ (jFib c').ncard := by
    have hp : ({q₁, q₂} : Set SL2Orb).ncard = 2 := Set.ncard_pair hne_q
    rw [← hp]
    exact Set.ncard_le_ncard hsub (hfib_fin c')
  rw [hU_one c' hc'_U] at h2
  omega

/-! ## Part 1B.2: `mLambda_gamma2`, `mLambda_eq_iff`, and `Γ(2)` Hauptmodul theorem -/

def cuspRep' : Fin 3 → SL(2, ℤ)
  | 0 => 1
  | 1 => ModularGroup.S
  | 2 => ModularGroup.S * ModularGroup.T * ModularGroup.S

def s3Rep' : Fin 6 → SL(2, ℤ)
  | 0 => 1
  | 1 => ModularGroup.S
  | 2 => ModularGroup.T
  | 3 => ModularGroup.S * ModularGroup.T
  | 4 => ModularGroup.T * ModularGroup.S
  | 5 => ModularGroup.S * ModularGroup.T * ModularGroup.S

section LambdaHauptmodul

variable (mLambda : ℍ → ℂ)
  (hmL_mdiff : MDiff mLambda)
  (hmL_ne0 : ∀ τ : ℍ, mLambda τ ≠ 0)
  (hmL_ne1 : ∀ τ : ℍ, mLambda τ ≠ 1)
  (hmL_S : ∀ τ : ℍ, mLambda (ModularGroup.S • τ) = 1 - mLambda τ)
  (hmL_T : ∀ τ : ℍ, mLambda (ModularGroup.T • τ) = mLambda τ / (mLambda τ - 1))
  (hmL_jRat : ∀ τ : ℍ, jRat (mLambda τ) = jInv τ)
  (hj_surj : Function.Surjective jInv)
  (hG2_ind : ∀ {P : SL(2, ℤ) → Prop},
    (∀ g, g ∈ CongruenceSubgroup.Gamma 2 → P g) ∨ True →
    P 1 →
    P ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩ →
    P (ModularGroup.T ^ 2) →
    P (ModularGroup.T ^ (-2 : ℤ)) →
    P (ModularGroup.S * ModularGroup.T ^ (-2 : ℤ) * (ModularGroup.S)⁻¹) →
    P (ModularGroup.S * ModularGroup.T ^ 2 * (ModularGroup.S)⁻¹) →
    (∀ a b, P a → P b → P (a * b)) →
    ∀ g ∈ CongruenceSubgroup.Gamma 2, P g)
  (hs3_decomp : ∀ g : SL(2, ℤ), ∃ i : Fin 6, ∃ h ∈ CongruenceSubgroup.Gamma 2, g = s3Rep' i * h)
  (hs3_decomp_left : ∀ g : SL(2, ℤ), ∃ i : Fin 6, ∃ h ∈ CongruenceSubgroup.Gamma 2, g = h * s3Rep' i)
  (hs3_uniq : ∀ {i j : Fin 6}, (s3Rep' i)⁻¹ * s3Rep' j ∈ CongruenceSubgroup.Gamma 2 → i = j)

lemma coe_T_zpow_smul' (n : ℤ) (z : ℍ) :
    ((ModularGroup.T ^ n • z : ℍ) : ℂ) = (n : ℂ) + (z : ℂ) := by
  have hT1 : ∀ w : ℍ, ((ModularGroup.T • w : ℍ) : ℂ) = 1 + (w : ℂ) := fun w => by
    rw [UpperHalfPlane.specialLinearGroup_apply]; simp [ModularGroup.T, add_comm]
  have hTinv : ∀ w : ℍ, ((ModularGroup.T⁻¹ • w : ℍ) : ℂ) = -1 + (w : ℂ) := fun w => by
    have := hT1 (ModularGroup.T⁻¹ • w); rw [smul_inv_smul] at this; linear_combination -this
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (k : ℤ) + 1 = 1 + (k : ℤ) by ring, zpow_add, zpow_one, mul_smul, hT1, ih]
    push_cast; ring
  | pred k ih =>
    rw [show -(k : ℤ) - 1 = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one, mul_smul, hTinv, ih]
    push_cast; ring

lemma sl2_smul_continuous (g : SL(2, ℤ)) : Continuous (fun z : ℍ => g • z) :=
  continuous_const_smul (Matrix.SpecialLinearGroup.mapGL ℝ g)

lemma sl2_neg_smul (g : SL(2, ℤ)) (z : ℍ) : (-g) • z = g • z := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  have h00 : ((-g : SL(2, ℤ)).1 0 0 : ℤ) = -g.1 0 0 := rfl
  have h01 : ((-g : SL(2, ℤ)).1 0 1 : ℤ) = -g.1 0 1 := rfl
  have h10 : ((-g : SL(2, ℤ)).1 1 0 : ℤ) = -g.1 1 0 := rfl
  have h11 : ((-g : SL(2, ℤ)).1 1 1 : ℤ) = -g.1 1 1 := rfl
  simp only [h00, h01, h10, h11, map_neg, ofReal_neg]
  rw [show (-(((algebraMap ℤ ℝ) (g.1 0 0) : ℝ) : ℂ)) * (z : ℂ) +
        -(((algebraMap ℤ ℝ) (g.1 0 1) : ℝ) : ℂ) =
      -((((algebraMap ℤ ℝ) (g.1 0 0) : ℝ) : ℂ) * (z : ℂ) +
        (((algebraMap ℤ ℝ) (g.1 0 1) : ℝ) : ℂ)) by ring,
    show (-(((algebraMap ℤ ℝ) (g.1 1 0) : ℝ) : ℂ)) * (z : ℂ) +
        -(((algebraMap ℤ ℝ) (g.1 1 1) : ℝ) : ℂ) =
      -((((algebraMap ℤ ℝ) (g.1 1 0) : ℝ) : ℂ) * (z : ℂ) +
        (((algebraMap ℤ ℝ) (g.1 1 1) : ℝ) : ℂ)) by ring,
    neg_div_neg_eq]

include hmL_ne1 hmL_S hmL_T hG2_ind in
lemma mLambda_gamma2 {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma 2) (τ : ℍ) :
    mLambda (g • τ) = mLambda τ := by
  have hT2 : ∀ z : ℍ, mLambda ((ModularGroup.T ^ 2) • z) = mLambda z := fun z => by
    rw [sq, mul_smul, hmL_T, hmL_T]
    have h1 : mLambda z - 1 ≠ 0 := sub_ne_zero.mpr (hmL_ne1 z)
    field_simp
    ring
  have hTm2 : ∀ z : ℍ, mLambda ((ModularGroup.T ^ (-2 : ℤ)) • z) = mLambda z := fun z => by
    have ht := hT2 ((ModularGroup.T ^ (-2 : ℤ)) • z)
    have hmul : (ModularGroup.T ^ 2) • ((ModularGroup.T ^ (-2 : ℤ)) • z) = z := by
      have hg1 : ModularGroup.T ^ (2 : ℤ) * ModularGroup.T ^ (-2 : ℤ) = 1 := by group
      change (ModularGroup.T ^ (2 : ℤ)) • ((ModularGroup.T ^ (-2 : ℤ)) • z) = z
      rw [← mul_smul, hg1, one_smul]
    rw [hmul] at ht; exact ht.symm
  have hSinv : ∀ z : ℍ, (ModularGroup.S)⁻¹ • z = ModularGroup.S • z := fun z => by
    have hneg : (ModularGroup.S)⁻¹ = -ModularGroup.S := by
      have hm : ((ModularGroup.S)⁻¹ : SL(2, ℤ)).1 = !![0, 1; -1, 0] := by
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        ext i j; fin_cases i <;> fin_cases j <;> rfl
      ext i j; rw [hm]; fin_cases i <;> fin_cases j <;> rfl
    rw [hneg, sl2_neg_smul]
  let m1 : SL(2, ℤ) := ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩
  have hm1 : ∀ z : ℍ, m1 • z = z := fun z => by
    have hneg : m1 = -(1 : SL(2, ℤ)) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hneg, sl2_neg_smul, one_smul]
  exact hG2_ind (P := fun γ => ∀ z : ℍ, mLambda (γ • z) = mLambda z) (Or.inr trivial)
    (fun z => by simp)
    (fun z => by rw [hm1])
    hT2 hTm2
    (fun z => by rw [mul_smul, mul_smul, hSinv, hmL_S, hTm2, hmL_S]; ring)
    (fun z => by rw [mul_smul, mul_smul, hSinv, hmL_S, hT2, hmL_S]; ring)
    (fun a b ha hb z => by rw [mul_smul, ha, hb])
    g hg τ

include hmL_ne0 hmL_ne1 hmL_S hmL_T in
lemma mLambda_s3Rep (i : Fin 6) (τ : ℍ) :
    mLambda (s3Rep' i • τ) =
      match i with
      | 0 => mLambda τ
      | 1 => 1 - mLambda τ
      | 2 => mLambda τ / (mLambda τ - 1)
      | 3 => 1 / (1 - mLambda τ)
      | 4 => (mLambda τ - 1) / mLambda τ
      | 5 => 1 / mLambda τ := by
  have h0 : mLambda τ ≠ 0 := hmL_ne0 τ
  have h1 : mLambda τ - 1 ≠ 0 := sub_ne_zero.mpr (hmL_ne1 τ)
  have h1' : 1 - mLambda τ ≠ 0 := sub_ne_zero.mpr (hmL_ne1 τ).symm
  fin_cases i
  · exact congrArg mLambda (one_smul _ τ)
  · exact hmL_S τ
  · exact hmL_T τ
  · change mLambda ((ModularGroup.S * ModularGroup.T) • τ) = _
    rw [mul_smul, hmL_S, hmL_T]; field_simp; ring
  · change mLambda ((ModularGroup.T * ModularGroup.S) • τ) = _
    rw [mul_smul, hmL_T, hmL_S]
    have h1s : 1 - mLambda τ - 1 = -mLambda τ := by ring
    rw [h1s]; field_simp; ring
  · change mLambda ((ModularGroup.S * ModularGroup.T * ModularGroup.S) • τ) = _
    rw [mul_smul, mul_smul, hmL_S, hmL_T, hmL_S]
    have h1s : 1 - mLambda τ - 1 = -mLambda τ := by ring
    rw [h1s]; field_simp; ring

include hmL_ne0 hmL_ne1 hmL_S hmL_T in
lemma mLambda_cuspRep (c : Fin 3) (τ : ℍ) :
    mLambda (cuspRep' c • τ) =
      match c with
      | 0 => mLambda τ
      | 1 => 1 - mLambda τ
      | 2 => 1 / mLambda τ := by
  fin_cases c
  · exact mLambda_s3Rep mLambda hmL_ne0 hmL_ne1 hmL_S hmL_T 0 τ
  · exact mLambda_s3Rep mLambda hmL_ne0 hmL_ne1 hmL_S hmL_T 1 τ
  · exact mLambda_s3Rep mLambda hmL_ne0 hmL_ne1 hmL_S hmL_T 5 τ

lemma mem_Gamma2_iff_p1b (g : SL(2, ℤ)) :
    g ∈ CongruenceSubgroup.Gamma 2 ↔ g.1 0 0 % 2 = 1 ∧ g.1 0 1 % 2 = 0 ∧ g.1 1 0 % 2 = 0 ∧ g.1 1 1 % 2 = 1 := by
  rw [Gamma_mem]
  have h1 : ∀ n : ℤ, (n : ZMod 2) = 1 ↔ n % 2 = 1 := fun n => by
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by rfl, ZMod.intCast_eq_intCast_iff']; omega
  have h0 : ∀ n : ℤ, (n : ZMod 2) = 0 ↔ n % 2 = 0 := fun n => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
  simp only [h1, h0]

lemma s3Rep'_mat (i : Fin 6) : (s3Rep' i).1 =
    match i with
    | 0 => !![1, 0; 0, 1]
    | 1 => !![0, -1; 1, 0]
    | 2 => !![1, 1; 0, 1]
    | 3 => !![0, -1; 1, 1]
    | 4 => !![1, -1; 1, 0]
    | 5 => !![-1, 0; 1, -1] := by
  fin_cases i
  · ext r c; fin_cases r <;> fin_cases c <;> rfl
  · rfl
  · rfl
  · change ModularGroup.S.1 * ModularGroup.T.1 = _
    ext r c; fin_cases r <;> fin_cases c <;> simp [ModularGroup.S, ModularGroup.T]
  · change ModularGroup.T.1 * ModularGroup.S.1 = _
    ext r c; fin_cases r <;> fin_cases c <;> simp [ModularGroup.S, ModularGroup.T]
  · change ModularGroup.S.1 * ModularGroup.T.1 * ModularGroup.S.1 = _
    ext r c; fin_cases r <;> fin_cases c <;> simp [ModularGroup.S, ModularGroup.T]

lemma s3Rep'_inv_mat (i : Fin 6) : ((s3Rep' i)⁻¹ : SL(2, ℤ)).1 =
    match i with
    | 0 => !![1, 0; 0, 1]
    | 1 => !![0, 1; -1, 0]
    | 2 => !![1, -1; 0, 1]
    | 3 => !![1, 1; -1, 0]
    | 4 => !![0, 1; -1, 1]
    | 5 => !![-1, 0; -1, -1] := by
  have hinv : ((s3Rep' i)⁻¹ : SL(2, ℤ)).1 =
      !![(s3Rep' i).1 1 1, -(s3Rep' i).1 0 1; -(s3Rep' i).1 1 0, (s3Rep' i).1 0 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rw [hinv, s3Rep'_mat i]
  fin_cases i <;> (ext r c; fin_cases r <;> fin_cases c <;> simp)

lemma st_pow_mat (k : Fin 3) : ((ModularGroup.S * ModularGroup.T) ^ (k.val : ℕ)).1 =
    match k with
    | 0 => !![1, 0; 0, 1]
    | 1 => !![0, -1; 1, 1]
    | 2 => !![-1, -1; 1, 0] := by
  fin_cases k
  · ext r c; fin_cases r <;> fin_cases c <;> rfl
  · change ((ModularGroup.S * ModularGroup.T) ^ (1 : ℕ)).1 = !![0, -1; 1, 1]
    rw [pow_one]; exact s3Rep'_mat 3
  · have h2 : ((ModularGroup.S * ModularGroup.T) ^ (2 : ℕ)).1 =
        (s3Rep' 3).1 * (s3Rep' 3).1 := by rw [sq]; rfl
    rw [h2, s3Rep'_mat 3]
    ext r c; fin_cases r <;> fin_cases c <;> simp

lemma s3_mul_S_mem_Gamma2 {i j : Fin 6}
    (h : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 4) ∨
         (i = 4 ∧ j = 2) ∨ (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3)) :
    (s3Rep' j)⁻¹ * s3Rep' i * ModularGroup.S ∈ CongruenceSubgroup.Gamma 2 := by
  have check : ∀ a b : Fin 6,
      ((s3Rep' b)⁻¹ * s3Rep' a * ModularGroup.S).1 =
        ((s3Rep' b)⁻¹ : SL(2, ℤ)).1 * (s3Rep' a).1 * !![0, -1; 1, 0] := fun _ _ => rfl
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · rw [mem_Gamma2_iff_p1b, check, s3Rep'_inv_mat, s3Rep'_mat]; simp

lemma s3_mul_ST_mem_Gamma2 {i j : Fin 6}
    (h : (i ∈ ({0, 3, 4} : Finset (Fin 6)) ∧ j ∈ ({0, 3, 4} : Finset (Fin 6))) ∨
         (i ∈ ({1, 2, 5} : Finset (Fin 6)) ∧ j ∈ ({1, 2, 5} : Finset (Fin 6)))) :
    ∃ k : Fin 3,
      (s3Rep' j)⁻¹ * s3Rep' i * (ModularGroup.S * ModularGroup.T) ^ (k.val : ℕ) ∈
        CongruenceSubgroup.Gamma 2 := by
  have hchk : ∀ (A B C : Matrix (Fin 2) (Fin 2) ℤ),
      (A * B * C) 0 0 % 2 = 1 ∧ (A * B * C) 0 1 % 2 = 0 ∧
      (A * B * C) 1 0 % 2 = 0 ∧ (A * B * C) 1 1 % 2 = 1 ↔
      ((A 0 0 * B 0 0 + A 0 1 * B 1 0) * C 0 0 +
        (A 0 0 * B 0 1 + A 0 1 * B 1 1) * C 1 0) % 2 = 1 ∧
      ((A 0 0 * B 0 0 + A 0 1 * B 1 0) * C 0 1 +
        (A 0 0 * B 0 1 + A 0 1 * B 1 1) * C 1 1) % 2 = 0 ∧
      ((A 1 0 * B 0 0 + A 1 1 * B 1 0) * C 0 0 +
        (A 1 0 * B 0 1 + A 1 1 * B 1 1) * C 1 0) % 2 = 0 ∧
      ((A 1 0 * B 0 0 + A 1 1 * B 1 0) * C 0 1 +
        (A 1 0 * B 0 1 + A 1 1 * B 1 1) * C 1 1) % 2 = 1 := fun A B C => by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hgo : ∀ (a b : Fin 6) (k : Fin 3),
      (let A := ((s3Rep' b)⁻¹ : SL(2, ℤ)).1
       let B := (s3Rep' a).1
       let C := ((ModularGroup.S * ModularGroup.T) ^ (k.val : ℕ)).1
       ((A 0 0 * B 0 0 + A 0 1 * B 1 0) * C 0 0 +
         (A 0 0 * B 0 1 + A 0 1 * B 1 1) * C 1 0) % 2 = 1 ∧
       ((A 0 0 * B 0 0 + A 0 1 * B 1 0) * C 0 1 +
         (A 0 0 * B 0 1 + A 0 1 * B 1 1) * C 1 1) % 2 = 0 ∧
       ((A 1 0 * B 0 0 + A 1 1 * B 1 0) * C 0 0 +
         (A 1 0 * B 0 1 + A 1 1 * B 1 1) * C 1 0) % 2 = 0 ∧
       ((A 1 0 * B 0 0 + A 1 1 * B 1 0) * C 0 1 +
         (A 1 0 * B 0 1 + A 1 1 * B 1 1) * C 1 1) % 2 = 1) →
      (s3Rep' b)⁻¹ * s3Rep' a * (ModularGroup.S * ModularGroup.T) ^ (k.val : ℕ) ∈
        CongruenceSubgroup.Gamma 2 := fun a b k hm =>
    (mem_Gamma2_iff_p1b _).mpr ((hchk _ _ _).mpr hm)
  fin_cases i <;> fin_cases j <;> simp at h
  · exact ⟨0, by simp⟩
  · exact ⟨1, hgo 0 3 1 (by dsimp only; rw [s3Rep'_inv_mat, s3Rep'_mat, st_pow_mat]; simp)⟩
  · exact ⟨2, hgo 0 4 2 (by dsimp only; rw [s3Rep'_inv_mat, s3Rep'_mat, st_pow_mat]; simp)⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, hgo 1 2 1 (by dsimp only; rw [s3Rep'_inv_mat, s3Rep'_mat, st_pow_mat]; simp)⟩
  · exact ⟨2, hgo 1 5 2 (by dsimp only; rw [s3Rep'_inv_mat, s3Rep'_mat, st_pow_mat]; simp)⟩
  · exact ⟨2, hgo 2 1 2 (by dsimp only; rw [s3Rep'_inv_mat, s3Rep'_mat, st_pow_mat]; simp)⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, hgo 2 5 1 (by dsimp only; rw [s3Rep'_inv_mat, s3Rep'_mat, st_pow_mat]; simp)⟩
  · exact ⟨2, hgo 3 0 2 (by dsimp only; rw [s3Rep'_inv_mat, s3Rep'_mat, st_pow_mat]; simp)⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, hgo 3 4 1 (by dsimp only; rw [s3Rep'_inv_mat, s3Rep'_mat, st_pow_mat]; simp)⟩
  · exact ⟨1, hgo 4 0 1 (by dsimp only; rw [s3Rep'_inv_mat, s3Rep'_mat, st_pow_mat]; simp)⟩
  · exact ⟨2, hgo 4 3 2 (by dsimp only; rw [s3Rep'_inv_mat, s3Rep'_mat, st_pow_mat]; simp)⟩
  · exact ⟨0, by simp⟩
  · exact ⟨1, hgo 5 1 1 (by dsimp only; rw [s3Rep'_inv_mat, s3Rep'_mat, st_pow_mat]; simp)⟩
  · exact ⟨2, hgo 5 2 2 (by dsimp only; rw [s3Rep'_inv_mat, s3Rep'_mat, st_pow_mat]; simp)⟩
  · exact ⟨0, by simp⟩

include hmL_ne0 hmL_ne1 hmL_S hmL_T hmL_jRat hj_surj hG2_ind hs3_decomp in
theorem mLambda_eq_iff {τ₁ τ₂ : ℍ} :
    mLambda τ₁ = mLambda τ₂ ↔ ∃ g ∈ CongruenceSubgroup.Gamma 2, g • τ₁ = τ₂ := by
  refine ⟨fun h => ?_, fun ⟨g, hg, hτ⟩ => by rw [← hτ, mLambda_gamma2 mLambda hmL_ne1 hmL_S hmL_T hG2_ind hg]⟩
  have hj : jInv τ₁ = jInv τ₂ := by rw [← hmL_jRat τ₁, ← hmL_jRat τ₂, h]
  have hG2_norm : ∀ {a : SL(2, ℤ)}, a ∈ CongruenceSubgroup.Gamma 2 → ∀ b : SL(2, ℤ), b * a * b⁻¹ ∈ CongruenceSubgroup.Gamma 2 := by
    intro a ha b
    rw [Gamma_mem'] at ha ⊢
    simpa [map_mul, map_inv] using congrArg (fun x => (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) b) * x *
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) b)⁻¹) ha
  by_cases hj1728 : jInv τ₁ = 1728
  · have hSI : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I :=
      ModularGroup.stabilizer_I.mpr (by simp)
    have hmI : mLambda UpperHalfPlane.I = 1 / 2 := by
      have hs := hmL_S UpperHalfPlane.I
      rw [hSI] at hs
      linear_combination hs / 2
    have hjI : jInv UpperHalfPlane.I = 1728 := by
      rw [← hmL_jRat UpperHalfPlane.I, hmI]; simp [jRat]; norm_num
    obtain ⟨g₁, rfl⟩ := jInv_injective hj_surj (hjI.trans hj1728.symm)
    obtain ⟨g₂, rfl⟩ := jInv_injective hj_surj (hjI.trans (hj.symm.trans hj1728).symm)
    obtain ⟨i₁, h₁, hh₁, rfl⟩ := hs3_decomp g₁
    obtain ⟨i₂, h₂, hh₂, rfl⟩ := hs3_decomp g₂
    have hhi : ∀ (i : Fin 6) (k : SL(2, ℤ)), k ∈ CongruenceSubgroup.Gamma 2 →
        mLambda ((s3Rep' i * k) • UpperHalfPlane.I) = mLambda (s3Rep' i • UpperHalfPlane.I) := by
      intro i k hk
      have hconj : s3Rep' i * k * (s3Rep' i)⁻¹ ∈ CongruenceSubgroup.Gamma 2 := hG2_norm hk (s3Rep' i)
      have heq : (s3Rep' i * k) • UpperHalfPlane.I =
          (s3Rep' i * k * (s3Rep' i)⁻¹) • (s3Rep' i • UpperHalfPlane.I) := by
        simp [mul_smul]
      rw [heq, mLambda_gamma2 mLambda hmL_ne1 hmL_S hmL_T hG2_ind hconj]
    rw [hhi i₁ h₁ hh₁, hhi i₂ h₂ hh₂,
      mLambda_s3Rep mLambda hmL_ne0 hmL_ne1 hmL_S hmL_T i₁,
      mLambda_s3Rep mLambda hmL_ne0 hmL_ne1 hmL_S hmL_T i₂, hmI] at h
    by_cases hij : i₁ = i₂
    · subst hij
      refine ⟨(s3Rep' i₁ * h₂) * (s3Rep' i₁ * h₁)⁻¹, ?_, by simp [mul_smul]⟩
      have : s3Rep' i₁ * h₂ * (s3Rep' i₁ * h₁)⁻¹ =
          s3Rep' i₁ * (h₂ * h₁⁻¹) * (s3Rep' i₁)⁻¹ := by group
      rw [this]; exact hG2_norm (mul_mem hh₂ (inv_mem hh₁)) (s3Rep' i₁)
    · have hpair : (i₁ = 0 ∧ i₂ = 1) ∨ (i₁ = 1 ∧ i₂ = 0) ∨ (i₁ = 2 ∧ i₂ = 4) ∨
          (i₁ = 4 ∧ i₂ = 2) ∨ (i₁ = 3 ∧ i₂ = 5) ∨ (i₁ = 5 ∧ i₂ = 3) := by
        fin_cases i₁ <;> fin_cases i₂ <;>
          first | exact absurd rfl hij | (norm_num at h; done) | simp
      have hmem := s3_mul_S_mem_Gamma2 hpair
      let γ' : SL(2, ℤ) := s3Rep' i₂ * h₂ * ModularGroup.S * (s3Rep' i₁ * h₁)⁻¹
      have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma 2 := by
        have hf : γ' = s3Rep' i₂ * (h₂ *
            (ModularGroup.S * h₁⁻¹ * ModularGroup.S⁻¹) *
            (ModularGroup.S * (s3Rep' i₁)⁻¹ * s3Rep' i₂)) * (s3Rep' i₂)⁻¹ := by
          simp only [γ']; group
        rw [hf]
        refine hG2_norm (mul_mem (mul_mem hh₂ (hG2_norm (inv_mem hh₁) ModularGroup.S)) ?_)
          (s3Rep' i₂)
        have hS2 : ModularGroup.S * ModularGroup.S ∈ CongruenceSubgroup.Gamma 2 := by
          have hm : (ModularGroup.S * ModularGroup.S).1 = !![-1, 0; 0, -1] := by
            change ModularGroup.S.1 * ModularGroup.S.1 = _
            ext r c; fin_cases r <;> fin_cases c <;> simp [ModularGroup.S]
          rw [mem_Gamma2_iff_p1b, hm]; simp
        have hrew : ModularGroup.S * (s3Rep' i₁)⁻¹ * s3Rep' i₂ =
            (ModularGroup.S * ModularGroup.S) *
              ((s3Rep' i₂)⁻¹ * s3Rep' i₁ * ModularGroup.S)⁻¹ := by group
        rw [hrew]
        exact mul_mem hS2 (inv_mem hmem)
      refine ⟨γ', hγ'_mem, ?_⟩
      simp only [γ', mul_smul, _root_.mul_inv_rev, inv_smul_smul, hSI]
  · by_cases hj0 : jInv τ₁ = 0
    · let u : SL(2, ℤ) := ModularGroup.S * ModularGroup.T
      let rho : ℍ := ⟨(-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I, by
        have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
        simp only [add_im, mul_im, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im,
          neg_im, one_im, div_ofNat_im, neg_zero, zero_div, mul_one, mul_zero, add_zero, zero_add]
        linarith⟩
      have huρ : u • rho = rho := by
        apply UpperHalfPlane.ext
        rw [UpperHalfPlane.coe_specialLinearGroup_apply]
        have hu_m : u.1 = !![0, -1; 1, 1] := s3Rep'_mat 3
        have h00 : u.1 0 0 = 0 := by rw [hu_m]; rfl
        have h01 : u.1 0 1 = -1 := by rw [hu_m]; rfl
        have h10 : u.1 1 0 = 1 := by rw [hu_m]; rfl
        have h11 : u.1 1 1 = 1 := by rw [hu_m]; rfl
        simp only [h00, h01, h10, h11, map_zero, map_neg, map_one, ofReal_zero, ofReal_neg,
          ofReal_one, zero_mul, zero_add, one_mul]
        have hr : (rho : ℂ) ^ 2 + (rho : ℂ) + 1 = 0 := by
          have hs3 : (((Real.sqrt 3 : ℝ) : ℂ)) ^ 2 = 3 := by
            norm_cast; exact Real.sq_sqrt (by norm_num)
          have hrc : (rho : ℂ) = -1 / 2 + ((Real.sqrt 3 : ℝ) : ℂ) / 2 * Complex.I := by
            simp only [rho, ofReal_div, ofReal_ofNat]
          rw [hrc]
          calc (-1 / 2 + ↑(Real.sqrt 3) / 2 * Complex.I) ^ 2 +
                (-1 / 2 + ↑(Real.sqrt 3) / 2 * Complex.I) + 1
              = (3 + ↑(Real.sqrt 3) ^ 2 * Complex.I ^ 2) / 4 := by ring
            _ = 0 := by rw [hs3, Complex.I_sq]; norm_num
        have h1r : (rho : ℂ) + 1 ≠ 0 := fun h0 => by
          have him0 := congrArg Complex.im h0
          have hi : (0 : ℝ) < (rho : ℂ).im := rho.2
          simp only [add_im, one_im, add_zero, zero_im] at him0; linarith
        rw [div_eq_iff h1r]
        linear_combination -hr
      have hu_pow : ∀ k : ℕ, (u ^ k) • rho = rho := fun k => by
        induction k with
        | zero => simp
        | succ n ih => rw [pow_succ', mul_smul, ih, huρ]
      set w := mLambda rho
      have hw_eq : w ^ 2 - w + 1 = 0 := by
        have hs : mLambda (s3Rep' 3 • rho) = w := by
          change mLambda (u • rho) = w; rw [huρ]
        rw [mLambda_s3Rep mLambda hmL_ne0 hmL_ne1 hmL_S hmL_T 3] at hs
        have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr (hmL_ne1 rho).symm
        change 1 / (1 - w) = w at hs
        rw [div_eq_iff h1w] at hs
        linear_combination hs
      have hjρ : jInv rho = 0 := by
        rw [← hmL_jRat rho]
        have h0 : 1 - mLambda rho + mLambda rho ^ 2 = 0 := by linear_combination hw_eq
        simp [jRat, h0]
      obtain ⟨g₁, rfl⟩ := jInv_injective hj_surj (hjρ.trans hj0.symm)
      obtain ⟨g₂, rfl⟩ := jInv_injective hj_surj (hjρ.trans (hj.symm.trans hj0).symm)
      obtain ⟨i₁, h₁, hh₁, rfl⟩ := hs3_decomp g₁
      obtain ⟨i₂, h₂, hh₂, rfl⟩ := hs3_decomp g₂
      have hhi : ∀ (i : Fin 6) (k : SL(2, ℤ)), k ∈ CongruenceSubgroup.Gamma 2 →
          mLambda ((s3Rep' i * k) • rho) = mLambda (s3Rep' i • rho) := by
        intro i k hk
        have hconj : s3Rep' i * k * (s3Rep' i)⁻¹ ∈ CongruenceSubgroup.Gamma 2 := hG2_norm hk (s3Rep' i)
        have heq : (s3Rep' i * k) • rho =
            (s3Rep' i * k * (s3Rep' i)⁻¹) • (s3Rep' i • rho) := by simp [mul_smul]
        rw [heq, mLambda_gamma2 mLambda hmL_ne1 hmL_S hmL_T hG2_ind hconj]
      have hval : ∀ i : Fin 6, mLambda (s3Rep' i • rho) =
          if i ∈ ({0, 3, 4} : Finset (Fin 6)) then w else 1 - w := by
        have hw0 : w ≠ 0 := hmL_ne0 rho
        have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr (hmL_ne1 rho)
        have hw1' : 1 - w ≠ 0 := sub_ne_zero.mpr (hmL_ne1 rho).symm
        intro i
        rw [mLambda_s3Rep mLambda hmL_ne0 hmL_ne1 hmL_S hmL_T i]
        change (match i with
          | 0 => w | 1 => 1 - w | 2 => w / (w - 1)
          | 3 => 1 / (1 - w) | 4 => (w - 1) / w | 5 => 1 / w) = _
        fin_cases i <;> simp
        · field_simp; linear_combination hw_eq
        · field_simp; linear_combination hw_eq
        · field_simp; linear_combination -hw_eq
        · field_simp; linear_combination hw_eq
      rw [hhi i₁ h₁ hh₁, hhi i₂ h₂ hh₂, hval i₁, hval i₂] at h
      have hw_ne : w ≠ 1 - w := fun heq => by
        have hw2 : w = 1 / 2 := by linear_combination heq / 2
        rw [hw2] at hw_eq; norm_num at hw_eq
      have hsame : (i₁ ∈ ({0, 3, 4} : Finset (Fin 6)) ∧ i₂ ∈ ({0, 3, 4} : Finset (Fin 6))) ∨
          (i₁ ∈ ({1, 2, 5} : Finset (Fin 6)) ∧ i₂ ∈ ({1, 2, 5} : Finset (Fin 6))) := by
        by_cases h1 : i₁ ∈ ({0, 3, 4} : Finset (Fin 6)) <;>
        by_cases h2 : i₂ ∈ ({0, 3, 4} : Finset (Fin 6))
        · exact Or.inl ⟨h1, h2⟩
        · simp [h1, h2] at h; exact absurd h hw_ne
        · simp [h1, h2] at h; exact absurd h.symm hw_ne
        · refine Or.inr ⟨?_, ?_⟩
          · fin_cases i₁ <;> simp at h1 ⊢
          · fin_cases i₂ <;> simp at h2 ⊢
      obtain ⟨k, hk⟩ := s3_mul_ST_mem_Gamma2 hsame
      let γ' : SL(2, ℤ) := s3Rep' i₂ * h₂ * (u ^ (k.val : ℕ))⁻¹ * (s3Rep' i₁ * h₁)⁻¹
      have hγ'_mem : γ' ∈ CongruenceSubgroup.Gamma 2 := by
        have hf : γ' = s3Rep' i₂ * (h₂ *
            ((u ^ (k.val : ℕ))⁻¹ * h₁⁻¹ * ((u ^ (k.val : ℕ))⁻¹)⁻¹) *
            ((s3Rep' i₂)⁻¹ * s3Rep' i₁ * u ^ (k.val : ℕ))⁻¹) * (s3Rep' i₂)⁻¹ := by
          simp only [γ']; group
        rw [hf]
        exact hG2_norm (mul_mem (mul_mem hh₂ (hG2_norm (inv_mem hh₁) _)) (inv_mem hk))
          (s3Rep' i₂)
      have hu_inv : (u ^ (k.val : ℕ))⁻¹ • rho = rho := by
        have := congrArg ((u ^ (k.val : ℕ))⁻¹ • ·) (hu_pow k.val)
        simpa using this.symm
      refine ⟨γ', hγ'_mem, ?_⟩
      simp only [γ', mul_smul, _root_.mul_inv_rev, inv_smul_smul, hu_inv]
    · obtain ⟨g, rfl⟩ := jInv_injective hj_surj hj
      obtain ⟨i, h₀, hh₀, rfl⟩ := hs3_decomp g
      have hconj : s3Rep' i * h₀ * (s3Rep' i)⁻¹ ∈ CongruenceSubgroup.Gamma 2 := hG2_norm hh₀ (s3Rep' i)
      have heq : (s3Rep' i * h₀) • τ₁ =
          (s3Rep' i * h₀ * (s3Rep' i)⁻¹) • (s3Rep' i • τ₁) := by simp [mul_smul]
      rw [heq, mLambda_gamma2 mLambda hmL_ne1 hmL_S hmL_T hG2_ind hconj,
        mLambda_s3Rep mLambda hmL_ne0 hmL_ne1 hmL_S hmL_T i] at h
      set w := mLambda τ₁
      have hw0 : w ≠ 0 := hmL_ne0 τ₁
      have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr (hmL_ne1 τ₁)
      have hw1' : 1 - w ≠ 0 := sub_ne_zero.mpr (hmL_ne1 τ₁).symm
      have hi0 : i = 0 := by
        fin_cases i
        · rfl
        · exfalso; apply hj1728; rw [← hmL_jRat τ₁]
          have hw : mLambda τ₁ = 1 / 2 := by change w = 1 - w at h; linear_combination h / 2
          rw [hw]; simp [jRat]; norm_num
        · exfalso; apply hj1728; rw [← hmL_jRat τ₁]
          change w = w / (w - 1) at h
          have : w * (w - 2) = 0 := by
            have := (eq_div_iff hw1).mp h; linear_combination this
          have hw2 : mLambda τ₁ = 2 := sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hw0)
          rw [hw2]; simp [jRat]; norm_num
        · exfalso; apply hj0; rw [← hmL_jRat τ₁]
          change w = 1 / (1 - w) at h
          have hw : 1 - mLambda τ₁ + mLambda τ₁ ^ 2 = 0 := by
            have := (eq_div_iff hw1').mp h; linear_combination -this
          simp [jRat, hw]
        · exfalso; apply hj0; rw [← hmL_jRat τ₁]
          change w = (w - 1) / w at h
          have hw : 1 - mLambda τ₁ + mLambda τ₁ ^ 2 = 0 := by
            have := (eq_div_iff hw0).mp h; linear_combination this
          simp [jRat, hw]
        · exfalso; apply hj1728; rw [← hmL_jRat τ₁]
          change w = 1 / w at h
          have : (w - 1) * (w + 1) = 0 := by
            have := (eq_div_iff hw0).mp h; linear_combination this
          have hwm1 : mLambda τ₁ = -1 :=
            eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp this).resolve_left hw1)
          rw [hwm1]; simp [jRat]; norm_num
      subst hi0
      exact ⟨h₀, hh₀, by simp [s3Rep']⟩

/-! ## Part 1B.3: `Γ(2)` boundedness implies constant & Hauptmodul polynomial representation -/

def qHalf' (τ : ℍ) : ℂ := cexp (↑π * Complex.I * (τ : ℂ))

lemma qHalf'_eq_qParam2 (z : ℂ) :
    Function.Periodic.qParam 2 z = cexp (↑π * Complex.I * z) := by
  simp only [Function.Periodic.qParam, ofReal_ofNat]
  congr 1
  ring

include hs3_decomp_left hs3_uniq in
lemma gamma2_const_of_bdd
    (hcusp_T : ∀ g : SL(2, ℤ), ∃ c : Fin 3, ∃ e : Fin 2, ∃ h ∈ CongruenceSubgroup.Gamma 2,
      g = h * cuspRep' c * ModularGroup.T ^ (e.val : ℕ))
    {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ g ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ, f (g • τ) = f τ)
    (hbdd : ∀ c : Fin 3, IsBoundedAtImInfty (fun τ => f (cuspRep' c • τ))) :
    ∃ C : ℂ, ∀ τ : ℍ, f τ = C := by
  have hs3_bdd : ∀ i : Fin 6, IsBoundedAtImInfty (fun τ => f (s3Rep' i • τ)) := by
    intro i
    obtain ⟨c, e, h, hh, heq⟩ := hcusp_T (s3Rep' i)
    obtain ⟨M, A, hMA⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp (hbdd c)
    refine UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨M, A, fun τ hτ => ?_⟩
    have hsm : f (s3Rep' i • τ) = f (cuspRep' c • ((ModularGroup.T ^ (e.val : ℕ)) • τ)) := by
      rw [heq, mul_smul, mul_smul, hinv h hh]
    have him : ((ModularGroup.T ^ (e.val : ℕ)) • τ).im = τ.im := by
      have : (ModularGroup.T ^ (e.val : ℕ)) = ModularGroup.T ^ (e.val : ℤ) :=
        (zpow_natCast _ _).symm
      rw [this, ModularGroup.im_T_zpow_smul]
    rw [hsm]
    exact hMA _ (by rwa [him])
  have hper2 : Function.Periodic (f ∘ ofComplex) 2 := by
    intro z
    by_cases hz : 0 < z.im
    · have hz2 : 0 < (z + 2).im := by simpa using hz
      let τ : ℍ := ⟨z, hz⟩
      have hT2_mem : ModularGroup.T ^ 2 ∈ CongruenceSubgroup.Gamma 2 := by
        have hT2m : (ModularGroup.T ^ 2).1 = !![1, 2; 0, 1] := by
          rw [sq]; change ModularGroup.T.1 * ModularGroup.T.1 = _
          ext r c; fin_cases r <;> fin_cases c <;> simp [ModularGroup.T]
        rw [mem_Gamma2_iff_p1b, hT2m]; simp
      have hT2 : ((ModularGroup.T ^ 2 • τ : ℍ) : ℂ) = z + 2 := by
        change ((ModularGroup.T ^ (2 : ℤ) • τ : ℍ) : ℂ) = z + 2
        rw [coe_T_zpow_smul']; simp [τ, add_comm]
      have hof : ofComplex (z + 2) = ModularGroup.T ^ 2 • τ := by
        rw [← hT2, ofComplex_apply]
      change f (ofComplex (z + 2)) = f (ofComplex z)
      rw [hof, ofComplex_apply_of_im_pos hz, hinv _ hT2_mem]
    · have hz2 : ¬ 0 < (z + 2).im := by simpa using hz
      simp [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
        ofComplex_apply_of_im_nonpos (not_lt.mp hz2)]
  have hana : AnalyticAt ℂ (cuspFunction 2 f) 0 :=
    analyticAt_cuspFunction_zero two_pos hper2 hf (by simpa [cuspRep'] using hbdd 0)
  set C : ℂ := cuspFunction 2 f 0
  have hf_lim : Tendsto (fun τ : ℍ => f τ - C) atImInfty (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℍ => cuspFunction 2 f (Function.Periodic.qParam 2 (τ : ℂ)))
        atImInfty (𝓝 C) :=
      hana.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty two_pos)
    have h2 : Tendsto f atImInfty (𝓝 C) :=
      h1.congr fun τ => eq_cuspFunction τ two_ne_zero hper2
    simpa using h2.sub (tendsto_const_nhds (x := C))
  let P : ℍ → ℂ := fun τ => ∏ i : Fin 6, (f (s3Rep' i • τ) - C)
  have hP_sl2 : ∀ g : SL(2, ℤ), ∀ τ : ℍ, P (g • τ) = P τ := by
    intro g τ
    have hmap : ∀ i : Fin 6, ∃ j : Fin 6, ∃ h ∈ CongruenceSubgroup.Gamma 2, s3Rep' i * g = h * s3Rep' j :=
      fun i => hs3_decomp_left (s3Rep' i * g)
    choose σ hσ hσ_mem hσ_eq using hmap
    have hσ_inj : Function.Injective σ := by
      intro i₁ i₂ heq
      have h1 := hσ_eq i₁
      have h2 := hσ_eq i₂
      rw [heq] at h1
      have hrel : s3Rep' i₁ * (s3Rep' i₂)⁻¹ = hσ i₁ * (hσ i₂)⁻¹ := by
        have : s3Rep' i₁ * g * (s3Rep' i₂ * g)⁻¹ =
            (hσ i₁ * s3Rep' (σ i₂)) * (hσ i₂ * s3Rep' (σ i₂))⁻¹ := by rw [h1, h2]
        calc s3Rep' i₁ * (s3Rep' i₂)⁻¹ = s3Rep' i₁ * g * (s3Rep' i₂ * g)⁻¹ := by group
          _ = (hσ i₁ * s3Rep' (σ i₂)) * (hσ i₂ * s3Rep' (σ i₂))⁻¹ := this
          _ = hσ i₁ * (hσ i₂)⁻¹ := by group
      have hmem : s3Rep' i₁ * (s3Rep' i₂)⁻¹ ∈ CongruenceSubgroup.Gamma 2 := by
        rw [hrel]; exact mul_mem (hσ_mem i₁) (inv_mem (hσ_mem i₂))
      have hmem' : (s3Rep' i₂)⁻¹ * s3Rep' i₁ ∈ CongruenceSubgroup.Gamma 2 := by
        rw [Gamma_mem'] at hmem ⊢
        have := congrArg (fun x =>
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) (s3Rep' i₂))⁻¹ * x *
            Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) (s3Rep' i₂)) hmem
        simpa [map_mul, map_inv, _root_.mul_assoc] using this
      exact (hs3_uniq hmem').symm
    let e : Fin 6 ≃ Fin 6 := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
    have hterm : ∀ i : Fin 6, f (s3Rep' i • (g • τ)) - C = f (s3Rep' (e i) • τ) - C := fun i => by
      change f (s3Rep' i • (g • τ)) - C = f (s3Rep' (σ i) • τ) - C
      rw [← mul_smul, hσ_eq i, mul_smul, hinv (hσ i) (hσ_mem i)]
    simp only [P, hterm]
    exact Equiv.prod_comp e (fun j => f (s3Rep' j • τ) - C)
  have hP_lim : Tendsto P atImInfty (𝓝 0) := by
    have hrest_bdd : IsBoundedAtImInfty
        (fun τ => ∏ i ∈ (Finset.univ.erase (0 : Fin 6)), (f (s3Rep' i • τ) - C)) := by
      have hfac : ∀ i : Fin 6, IsBoundedAtImInfty (fun τ => f (s3Rep' i • τ) - C) := fun i => by
        obtain ⟨M, A, hMA⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp (hs3_bdd i)
        refine UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨M + ‖C‖, A, fun τ hτ => ?_⟩
        exact le_trans (norm_sub_le _ _) (add_le_add (hMA τ hτ) le_rfl)
      have hprod : ∀ s : Finset (Fin 6),
          IsBoundedAtImInfty (fun τ => ∏ i ∈ s, (f (s3Rep' i • τ) - C)) := fun s => by
        induction s using Finset.induction_on with
        | empty =>
          simpa using UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨1, 0, fun _ _ => by simp⟩
        | @insert a s ha ih =>
          obtain ⟨M₁, A₁, h1⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp (hfac a)
          obtain ⟨M₂, A₂, h2⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp ih
          refine UpperHalfPlane.isBoundedAtImInfty_iff.mpr
            ⟨max M₁ 0 * max M₂ 0, max A₁ A₂, fun τ hτ => ?_⟩
          rw [Finset.prod_insert ha, norm_mul]
          exact mul_le_mul (le_trans (h1 τ (le_trans (le_max_left _ _) hτ)) (le_max_left _ _))
            (le_trans (h2 τ (le_trans (le_max_right _ _) hτ)) (le_max_left _ _))
            (norm_nonneg _) (le_max_right _ _)
      exact hprod _
    obtain ⟨M, A, hMA⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hrest_bdd
    rw [Metric.tendsto_nhds]
    intro ε hε
    set B := max M 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have h0 := (Metric.tendsto_nhds.mp hf_lim) (ε / B) (div_pos hε hB)
    refine (h0.and (eventually_atImInfty_iff.mpr ⟨A, fun _ h => h⟩)).mono fun τ ⟨h1, h2⟩ => ?_
    rw [dist_zero_right] at h1 ⊢
    have hsplit : P τ = (f τ - C) *
        ∏ i ∈ Finset.univ.erase (0 : Fin 6), (f (s3Rep' i • τ) - C) := by
      have := (Finset.mul_prod_erase Finset.univ (fun i : Fin 6 => f (s3Rep' i • τ) - C)
        (Finset.mem_univ 0)).symm
      simpa [P, s3Rep'] using this
    rw [hsplit, norm_mul]
    have hleB : ‖∏ i ∈ Finset.univ.erase (0 : Fin 6), (f (s3Rep' i • τ) - C)‖ ≤ B :=
      le_trans (hMA τ h2) (le_max_left _ _)
    calc ‖f τ - C‖ * ‖∏ i ∈ Finset.univ.erase (0 : Fin 6), (f (s3Rep' i • τ) - C)‖
        ≤ ‖f τ - C‖ * B := mul_le_mul_of_nonneg_left hleB (norm_nonneg _)
      _ < (ε / B) * B := mul_lt_mul_of_pos_right h1 hB
      _ = ε := div_mul_cancel₀ ε hB.ne'
  have hP_mdiff : MDiff P := by
    have hsmul_mdiff : ∀ g : SL(2, ℤ), MDiff (fun τ : ℍ => g • τ) := fun g => by
      have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ g).det.val := by simp
      exact UpperHalfPlane.mdifferentiable_smul hdet
    have hprod : ∀ s : Finset (Fin 6), MDiff (fun τ => ∏ i ∈ s, (f (s3Rep' i • τ) - C)) :=
      fun s => by
        induction s using Finset.induction_on with
        | empty => simpa using (mdifferentiable_const (c := (1 : ℂ)))
        | @insert a s ha ih =>
          have hfa : MDiff (fun τ => f (s3Rep' a • τ) - C) :=
            (hf.comp (hsmul_mdiff (s3Rep' a))).sub mdifferentiable_const
          have hmul : MDiff (fun τ => (f (s3Rep' a • τ) - C) *
              ∏ i ∈ s, (f (s3Rep' i • τ) - C)) := hfa.mul ih
          simpa only [Finset.prod_insert ha] using hmul
    exact hprod Finset.univ
  let PF : ModularForm 𝒮ℒ 0 := mkLevelOneModForm' 0 P hP_mdiff
    (hP_sl2 ModularGroup.T)
    (fun τ => by rw [zpow_zero, one_mul, hP_sl2 ModularGroup.S])
    0 hP_lim
  obtain ⟨k, hk⟩ := ModularFormClass.levelOne_weight_zero_const PF
  have hk0 : k = 0 := by
    have h2 : Tendsto (⇑PF) atImInfty (𝓝 k) := by rw [hk]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h2 hP_lim
  have hP0 : ∀ τ : ℍ, P τ = 0 := fun τ => by
    have := congrFun hk τ; rw [hk0] at this; exact this
  refine ⟨C, ?_⟩
  by_contra hnc
  push Not at hnc
  obtain ⟨τ₁, hτ₁⟩ := hnc
  have hfib_i : ∀ i : Fin 6, ∀ᶠ z in 𝓝[≠] UpperHalfPlane.I, f (s3Rep' i • z) ≠ C := by
    intro i
    have hfi_mdiff : MDiff (fun z : ℍ => f (s3Rep' i • z)) := by
      have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ (s3Rep' i)).det.val := by simp
      exact hf.comp (UpperHalfPlane.mdifferentiable_smul hdet)
    by_cases hconst : ∀ z : ℍ, f (s3Rep' i • z) = C
    · exfalso; exact hτ₁ (by simpa using hconst ((s3Rep' i)⁻¹ • τ₁))
    · push Not at hconst
      obtain ⟨w₁, hw₁⟩ := hconst
      by_cases hI : f (s3Rep' i • UpperHalfPlane.I) = C
      · exact uhp_isolated_fiber hfi_mdiff ⟨w₁, UpperHalfPlane.I, by rw [hI]; exact hw₁⟩ C _
      · have hev : ∀ᶠ z in 𝓝 UpperHalfPlane.I, f (s3Rep' i • z) ≠ C :=
          hfi_mdiff.continuous.continuousAt.eventually_ne hI
        exact eventually_nhdsWithin_of_eventually_nhds hev
  have hall : ∀ᶠ z in 𝓝[≠] UpperHalfPlane.I, ∀ i : Fin 6, f (s3Rep' i • z) ≠ C :=
    Filter.eventually_all.mpr hfib_i
  obtain ⟨z, hz⟩ := hall.exists
  have hpnz : P z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz i)
  exact hpnz (hP0 z)

lemma qHalf'_mdiff : MDiff qHalf' := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hd : Differentiable ℂ (fun z : ℂ => cexp (↑π * Complex.I * z)) :=
    ((differentiable_id.const_mul (↑π * Complex.I)).cexp)
  refine hd.differentiableOn.congr fun z hz => ?_
  change cexp (↑π * Complex.I * ((ofComplex z : ℍ) : ℂ)) = _
  rw [ofComplex_apply_of_im_pos hz]

lemma bdd_mul {f g : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (hg : IsBoundedAtImInfty g) :
    IsBoundedAtImInfty (fun τ => f τ * g τ) := by
  obtain ⟨M₁, A₁, h1⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hf
  obtain ⟨M₂, A₂, h2⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hg
  refine UpperHalfPlane.isBoundedAtImInfty_iff.mpr
    ⟨max M₁ 0 * max M₂ 0, max A₁ A₂, fun τ hτ => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (le_trans (h1 τ (le_trans (le_max_left _ _) hτ)) (le_max_left _ _))
    (le_trans (h2 τ (le_trans (le_max_right _ _) hτ)) (le_max_left _ _))
    (norm_nonneg _) (le_max_right _ _)

lemma bdd_pow {f : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (n : ℕ) :
    IsBoundedAtImInfty (fun τ => f τ ^ n) := by
  induction n with
  | zero => exact UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨1, 0, fun _ _ => by simp⟩
  | succ k ih => simpa only [pow_succ] using bdd_mul ih hf

lemma bdd_sub {f g : ℍ → ℂ} (hf : IsBoundedAtImInfty f) (hg : IsBoundedAtImInfty g) :
    IsBoundedAtImInfty (fun τ => f τ - g τ) := by
  obtain ⟨M₁, A₁, h1⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hf
  obtain ⟨M₂, A₂, h2⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp hg
  exact UpperHalfPlane.isBoundedAtImInfty_iff.mpr
    ⟨M₁ + M₂, max A₁ A₂, fun τ hτ => le_trans (norm_sub_le _ _)
      (add_le_add (h1 τ (le_trans (le_max_left _ _) hτ))
        (h2 τ (le_trans (le_max_right _ _) hτ)))⟩

lemma bdd_of_tendsto {f : ℍ → ℂ} {c : ℂ} (hf : Tendsto f atImInfty (𝓝 c)) :
    IsBoundedAtImInfty f := by
  obtain ⟨A, hA⟩ := eventually_atImInfty_iff.mp (hf.eventually (Metric.ball_mem_nhds c zero_lt_one))
  refine UpperHalfPlane.isBoundedAtImInfty_iff.mpr ⟨‖c‖ + 1, A, fun τ hτ => ?_⟩
  have hd : dist (f τ) c < 1 := hA τ hτ
  rw [dist_eq_norm] at hd
  linarith [norm_sub_norm_le (f τ) c]

lemma periodic2_of_gamma2 {g : ℍ → ℂ} (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ, g (γ • τ) = g τ)
    (c : Fin 3) (n : ℕ) :
    Function.Periodic ((fun τ : ℍ => qHalf' τ ^ n * g (cuspRep' c • τ)) ∘ ofComplex) 2 := by
  intro z
  by_cases hz : 0 < z.im
  · let τ : ℍ := ⟨z, hz⟩
    have hT2_mem : ModularGroup.T ^ 2 ∈ CongruenceSubgroup.Gamma 2 := by
      have hT2m : (ModularGroup.T ^ 2).1 = !![1, 2; 0, 1] := by
        rw [sq]; change ModularGroup.T.1 * ModularGroup.T.1 = _
        ext r c; fin_cases r <;> fin_cases c <;> simp [ModularGroup.T]
      rw [mem_Gamma2_iff_p1b, hT2m]; simp
    have hconj : cuspRep' c * ModularGroup.T ^ 2 * (cuspRep' c)⁻¹ ∈
        CongruenceSubgroup.Gamma 2 := by
      rw [Gamma_mem'] at hT2_mem ⊢
      simpa [map_mul, map_inv] using congrArg (fun x =>
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) (cuspRep' c) * x *
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod 2)) (cuspRep' c))⁻¹) hT2_mem
    have hT2 : ((ModularGroup.T ^ 2 • τ : ℍ) : ℂ) = z + 2 := by
      change ((ModularGroup.T ^ (2 : ℤ) • τ : ℍ) : ℂ) = z + 2
      rw [coe_T_zpow_smul']; simp [τ, add_comm]
    have hof : ofComplex (z + 2) = ModularGroup.T ^ 2 • τ := by rw [← hT2, ofComplex_apply]
    have hq : qHalf' (ModularGroup.T ^ 2 • τ) = qHalf' τ := by
      simp only [qHalf', hT2]
      rw [show ↑π * Complex.I * (z + 2) = ↑π * Complex.I * z + 2 * ↑π * Complex.I by ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have hg : g (cuspRep' c • (ModularGroup.T ^ 2 • τ)) = g (cuspRep' c • τ) := by
      have : cuspRep' c • (ModularGroup.T ^ 2 • τ) =
          (cuspRep' c * ModularGroup.T ^ 2 * (cuspRep' c)⁻¹) • (cuspRep' c • τ) := by
        simp [mul_smul]
      rw [this, hinv _ hconj]
    change qHalf' (ofComplex (z + 2)) ^ n * g (cuspRep' c • ofComplex (z + 2)) =
      qHalf' (ofComplex z) ^ n * g (cuspRep' c • ofComplex z)
    rw [hof, ofComplex_apply_of_im_pos hz, hq, hg]
  · have hz2 : ¬ 0 < (z + 2).im := by simpa using hz
    simp [Function.comp_apply, ofComplex_apply_of_im_nonpos (not_lt.mp hz),
      ofComplex_apply_of_im_nonpos (not_lt.mp hz2)]

include hmL_mdiff hmL_ne0 hmL_ne1 hmL_S hmL_T hG2_ind hs3_decomp_left hs3_uniq in
lemma gamma2_poly_of_cusp2_pole
    (hmL_asy : Tendsto (fun τ : ℍ => mLambda τ / qHalf' τ) atImInfty (𝓝 16))
    (hcusp_T : ∀ g : SL(2, ℤ), ∃ c : Fin 3, ∃ e : Fin 2, ∃ h ∈ CongruenceSubgroup.Gamma 2,
      g = h * cuspRep' c * ModularGroup.T ^ (e.val : ℕ)) :
    ∀ (K : ℕ) {g : ℍ → ℂ}, MDiff g →
      (∀ γ ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ, g (γ • τ) = g τ) →
      IsBoundedAtImInfty g →
      IsBoundedAtImInfty (fun τ => g (cuspRep' 1 • τ)) →
      IsBoundedAtImInfty (fun τ => qHalf' τ ^ K * g (cuspRep' 2 • τ)) →
      ∃ A : Polynomial ℂ, ∀ τ : ℍ, g τ = A.eval (mLambda τ) := by
  have hmL_inv : ∀ γ ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ, mLambda (γ • τ) = mLambda τ :=
    fun γ hγ τ => mLambda_gamma2 mLambda hmL_ne1 hmL_S hmL_T hG2_ind hγ τ
  have hq0 : Tendsto qHalf' atImInfty (𝓝 0) :=
    (UpperHalfPlane.qParam_tendsto_atImInfty two_pos).congr fun τ => qHalf'_eq_qParam2 (τ : ℂ)
  have hmL_0 : Tendsto mLambda atImInfty (𝓝 0) := by
    have h := hmL_asy.mul hq0
    rw [mul_zero] at h
    exact h.congr fun τ => div_mul_cancel₀ _ (Complex.exp_ne_zero _)
  have hu_lim : Tendsto (fun τ : ℍ => 16 * qHalf' τ / mLambda τ) atImInfty (𝓝 1) := by
    have h := hmL_asy.inv₀ (by norm_num : (16 : ℂ) ≠ 0)
    have h16 := h.const_mul (16 : ℂ)
    rw [mul_inv_cancel₀ (by norm_num : (16 : ℂ) ≠ 0)] at h16
    exact h16.congr fun τ => by rw [inv_div]; ring
  intro K
  induction K with
  | zero =>
    intro g hg hinv hb0 hb1 hb2
    obtain ⟨C, hC⟩ := gamma2_const_of_bdd hs3_decomp_left hs3_uniq hcusp_T hg hinv fun c => by
      fin_cases c
      · simpa [cuspRep'] using hb0
      · exact hb1
      · simpa using hb2
    exact ⟨Polynomial.C C, fun τ => by rw [Polynomial.eval_C, hC]⟩
  | succ K ih =>
    intro g hg hinv hb0 hb1 hb2
    let H : ℍ → ℂ := fun τ => qHalf' τ ^ (K + 1) * g (cuspRep' 2 • τ)
    have hH_mdiff : MDiff H := by
      have hdet : 0 < (Matrix.SpecialLinearGroup.mapGL ℝ (cuspRep' 2)).det.val := by simp
      exact (qHalf'_mdiff.pow (K + 1)).mul (hg.comp (UpperHalfPlane.mdifferentiable_smul hdet))
    have hH_per : Function.Periodic (H ∘ ofComplex) 2 := periodic2_of_gamma2 hinv 2 (K + 1)
    have hH_ana : AnalyticAt ℂ (cuspFunction 2 H) 0 :=
      analyticAt_cuspFunction_zero two_pos hH_per hH_mdiff hb2
    set α : ℂ := cuspFunction 2 H 0
    let U : ℍ → ℂ := fun τ => qHalf' τ ^ (K + 1) * (16 ^ (K + 1) * mLambda (cuspRep' 2 • τ) ^ (K + 1))
    have hU_eq : ∀ τ : ℍ, U τ = (16 * qHalf' τ / mLambda τ) ^ (K + 1) := fun τ => by
      simp only [U, mLambda_cuspRep mLambda hmL_ne0 hmL_ne1 hmL_S hmL_T 2, inv_pow,
        div_eq_mul_inv, mul_pow]
      ring
    have hU_lim : Tendsto U atImInfty (𝓝 1) := by
      have h := hu_lim.pow (K + 1); rw [one_pow] at h
      exact h.congr fun τ => (hU_eq τ).symm
    have hU_mdiff : MDiff U := by
      have hdet : 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ (cuspRep' 2))).det.val := by simp
      exact (qHalf'_mdiff.pow (K + 1)).mul
        (mdifferentiable_const.mul
          ((hmL_mdiff.comp (UpperHalfPlane.mdifferentiable_smul hdet)).pow (K + 1)))
    have hU_per : Function.Periodic (U ∘ ofComplex) 2 :=
      periodic2_of_gamma2 (g := fun τ => (16 : ℂ) ^ (K + 1) * mLambda τ ^ (K + 1))
        (fun γ hγ τ => by rw [hmL_inv γ hγ τ]) 2 (K + 1)
    have hU_ana : AnalyticAt ℂ (cuspFunction 2 U) 0 :=
      analyticAt_cuspFunction_zero two_pos hU_per hU_mdiff (bdd_of_tendsto hU_lim)
    have hU0 : cuspFunction 2 U 0 = 1 := by
      have h1 : Tendsto (fun τ : ℍ => cuspFunction 2 U (Function.Periodic.qParam 2 (τ : ℂ)))
          atImInfty (𝓝 (cuspFunction 2 U 0)) :=
        hU_ana.continuousAt.tendsto.comp (UpperHalfPlane.qParam_tendsto_atImInfty two_pos)
      have h2 : Tendsto U atImInfty (𝓝 (cuspFunction 2 U 0)) :=
        h1.congr fun τ => eq_cuspFunction τ two_ne_zero hU_per
      exact tendsto_nhds_unique h2 hU_lim
    let g₁ : ℍ → ℂ := fun τ => g τ - α * (16 : ℂ) ^ (K + 1) * mLambda τ ^ (K + 1)
    have hg₁_mdiff : MDiff g₁ :=
      hg.sub (mdifferentiable_const.mul (hmL_mdiff.pow (K + 1)))
    have hg₁_inv : ∀ γ ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ, g₁ (γ • τ) = g₁ τ := fun γ hγ τ => by
      simp only [g₁, hinv γ hγ τ, hmL_inv γ hγ τ]
    have hg₁_b0 : IsBoundedAtImInfty g₁ :=
      bdd_sub hb0 (bdd_of_tendsto (by simpa using (hmL_0.pow (K + 1)).const_mul (α * 16 ^ (K + 1))))
    have hg₁_b1 : IsBoundedAtImInfty (fun τ => g₁ (cuspRep' 1 • τ)) := by
      have h1lim : Tendsto (fun τ : ℍ =>
          α * 16 ^ (K + 1) * mLambda (cuspRep' 1 • τ) ^ (K + 1))
          atImInfty (𝓝 (α * 16 ^ (K + 1))) := by
        have hsub : Tendsto (fun τ : ℍ => 1 - mLambda τ) atImInfty (𝓝 1) := by
          simpa using tendsto_const_nhds.sub hmL_0
        have hp := (hsub.pow (K + 1)).const_mul (α * 16 ^ (K + 1))
        rw [one_pow, mul_one] at hp
        exact hp.congr fun τ => by change _ = α * 16 ^ (K + 1) * mLambda (S • τ) ^ (K + 1); rw [hmL_S]
      exact bdd_sub hb1 (bdd_of_tendsto h1lim)
    have hg₁_b2 : IsBoundedAtImInfty (fun τ => qHalf' τ ^ K * g₁ (cuspRep' 2 • τ)) := by
      let kf : ℂ → ℂ := fun q => cuspFunction 2 H q - α * cuspFunction 2 U q
      have hkf_ana : AnalyticAt ℂ kf 0 := hH_ana.sub (analyticAt_const.mul hU_ana)
      have hkf0 : kf 0 = 0 := by simp [kf, α, hU0]
      have hslope : Tendsto (fun q : ℂ => q⁻¹ * kf q) (𝓝[≠] 0) (𝓝 (deriv kf 0)) := by
        have hs := hasDerivAt_iff_tendsto_slope_zero.mp hkf_ana.differentiableAt.hasDerivAt
        simpa [smul_eq_mul, hkf0] using hs
      have hqw : Tendsto (fun τ : ℍ => Function.Periodic.qParam 2 (τ : ℂ)) atImInfty (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨UpperHalfPlane.qParam_tendsto_atImInfty two_pos,
           Eventually.of_forall fun _ => Complex.exp_ne_zero _⟩
      have hlim : Tendsto (fun τ : ℍ => qHalf' τ ^ K * g₁ (cuspRep' 2 • τ))
          atImInfty (𝓝 (deriv kf 0)) := (hslope.comp hqw).congr fun τ => by
        have h1 := eq_cuspFunction τ two_ne_zero hH_per
        have h2 := eq_cuspFunction τ two_ne_zero hU_per
        have hqp : Function.Periodic.qParam 2 (τ : ℂ) = qHalf' τ := qHalf'_eq_qParam2 (τ : ℂ)
        have hqne : qHalf' τ ≠ 0 := Complex.exp_ne_zero _
        dsimp only [Function.comp_apply, kf]
        rw [h1, h2, hqp]
        simp only [H, U, g₁, pow_succ]
        field_simp
      exact bdd_of_tendsto hlim
    obtain ⟨A₁, hA₁⟩ := ih hg₁_mdiff hg₁_inv hg₁_b0 hg₁_b1 hg₁_b2
    refine ⟨A₁ + Polynomial.C (α * 16 ^ (K + 1)) * Polynomial.X ^ (K + 1), fun τ => ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, ← hA₁ τ, g₁]
    ring

include hmL_mdiff hmL_ne0 hmL_ne1 hmL_S hmL_T hG2_ind hs3_decomp_left hs3_uniq in
theorem gamma2_hauptmodul_poly
    (hmL_asy : Tendsto (fun τ : ℍ => mLambda τ / qHalf' τ) atImInfty (𝓝 16))
    (hcusp_T : ∀ g : SL(2, ℤ), ∃ c : Fin 3, ∃ e : Fin 2, ∃ h ∈ CongruenceSubgroup.Gamma 2,
      g = h * cuspRep' c * ModularGroup.T ^ (e.val : ℕ))
    {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hpoles : ∀ c : Fin 3, ∃ M : ℕ,
      IsBoundedAtImInfty (fun τ => qHalf' τ ^ M * f (cuspRep' c • τ))) :
    ∃ (a b : ℕ) (A : Polynomial ℂ),
      ∀ τ : ℍ, mLambda τ ^ a * (1 - mLambda τ) ^ b * f τ = A.eval (mLambda τ) := by
  obtain ⟨a, ha⟩ := hpoles 0
  obtain ⟨b, hb⟩ := hpoles 1
  obtain ⟨m, hm⟩ := hpoles 2
  have hmL_inv : ∀ γ ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ, mLambda (γ • τ) = mLambda τ :=
    fun γ hγ τ => mLambda_gamma2 mLambda hmL_ne1 hmL_S hmL_T hG2_ind hγ τ
  have hq0 : Tendsto qHalf' atImInfty (𝓝 0) :=
    (UpperHalfPlane.qParam_tendsto_atImInfty two_pos).congr fun τ => qHalf'_eq_qParam2 (τ : ℂ)
  have hmL_0 : Tendsto mLambda atImInfty (𝓝 0) := by
    have h := hmL_asy.mul hq0; rw [mul_zero] at h
    exact h.congr fun τ => div_mul_cancel₀ _ (Complex.exp_ne_zero _)
  have h1m_bdd : IsBoundedAtImInfty (fun τ => 1 - mLambda τ) :=
    bdd_of_tendsto (by simpa using tendsto_const_nhds.sub hmL_0)
  have hmq_bdd : IsBoundedAtImInfty (fun τ => mLambda τ / qHalf' τ) := bdd_of_tendsto hmL_asy
  have hqm_bdd : IsBoundedAtImInfty (fun τ => qHalf' τ / mLambda τ) :=
    bdd_of_tendsto ((hmL_asy.inv₀ (by norm_num)).congr fun τ => inv_div _ _)
  have hq1m_bdd : IsBoundedAtImInfty (fun τ => qHalf' τ * (1 - 1 / mLambda τ)) := by
    have h : ∀ τ : ℍ, qHalf' τ * (1 - 1 / mLambda τ) = qHalf' τ - qHalf' τ / mLambda τ :=
      fun τ => by ring
    simpa only [h] using bdd_sub (bdd_of_tendsto hq0) hqm_bdd
  let g : ℍ → ℂ := fun τ => mLambda τ ^ a * (1 - mLambda τ) ^ b * f τ
  have hg_mdiff : MDiff g :=
    ((hmL_mdiff.pow a).mul ((mdifferentiable_const.sub hmL_mdiff).pow b)).mul hf
  have hg_inv : ∀ γ ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ, g (γ • τ) = g τ := fun γ hγ τ => by
    simp only [g, hmL_inv γ hγ τ, hinv γ hγ τ]
  have hg_b0 : IsBoundedAtImInfty g := by
    have heq : g = fun τ : ℍ => (mLambda τ / qHalf' τ) ^ a * (1 - mLambda τ) ^ b *
        (qHalf' τ ^ a * f (cuspRep' 0 • τ)) := funext fun τ => by
      have hq : qHalf' τ ^ a ≠ 0 := pow_ne_zero a (Complex.exp_ne_zero _)
      simp only [g, cuspRep', one_smul, div_pow]; field_simp
    rw [heq]; exact bdd_mul (bdd_mul (bdd_pow hmq_bdd a) (bdd_pow h1m_bdd b)) ha
  have hg_b1 : IsBoundedAtImInfty (fun τ => g (cuspRep' 1 • τ)) := by
    have heq : ∀ τ : ℍ, g (cuspRep' 1 • τ) =
        (1 - mLambda τ) ^ a * (mLambda τ / qHalf' τ) ^ b *
          (qHalf' τ ^ b * f (cuspRep' 1 • τ)) := fun τ => by
      have hq : qHalf' τ ^ b ≠ 0 := pow_ne_zero b (Complex.exp_ne_zero _)
      have hS : mLambda (cuspRep' 1 • τ) = 1 - mLambda τ := hmL_S τ
      simp only [g, hS, show 1 - (1 - mLambda τ) = mLambda τ by ring, div_pow]
      field_simp
    simpa only [heq] using bdd_mul (bdd_mul (bdd_pow h1m_bdd a) (bdd_pow hmq_bdd b)) hb
  have hg_b2 : IsBoundedAtImInfty (fun τ => qHalf' τ ^ (a + b + m) * g (cuspRep' 2 • τ)) := by
    have heq : ∀ τ : ℍ, qHalf' τ ^ (a + b + m) * g (cuspRep' 2 • τ) =
        (qHalf' τ / mLambda τ) ^ a * (qHalf' τ * (1 - 1 / mLambda τ)) ^ b *
          (qHalf' τ ^ m * f (cuspRep' 2 • τ)) := fun τ => by
      have hc2 : mLambda (cuspRep' 2 • τ) = 1 / mLambda τ :=
        mLambda_cuspRep mLambda hmL_ne0 hmL_ne1 hmL_S hmL_T 2 τ
      simp only [g, hc2, pow_add, div_pow, mul_pow]
      ring
    simpa only [heq] using bdd_mul (bdd_mul (bdd_pow hqm_bdd a) (bdd_pow hq1m_bdd b)) hm
  obtain ⟨A, hA⟩ := gamma2_poly_of_cusp2_pole mLambda hmL_mdiff hmL_ne0 hmL_ne1 hmL_S hmL_T
    hG2_ind hs3_decomp_left hs3_uniq hmL_asy hcusp_T (a + b + m) hg_mdiff hg_inv hg_b0 hg_b1 hg_b2
  exact ⟨a, b, A, hA⟩

end LambdaHauptmodul

end MO478669P1B

namespace MO478669P2

open Matrix CongruenceSubgroup ModularGroup
open scoped MatrixGroups

/-! ## Part 2A: `Γ(2)` characterization, generators, and `S₃` / cusp coset representatives -/

lemma mem_Gamma2_iff (g : SL(2, ℤ)) :
    g ∈ Gamma 2 ↔ g.1 0 0 % 2 = 1 ∧ g.1 0 1 % 2 = 0 ∧ g.1 1 0 % 2 = 0 ∧ g.1 1 1 % 2 = 1 := by
  rw [Gamma_mem]
  have h1 : ∀ n : ℤ, (n : ZMod 2) = 1 ↔ n % 2 = 1 := fun n => by
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by rfl, ZMod.intCast_eq_intCast_iff']
    omega
  have h0 : ∀ n : ℤ, (n : ZMod 2) = 0 ↔ n % 2 = 0 := fun n => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    omega
  simp only [h1, h0]

lemma Gamma2_conj_mem {h : SL(2, ℤ)} (hh : h ∈ Gamma 2) (g : SL(2, ℤ)) :
    g * h * g⁻¹ ∈ Gamma 2 := by
  rw [Gamma_mem'] at hh ⊢
  simp [hh]

lemma Gamma2_inv_conj_mem {h : SL(2, ℤ)} (hh : h ∈ Gamma 2) (g : SL(2, ℤ)) :
    g⁻¹ * h * g ∈ Gamma 2 := by
  simpa using Gamma2_conj_mem hh g⁻¹

lemma val_mul (a b : SL(2, ℤ)) : (a * b).1 = a.1 * b.1 := rfl
lemma val_one : (1 : SL(2, ℤ)).1 = 1 := rfl
lemma val_neg (a : SL(2, ℤ)) : (-a).1 = -a.1 := rfl

lemma sl2_det_expl (g : SL(2, ℤ)) : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
  have h : g.1.det = 1 := g.2
  rwa [det_fin_two] at h

lemma sl2_inv_expl (g : SL(2, ℤ)) :
    (g⁻¹ : SL(2, ℤ)).1 = !![g.1 1 1, -g.1 0 1; -g.1 1 0, g.1 0 0] := by
  change adjugate g.1 = _
  rw [adjugate_fin_two]

lemma sl2_ext_iff {a b : SL(2, ℤ)} : a = b ↔ a.1 = b.1 := Subtype.ext_iff

lemma sl2_inv_mul_cancel (g : SL(2, ℤ)) : (g⁻¹ : SL(2, ℤ)).1 * g.1 = 1 := by
  rw [← val_mul, inv_mul_cancel, val_one]

lemma sl2_mul_inv_cancel (g : SL(2, ℤ)) : g.1 * (g⁻¹ : SL(2, ℤ)).1 = 1 := by
  rw [← val_mul, mul_inv_cancel, val_one]

lemma sl2_inv_mul_left (g : SL(2, ℤ)) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (g⁻¹ : SL(2, ℤ)).1 * (g.1 * M) = M := by
  rw [← Matrix.mul_assoc, sl2_inv_mul_cancel, Matrix.one_mul]

lemma sl2_mul_inv_left (g : SL(2, ℤ)) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    g.1 * ((g⁻¹ : SL(2, ℤ)).1 * M) = M := by
  rw [← Matrix.mul_assoc, sl2_mul_inv_cancel, Matrix.one_mul]

lemma sl2_mul_inv_right (M : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) :
    M * g.1 * (g⁻¹ : SL(2, ℤ)).1 = M := by
  rw [Matrix.mul_assoc, sl2_mul_inv_cancel, Matrix.mul_one]

lemma sl2_inv_mul_right (M : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) :
    M * (g⁻¹ : SL(2, ℤ)).1 * g.1 = M := by
  rw [Matrix.mul_assoc, sl2_inv_mul_cancel, Matrix.mul_one]

def sl2Upper (k : ℤ) : SL(2, ℤ) :=
  ⟨!![1, k; 0, 1], by simp [det_fin_two]⟩

def sl2Lower (k : ℤ) : SL(2, ℤ) :=
  ⟨!![1, 0; k, 1], by simp [det_fin_two]⟩

lemma sl2Upper_mem_Gamma2 (k : ℤ) : sl2Upper (2 * k) ∈ Gamma 2 := by
  rw [mem_Gamma2_iff]
  simp [sl2Upper]

lemma sl2Lower_mem_Gamma2 (k : ℤ) : sl2Lower (2 * k) ∈ Gamma 2 := by
  rw [mem_Gamma2_iff]
  simp [sl2Lower]

lemma sl2Upper_eq_T_zpow (k : ℤ) : sl2Upper k = ModularGroup.T ^ k := by
  ext i j
  have h := ModularGroup.coe_T_zpow k
  change (!![1, k; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j = ((ModularGroup.T ^ k : SL(2, ℤ)).1) i j
  rw [h]

lemma sl2Lower_eq_conj (k : ℤ) :
    sl2Lower k = ModularGroup.S * ModularGroup.T ^ (-k) * ModularGroup.S⁻¹ := by
  rw [← sl2Upper_eq_T_zpow]
  rw [sl2_ext_iff, val_mul, val_mul, sl2_inv_expl]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Lower, sl2Upper, ModularGroup.S]

private lemma centered_even_step {x y : ℤ} (hy : y ≠ 0) (hpar : x % 2 ≠ y % 2) :
    ∃ k : ℤ, |x + 2 * k * y| < |y| := by
  have h2y : (2 * |y| : ℤ) > 0 := by positivity
  set q : ℤ := (x + |y|) / (2 * |y|)
  set r : ℤ := (x + |y|) % (2 * |y|)
  have hdiv : 2 * |y| * q + r = x + |y| := Int.mul_ediv_add_emod (x + |y|) (2 * |y|)
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt h2y)
  have hr1 : r < 2 * |y| := Int.emod_lt_of_pos _ h2y
  have habs : |x - 2 * q * (|y|)| ≤ |y| := by
    rw [abs_le]; exact ⟨by linarith, by linarith⟩
  have hne : |x - 2 * q * (|y|)| ≠ |y| := by
    intro heq
    have hmod : (x - 2 * q * |y|) % 2 = |y| % 2 := by
      rcases eq_or_eq_neg_of_abs_eq heq with h | h <;> omega
    have hyabs : |y| % 2 = y % 2 := by
      rcases le_or_gt 0 y with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h]; omega
    have hxmod : (x - 2 * q * (|y|)) % 2 = x % 2 := by
      have : x - 2 * q * (|y|) = x + 2 * (-(q * (|y|))) := by ring
      rw [this, Int.add_mul_emod_self_left]
    omega
  rcases le_or_gt 0 y with hy0 | hy0
  · refine ⟨-q, ?_⟩
    rw [abs_of_nonneg hy0] at habs hne ⊢
    have heq : x + 2 * (-q) * y = x - 2 * q * y := by ring
    rw [heq]
    exact lt_of_le_of_ne habs hne
  · refine ⟨q, ?_⟩
    have hyneg : |y| = -y := abs_of_neg hy0
    rw [hyneg] at habs hne ⊢
    have heq : x + 2 * q * y = x - 2 * q * (-y) := by ring
    rw [heq]
    exact lt_of_le_of_ne habs hne

/-- Induction on `Γ(2)` from the generators `-1`, `T²`, and `S T⁻² S⁻¹`. -/
theorem Gamma2_induction {P : SL(2, ℤ) → Prop}
    (h1 : P 1)
    (hneg : ∀ g ∈ Gamma 2, P g → P (-g))
    (hU : ∀ (k : ℤ) (g : SL(2, ℤ)), g ∈ Gamma 2 → P g → P (sl2Upper (2 * k) * g))
    (hL : ∀ (k : ℤ) (g : SL(2, ℤ)), g ∈ Gamma 2 → P g → P (sl2Lower (2 * k) * g)) :
    ∀ g ∈ Gamma 2, P g := by
  suffices hmain : ∀ n : ℕ, ∀ g ∈ Gamma 2, (|g.1 0 0| + |g.1 1 0|).natAbs ≤ n → P g by
    intro g hg
    exact hmain _ g hg le_rfl
  intro n
  induction n with
  | zero =>
    intro g hg hle
    obtain ⟨ha, _, hc, _⟩ := (mem_Gamma2_iff g).mp hg
    have ha0 : g.1 0 0 ≠ 0 := by omega
    have hpos : 0 < |g.1 0 0| + |g.1 1 0| := add_pos_of_pos_of_nonneg (abs_pos.mpr ha0) (abs_nonneg _)
    omega
  | succ n ih =>
    intro g hg hle
    obtain ⟨ha, hb, hc, hd⟩ := (mem_Gamma2_iff g).mp hg
    by_cases hc0 : g.1 1 0 = 0
    · have hdet : g.1 0 0 * g.1 1 1 = 1 := by
        have := sl2_det_expl g; rw [hc0] at this; linarith
      obtain ⟨k, hk⟩ : ∃ k : ℤ, g.1 0 1 = 2 * k := ⟨g.1 0 1 / 2, by omega⟩
      rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with ha1 | ha1
      · have hd1 : g.1 1 1 = 1 := by nlinarith
        have hgeq : g = sl2Upper (2 * k) * 1 := by
          ext i j; rw [mul_one]; fin_cases i <;> fin_cases j <;>
            simp [sl2Upper, ha1, hd1, hc0, hk]
        rw [hgeq]
        exact hU k 1 (Gamma 2).one_mem h1
      · have hd1 : g.1 1 1 = -1 := by nlinarith
        have hgeq : g = -(sl2Upper (2 * (-k)) * 1) := by
          rw [mul_one, sl2_ext_iff, val_neg]
          ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Upper, ha1, hd1, hc0, hk]
        rw [hgeq]
        refine hneg _ (mul_mem (sl2Upper_mem_Gamma2 (-k)) (Gamma 2).one_mem) ?_
        exact hU (-k) 1 (Gamma 2).one_mem h1
    · have ha0 : g.1 0 0 ≠ 0 := by omega
      have hpar : g.1 0 0 % 2 ≠ g.1 1 0 % 2 := by omega
      have hne_abs : |g.1 0 0| ≠ |g.1 1 0| := by
        intro heq
        rcases abs_eq_abs.mp heq with h | h <;> omega
      rcases lt_or_gt_of_ne hne_abs with hlt | hgt
      · obtain ⟨k, hk⟩ := centered_even_step ha0 hpar.symm
        set g' := sl2Lower (2 * k) * g
        have hg' : g' ∈ Gamma 2 := mul_mem (sl2Lower_mem_Gamma2 k) hg
        have hg'00 : g'.1 0 0 = g.1 0 0 := by
          change ((sl2Lower (2 * k)).1 * g.1) 0 0 = _; simp [sl2Lower, mul_apply, Fin.sum_univ_two]
        have hg'10 : g'.1 1 0 = g.1 1 0 + 2 * k * g.1 0 0 := by
          change ((sl2Lower (2 * k)).1 * g.1) 1 0 = _; simp [sl2Lower, mul_apply, Fin.sum_univ_two]; ring
        have hdec : (|g'.1 0 0| + |g'.1 1 0|).natAbs ≤ n := by
          rw [hg'00, hg'10]
          have hlt2 : |g.1 0 0| + |g.1 1 0 + 2 * k * g.1 0 0| < |g.1 0 0| + |g.1 1 0| := by
            linarith
          have hnn1 : 0 ≤ |g.1 0 0| + |g.1 1 0 + 2 * k * g.1 0 0| := by positivity
          have hnn2 : 0 ≤ |g.1 0 0| + |g.1 1 0| := by positivity
          omega
        have hPg' : P g' := ih g' hg' hdec
        have hrec : g = sl2Lower (2 * (-k)) * g' := by
          rw [sl2_ext_iff]; change g.1 = (sl2Lower (2 * (-k))).1 * ((sl2Lower (2 * k)).1 * g.1)
          rw [← Matrix.mul_assoc]
          have h1 : (sl2Lower (2 * (-k))).1 * (sl2Lower (2 * k)).1 = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Lower]
          rw [h1, Matrix.one_mul]
        rw [hrec]
        exact hL (-k) g' hg' hPg'
      · obtain ⟨k, hk⟩ := centered_even_step hc0 hpar
        set g' := sl2Upper (2 * k) * g
        have hg' : g' ∈ Gamma 2 := mul_mem (sl2Upper_mem_Gamma2 k) hg
        have hg'00 : g'.1 0 0 = g.1 0 0 + 2 * k * g.1 1 0 := by
          change ((sl2Upper (2 * k)).1 * g.1) 0 0 = _; simp [sl2Upper, mul_apply, Fin.sum_univ_two]
        have hg'10 : g'.1 1 0 = g.1 1 0 := by
          change ((sl2Upper (2 * k)).1 * g.1) 1 0 = _; simp [sl2Upper, mul_apply, Fin.sum_univ_two]
        have hdec : (|g'.1 0 0| + |g'.1 1 0|).natAbs ≤ n := by
          rw [hg'00, hg'10]
          have hlt2 : |g.1 0 0 + 2 * k * g.1 1 0| + |g.1 1 0| < |g.1 0 0| + |g.1 1 0| := by
            linarith
          have hnn1 : 0 ≤ |g.1 0 0 + 2 * k * g.1 1 0| + |g.1 1 0| := by positivity
          have hnn2 : 0 ≤ |g.1 0 0| + |g.1 1 0| := by positivity
          omega
        have hPg' : P g' := ih g' hg' hdec
        have hrec : g = sl2Upper (2 * (-k)) * g' := by
          rw [sl2_ext_iff]; change g.1 = (sl2Upper (2 * (-k))).1 * ((sl2Upper (2 * k)).1 * g.1)
          rw [← Matrix.mul_assoc]
          have h1 : (sl2Upper (2 * (-k))).1 * (sl2Upper (2 * k)).1 = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Upper]
          rw [h1, Matrix.one_mul]
        rw [hrec]
        exact hU (-k) g' hg' hPg'

/-- The three cusp representatives `1, S, S T S` of `SL(2, ℤ) / ⟨Γ(2), T⟩`. -/
def cuspRep : Fin 3 → SL(2, ℤ)
  | 0 => 1
  | 1 => ModularGroup.S
  | 2 => ModularGroup.S * ModularGroup.T * ModularGroup.S

/-- The six coset representatives of `SL(2, ℤ) / Γ(2)`. -/
def s3Rep : Fin 6 → SL(2, ℤ)
  | 0 => 1
  | 1 => ModularGroup.S
  | 2 => ModularGroup.T
  | 3 => ModularGroup.S * ModularGroup.T
  | 4 => ModularGroup.T * ModularGroup.S
  | 5 => ModularGroup.S * ModularGroup.T * ModularGroup.S

lemma cuspRep_matrix_0 : (cuspRep 0).1 = !![1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma cuspRep_matrix_1 : (cuspRep 1).1 = !![0, -1; 1, 0] := rfl
lemma cuspRep_matrix_2 : (cuspRep 2).1 = !![-1, 0; 1, -1] := by
  change (ModularGroup.S.1 * ModularGroup.T.1 * ModularGroup.S.1) = _
  ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.S, ModularGroup.T]

lemma s3Rep_matrix (i : Fin 6) : (s3Rep i).1 =
    match i with
    | 0 => !![1, 0; 0, 1] | 1 => !![0, -1; 1, 0] | 2 => !![1, 1; 0, 1]
    | 3 => !![0, -1; 1, 1] | 4 => !![1, -1; 1, 0] | 5 => !![-1, 0; 1, -1] := by
  fin_cases i
  · ext r c; fin_cases r <;> fin_cases c <;> rfl
  · rfl
  · rfl
  · change ModularGroup.S.1 * ModularGroup.T.1 = _
    ext r c; fin_cases r <;> fin_cases c <;> simp [ModularGroup.S, ModularGroup.T]
  · change ModularGroup.T.1 * ModularGroup.S.1 = _
    ext r c; fin_cases r <;> fin_cases c <;> simp [ModularGroup.S, ModularGroup.T]
  · exact cuspRep_matrix_2

lemma s3Rep_decomp (g : SL(2, ℤ)) :
    ∃ i : Fin 6, ∃ h ∈ Gamma 2, g = s3Rep i * h := by
  have hdet : (g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0) % 2 = 1 := by
    have := sl2_det_expl g; omega
  have hmod : ∀ i : Fin 6, (s3Rep i)⁻¹ * g ∈ Gamma 2 →
      ∃ j : Fin 6, ∃ h ∈ Gamma 2, g = s3Rep j * h := fun i hi =>
    ⟨i, (s3Rep i)⁻¹ * g, hi, by simp⟩
  have hcases : (g.1 0 0 % 2 = 1 ∧ g.1 0 1 % 2 = 0 ∧ g.1 1 0 % 2 = 0 ∧ g.1 1 1 % 2 = 1) ∨
      (g.1 0 0 % 2 = 0 ∧ g.1 0 1 % 2 = 1 ∧ g.1 1 0 % 2 = 1 ∧ g.1 1 1 % 2 = 0) ∨
      (g.1 0 0 % 2 = 1 ∧ g.1 0 1 % 2 = 1 ∧ g.1 1 0 % 2 = 0 ∧ g.1 1 1 % 2 = 1) ∨
      (g.1 0 0 % 2 = 0 ∧ g.1 0 1 % 2 = 1 ∧ g.1 1 0 % 2 = 1 ∧ g.1 1 1 % 2 = 1) ∨
      (g.1 0 0 % 2 = 1 ∧ g.1 0 1 % 2 = 1 ∧ g.1 1 0 % 2 = 1 ∧ g.1 1 1 % 2 = 0) ∨
      (g.1 0 0 % 2 = 1 ∧ g.1 0 1 % 2 = 0 ∧ g.1 1 0 % 2 = 1 ∧ g.1 1 1 % 2 = 1) := by
    rcases Int.emod_two_eq_zero_or_one (g.1 0 0) with a | a <;>
    rcases Int.emod_two_eq_zero_or_one (g.1 0 1) with b | b <;>
    rcases Int.emod_two_eq_zero_or_one (g.1 1 0) with c | c <;>
    rcases Int.emod_two_eq_zero_or_one (g.1 1 1) with d | d
    all_goals
      have h0 := hdet
      rw [Int.sub_emod, Int.mul_emod (g.1 0 0), Int.mul_emod (g.1 0 1), a, b, c, d] at h0
      omega
  have hinv_mat : ∀ i : Fin 6, ((s3Rep i)⁻¹ : SL(2, ℤ)).1 =
      match i with
      | 0 => !![1, 0; 0, 1]
      | 1 => !![0, 1; -1, 0]
      | 2 => !![1, -1; 0, 1]
      | 3 => !![1, 1; -1, 0]
      | 4 => !![0, 1; -1, 1]
      | 5 => !![-1, 0; -1, -1] := by
    intro i; rw [sl2_inv_expl, s3Rep_matrix i]
    fin_cases i <;> (ext r c; fin_cases r <;> fin_cases c <;> simp)
  rcases hcases with h | h | h | h | h | h
  · refine hmod 0 ((mem_Gamma2_iff _).mpr ?_); simpa [s3Rep] using h
  · refine hmod 1 ((mem_Gamma2_iff _).mpr ?_)
    have hm : ((s3Rep 1)⁻¹ * g).1 = !![0, 1; -1, 0] * g.1 := by
      rw [val_mul, hinv_mat 1]
    simp only [hm, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]; omega
  · refine hmod 2 ((mem_Gamma2_iff _).mpr ?_)
    have hm : ((s3Rep 2)⁻¹ * g).1 = !![1, -1; 0, 1] * g.1 := by
      rw [val_mul, hinv_mat 2]
    simp only [hm, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]; omega
  · refine hmod 3 ((mem_Gamma2_iff _).mpr ?_)
    have hm : ((s3Rep 3)⁻¹ * g).1 = !![1, 1; -1, 0] * g.1 := by
      rw [val_mul, hinv_mat 3]
    simp only [hm, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]; omega
  · refine hmod 4 ((mem_Gamma2_iff _).mpr ?_)
    have hm : ((s3Rep 4)⁻¹ * g).1 = !![0, 1; -1, 1] * g.1 := by
      rw [val_mul, hinv_mat 4]
    simp only [hm, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]; omega
  · refine hmod 5 ((mem_Gamma2_iff _).mpr ?_)
    have hm : ((s3Rep 5)⁻¹ * g).1 = !![-1, 0; -1, -1] * g.1 := by
      rw [val_mul, hinv_mat 5]
    simp only [hm, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]; omega

lemma s3Rep_decomp_left (g : SL(2, ℤ)) :
    ∃ i : Fin 6, ∃ h ∈ Gamma 2, g = h * s3Rep i := by
  obtain ⟨i, h, hh, heq⟩ := s3Rep_decomp g
  refine ⟨i, s3Rep i * h * (s3Rep i)⁻¹, Gamma2_conj_mem hh (s3Rep i), ?_⟩
  rw [heq]; group

lemma s3Rep_inv_mul_mem_Gamma2 {i j : Fin 6} (h : (s3Rep i)⁻¹ * s3Rep j ∈ Gamma 2) : i = j := by
  rw [mem_Gamma2_iff] at h
  have hm : ((s3Rep i)⁻¹ * s3Rep j).1 = ((s3Rep i)⁻¹ : SL(2, ℤ)).1 * (s3Rep j).1 := rfl
  rw [hm, sl2_inv_expl, s3Rep_matrix i, s3Rep_matrix j] at h
  fin_cases i <;> fin_cases j <;> simp at h ⊢

lemma cuspRep_T_decomp (g : SL(2, ℤ)) :
    ∃ c : Fin 3, ∃ e : Fin 2, ∃ h ∈ Gamma 2,
      g = h * cuspRep c * ModularGroup.T ^ (e.val : ℕ) := by
  obtain ⟨i, h, hh, rfl⟩ := s3Rep_decomp_left g
  fin_cases i
  · exact ⟨0, 0, h, hh, by simp [s3Rep, cuspRep]⟩
  · exact ⟨1, 0, h, hh, by simp [s3Rep, cuspRep]⟩
  · exact ⟨0, 1, h, hh, by simp [s3Rep, cuspRep]⟩
  · exact ⟨1, 1, h, hh, by simp [s3Rep, cuspRep, _root_.mul_assoc]⟩
  · set m1 : SL(2, ℤ) := ⟨!![1, 2; 0, 1], by simp [det_fin_two]⟩
    have hm1 : m1 ∈ Gamma 2 := (mem_Gamma2_iff m1).mpr ⟨rfl, rfl, rfl, rfl⟩
    have hrel : s3Rep 4 = m1 * (cuspRep 2 * ModularGroup.T) := by
      rw [sl2_ext_iff, s3Rep_matrix 4]
      change !![1, -1; 1, 0] = m1.1 * ((cuspRep 2).1 * ModularGroup.T.1)
      rw [cuspRep_matrix_2]
      ext r c; fin_cases r <;> fin_cases c <;> simp [m1, ModularGroup.T]
    refine ⟨2, 1, h * m1, mul_mem hh hm1, ?_⟩
    change h * s3Rep 4 = h * m1 * cuspRep 2 * ModularGroup.T ^ 1
    rw [hrel, pow_one]; simp only [_root_.mul_assoc]
  · exact ⟨2, 0, h, hh, by simp [s3Rep, cuspRep]⟩

/-! ## Part 2B: Primitive `2 × 2` integer matrices, Smith normal form, and single `Γ(2)` double coset -/

def matGcd (M : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Nat.gcd (Nat.gcd (M 0 0).natAbs (M 0 1).natAbs) (Nat.gcd (M 1 0).natAbs (M 1 1).natAbs)

def IsPrimMat (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop := matGcd M = 1

def Mod2Eq (M N : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ i j : Fin 2, M i j % 2 = N i j % 2

def primClass (D : ℤ) (M₀ : Matrix (Fin 2) (Fin 2) ℤ) : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
  {M | M.det = D ∧ IsPrimMat M ∧ Mod2Eq M M₀}

lemma dvd_matGcd_iff (d : ℕ) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    (d : ℤ) ∣ (matGcd M : ℤ) ↔ ∀ i j : Fin 2, (d : ℤ) ∣ M i j := by
  simp only [matGcd, Int.natCast_dvd_natCast, Nat.dvd_gcd_iff, ← Int.natCast_dvd]
  constructor
  · rintro ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩ i j
    fin_cases i <;> fin_cases j <;> assumption
  · intro h
    exact ⟨⟨h 0 0, h 0 1⟩, ⟨h 1 0, h 1 1⟩⟩

lemma matGcd_mul_left (g : SL(2, ℤ)) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    matGcd (g.1 * M) = matGcd M := by
  have hdvd : ∀ (h : SL(2, ℤ)) (N : Matrix (Fin 2) (Fin 2) ℤ), matGcd N ∣ matGcd (h.1 * N) := by
    intro h N
    rw [← Int.natCast_dvd_natCast, dvd_matGcd_iff]
    intro i j
    have hent := (dvd_matGcd_iff (matGcd N) N).mp dvd_rfl
    simp only [mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_right (hent 0 j) _) (dvd_mul_of_dvd_right (hent 1 j) _)
  refine Nat.dvd_antisymm ?_ (hdvd g M)
  have h := hdvd g⁻¹ (g.1 * M)
  have heq : g⁻¹.1 * (g.1 * M) = M := by
    rw [← Matrix.mul_assoc, ← val_mul, inv_mul_cancel,
      val_one, Matrix.one_mul]
  rwa [heq] at h

lemma matGcd_mul_right (M : Matrix (Fin 2) (Fin 2) ℤ) (g : SL(2, ℤ)) :
    matGcd (M * g.1) = matGcd M := by
  have hdvd : ∀ (N : Matrix (Fin 2) (Fin 2) ℤ) (h : SL(2, ℤ)), matGcd N ∣ matGcd (N * h.1) := by
    intro N h
    rw [← Int.natCast_dvd_natCast, dvd_matGcd_iff]
    intro i j
    have hent := (dvd_matGcd_iff (matGcd N) N).mp dvd_rfl
    simp only [mul_apply, Fin.sum_univ_two]
    exact dvd_add (dvd_mul_of_dvd_left (hent i 0) _) (dvd_mul_of_dvd_left (hent i 1) _)
  refine Nat.dvd_antisymm ?_ (hdvd M g)
  have h := hdvd (M * g.1) g⁻¹
  have heq : M * g.1 * g⁻¹.1 = M := by
    rw [Matrix.mul_assoc, ← val_mul, mul_inv_cancel,
      val_one, Matrix.mul_one]
  rwa [heq] at h

lemma Mod2Eq.refl (M : Matrix (Fin 2) (Fin 2) ℤ) : Mod2Eq M M := fun _ _ => rfl
lemma Mod2Eq.symm {M N : Matrix (Fin 2) (Fin 2) ℤ} (h : Mod2Eq M N) : Mod2Eq N M :=
  fun i j => (h i j).symm
lemma Mod2Eq.trans {L M N : Matrix (Fin 2) (Fin 2) ℤ} (h1 : Mod2Eq L M) (h2 : Mod2Eq M N) :
    Mod2Eq L N := fun i j => (h1 i j).trans (h2 i j)

lemma Mod2Eq.mul_left {M N : Matrix (Fin 2) (Fin 2) ℤ} (A : Matrix (Fin 2) (Fin 2) ℤ)
    (h : Mod2Eq M N) : Mod2Eq (A * M) (A * N) := by
  intro i j
  simp only [mul_apply, Fin.sum_univ_two]
  rw [Int.add_emod, Int.mul_emod (A i 0), Int.mul_emod (A i 1), h 0 j, h 1 j,
    ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]

lemma Mod2Eq.mul_right {M N : Matrix (Fin 2) (Fin 2) ℤ} (A : Matrix (Fin 2) (Fin 2) ℤ)
    (h : Mod2Eq M N) : Mod2Eq (M * A) (N * A) := by
  intro i j
  simp only [mul_apply, Fin.sum_univ_two]
  rw [Int.add_emod, Int.mul_emod _ (A 0 j), Int.mul_emod _ (A 1 j), h i 0, h i 1,
    ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]

lemma Gamma2_Mod2Eq_one {g : SL(2, ℤ)} (hg : g ∈ Gamma 2) : Mod2Eq g.1 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := (mem_Gamma2_iff g).mp hg
  intro i j
  fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]

lemma Mod2Eq_Gamma2_mul_left {g : SL(2, ℤ)} (hg : g ∈ Gamma 2) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    Mod2Eq (g.1 * M) M := by
  simpa using (Gamma2_Mod2Eq_one hg).mul_right M

lemma Mod2Eq_Gamma2_mul_right {g : SL(2, ℤ)} (hg : g ∈ Gamma 2) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    Mod2Eq (M * g.1) M := by
  simpa using (Gamma2_Mod2Eq_one hg).mul_left M

lemma primClass_mul_Gamma2_left {D : ℤ} {M₀ M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M ∈ primClass D M₀) {g : SL(2, ℤ)} (hg : g ∈ Gamma 2) :
    g.1 * M ∈ primClass D M₀ :=
  ⟨by rw [det_mul, g.2, one_mul, hM.1],
   by unfold IsPrimMat; rw [matGcd_mul_left]; exact hM.2.1,
   (Mod2Eq_Gamma2_mul_left hg M).trans hM.2.2⟩

lemma primClass_mul_Gamma2_right {D : ℤ} {M₀ M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M ∈ primClass D M₀) {g : SL(2, ℤ)} (hg : g ∈ Gamma 2) :
    M * g.1 ∈ primClass D M₀ :=
  ⟨by rw [det_mul, g.2, mul_one, hM.1],
   by unfold IsPrimMat; rw [matGcd_mul_right]; exact hM.2.1,
   (Mod2Eq_Gamma2_mul_right hg M).trans hM.2.2⟩

/-- Hermite reduction: every `M ∈ M₂(ℤ)` with `det M > 0` factors as `h * [[p, u], [0, s]]`
with `h ∈ SL(2, ℤ)` and `p, s > 0`. -/
lemma hermite_upper {M : Matrix (Fin 2) (Fin 2) ℤ} (hD : 0 < M.det) :
    ∃ (h : SL(2, ℤ)) (p s : ℕ) (u : ℤ),
      0 < p ∧ 0 < s ∧ M = h.1 * !![(p : ℤ), u; 0, (s : ℤ)] := by
  set a := M 0 0
  set c := M 1 0
  set p : ℕ := Int.gcd a c
  have hp_pos : 0 < p := by
    refine Nat.pos_of_ne_zero ?_
    intro hp0
    have h0 : a = 0 ∧ c = 0 := by
      have ha : (p : ℤ) ∣ a := Int.gcd_dvd_left a c
      have hc : (p : ℤ) ∣ c := Int.gcd_dvd_right a c
      rw [hp0] at ha hc
      exact ⟨by simpa using ha, by simpa using hc⟩
    have : M.det = 0 := by simp [det_fin_two, a, c, h0.1, h0.2]
    omega
  have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  set a' : ℤ := a / (p : ℤ)
  set c' : ℤ := c / (p : ℤ)
  have ha' : a = a' * (p : ℤ) := (Int.ediv_mul_cancel (Int.gcd_dvd_left a c)).symm
  have hc' : c = c' * (p : ℤ) := (Int.ediv_mul_cancel (Int.gcd_dvd_right a c)).symm
  have hbez : (p : ℤ) = a * Int.gcdA a c + c * Int.gcdB a c := Int.gcd_eq_gcd_ab a c
  have hdet1 : a' * Int.gcdA a c + c' * Int.gcdB a c = 1 := by
    apply mul_right_cancel₀ hpz
    calc (a' * Int.gcdA a c + c' * Int.gcdB a c) * (p : ℤ)
        = a' * (p : ℤ) * Int.gcdA a c + c' * (p : ℤ) * Int.gcdB a c := by ring
      _ = a * Int.gcdA a c + c * Int.gcdB a c := by rw [← ha', ← hc']
      _ = 1 * (p : ℤ) := by rw [← hbez, one_mul]
  let k : SL(2, ℤ) := ⟨!![Int.gcdA a c, Int.gcdB a c; -c', a'], by
    simp only [det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    linarith⟩
  set N := k.1 * M
  have hN00 : N 0 0 = (p : ℤ) := by
    simp only [N, k, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    linarith
  have hN10 : N 1 0 = 0 := by
    simp only [N, k, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one]
    change -c' * a + a' * c = 0
    rw [ha', hc']; ring
  have hNdet : (p : ℤ) * N 1 1 = M.det := by
    have hd : N.det = M.det := by simp [N, det_mul, k.2]
    rw [det_fin_two, hN00, hN10] at hd
    linarith
  have hs_pos : 0 < N 1 1 := by nlinarith
  refine ⟨k⁻¹, p, (N 1 1).toNat, N 0 1, hp_pos, by omega, ?_⟩
  have hs_eq : (((N 1 1).toNat : ℕ) : ℤ) = N 1 1 := Int.toNat_of_nonneg hs_pos.le
  have hNeq : N = !![(p : ℤ), N 0 1; 0, (((N 1 1).toNat : ℕ) : ℤ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hN00, hN10, hs_eq]
  rw [← hNeq]
  simp only [N, sl2_inv_mul_left]

/-- Smith normal form for primitive `2 × 2` integer matrices of positive determinant `D`. -/
theorem smith_prim {D : ℤ} (hD : 0 < D) {M : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : M.det = D) (hprim : IsPrimMat M) :
    ∃ g₁ g₂ : SL(2, ℤ), M = g₁.1 * !![1, 0; 0, D] * g₂.1 := by
  let P : ℕ → Prop := fun m => 0 < m ∧
    ∃ h₁ h₂ : SL(2, ℤ), (h₁.1 * M * h₂.1) 0 0 = (m : ℤ)
  have hPex : ∃ m : ℕ, P m := by
    obtain ⟨h, p, s, u, hp, _, hM⟩ := hermite_upper (hdet.symm ▸ hD)
    refine ⟨p, hp, h⁻¹, 1, ?_⟩
    have : h⁻¹.1 * M * (1 : SL(2, ℤ)).1 = !![(p : ℤ), u; 0, (s : ℤ)] := by
      rw [hM, val_one, Matrix.mul_one, ← Matrix.mul_assoc,
        ← val_mul, inv_mul_cancel, val_one, Matrix.one_mul]
    rw [this]; rfl
  classical
  set m : ℕ := Nat.find hPex
  obtain ⟨hm_pos, h₁, h₂, hm00⟩ : P m := Nat.find_spec hPex
  have hmin : ∀ (k₁ k₂ : SL(2, ℤ)) (i j : Fin 2),
      (k₁.1 * M * k₂.1) i j ≠ 0 → m ≤ ((k₁.1 * M * k₂.1) i j).natAbs := by
    intro k₁ k₂ i j hne
    set N := k₁.1 * M * k₂.1
    suffices hex : ∃ a b : SL(2, ℤ), (a.1 * N * b.1) 0 0 = ((N i j).natAbs : ℤ) by
      obtain ⟨a, b, hab⟩ := hex
      refine Nat.find_min' hPex ⟨Int.natAbs_pos.mpr hne, a * k₁, k₂ * b, ?_⟩
      simpa [N, Matrix.mul_assoc] using hab
    have hmove : ∃ a b : SL(2, ℤ), (a.1 * N * b.1) 0 0 = N i j := by
      fin_cases i <;> fin_cases j
      · exact ⟨1, 1, by simp⟩
      · exact ⟨1, ModularGroup.S, by simp [ModularGroup.S, mul_apply, Fin.sum_univ_two]⟩
      · refine ⟨ModularGroup.S⁻¹, 1, ?_⟩
        change ((ModularGroup.S⁻¹ : SL(2, ℤ)).1 * N * (1 : SL(2, ℤ)).1) 0 0 = N 1 0
        rw [val_one, Matrix.mul_one, sl2_inv_expl]
        simp [ModularGroup.S, mul_apply, Fin.sum_univ_two]
      · refine ⟨ModularGroup.S⁻¹, ModularGroup.S, ?_⟩
        rw [Matrix.mul_assoc]; change ((ModularGroup.S⁻¹ : SL(2, ℤ)).1 * (N * ModularGroup.S.1)) 0 0 = N 1 1
        rw [sl2_inv_expl]
        simp [ModularGroup.S, mul_apply, Fin.sum_univ_two]
    obtain ⟨a, b, hab⟩ := hmove
    rcases le_or_gt 0 (N i j) with hnn | hneg
    · refine ⟨a, b, ?_⟩
      rw [hab]; omega
    · refine ⟨-a, b, ?_⟩
      have : ((-a : SL(2, ℤ)).1 * N * b.1) 0 0 = -((a.1 * N * b.1) 0 0) := by simp
      rw [this, hab]; omega
  have hmz_pos : (0 : ℤ) < (m : ℤ) := Nat.cast_pos.mpr hm_pos
  set N0 := h₁.1 * M * h₂.1
  set q1 : ℤ := N0 0 1 / (m : ℤ)
  have hr1 : N0 0 1 - q1 * (m : ℤ) = 0 := by
    have hrem : N0 0 1 - q1 * (m : ℤ) = N0 0 1 % (m : ℤ) := by
      have := Int.mul_ediv_add_emod (N0 0 1) (m : ℤ); linarith
    by_contra hne
    have hent : (h₁.1 * M * (h₂ * sl2Upper (-q1)).1) 0 1 = N0 0 1 - q1 * (m : ℤ) := by
      have : h₁.1 * M * (h₂ * sl2Upper (-q1)).1 = N0 * (sl2Upper (-q1)).1 := by
        simp [N0, Matrix.mul_assoc]
      rw [this]
      simp only [sl2Upper, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, hm00]
      ring
    have hle := hmin h₁ (h₂ * sl2Upper (-q1)) 0 1 (by rwa [hent])
    rw [hent, hrem] at hle
    have h0 : 0 ≤ N0 0 1 % (m : ℤ) := Int.emod_nonneg _ hmz_pos.ne'
    have hlt : N0 0 1 % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hmz_pos
    omega
  set h₂' := h₂ * sl2Upper (-q1)
  set N1 := h₁.1 * M * h₂'.1
  have hN1_00 : N1 0 0 = (m : ℤ) := by
    have : N1 = N0 * (sl2Upper (-q1)).1 := by simp [N1, N0, h₂', Matrix.mul_assoc]
    rw [this]; simp [sl2Upper, mul_apply, Fin.sum_univ_two, hm00]
  have hN1_01 : N1 0 1 = 0 := by
    have : N1 = N0 * (sl2Upper (-q1)).1 := by simp [N1, N0, h₂', Matrix.mul_assoc]
    rw [this]
    simp only [sl2Upper, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, hm00]
    linarith
  set q2 : ℤ := N1 1 0 / (m : ℤ)
  have hr2 : N1 1 0 - q2 * (m : ℤ) = 0 := by
    have hrem : N1 1 0 - q2 * (m : ℤ) = N1 1 0 % (m : ℤ) := by
      have := Int.mul_ediv_add_emod (N1 1 0) (m : ℤ); linarith
    by_contra hne
    have hent : ((sl2Lower (-q2) * h₁).1 * M * h₂'.1) 1 0 = N1 1 0 - q2 * (m : ℤ) := by
      have : (sl2Lower (-q2) * h₁).1 * M * h₂'.1 = (sl2Lower (-q2)).1 * N1 := by
        simp [N1, Matrix.mul_assoc]
      rw [this]
      simp only [sl2Lower, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, hN1_00]
      ring
    have hle := hmin (sl2Lower (-q2) * h₁) h₂' 1 0 (by rwa [hent])
    rw [hent, hrem] at hle
    have h0 : 0 ≤ N1 1 0 % (m : ℤ) := Int.emod_nonneg _ hmz_pos.ne'
    have hlt : N1 1 0 % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hmz_pos
    omega
  set h₁' := sl2Lower (-q2) * h₁
  set N2 := h₁'.1 * M * h₂'.1
  have hN2_00 : N2 0 0 = (m : ℤ) := by
    have : N2 = (sl2Lower (-q2)).1 * N1 := by simp [N2, N1, h₁', Matrix.mul_assoc]
    rw [this]; simp [sl2Lower, mul_apply, Fin.sum_univ_two, hN1_00]
  have hN2_01 : N2 0 1 = 0 := by
    have : N2 = (sl2Lower (-q2)).1 * N1 := by simp [N2, N1, h₁', Matrix.mul_assoc]
    rw [this]; simp [sl2Lower, mul_apply, Fin.sum_univ_two, hN1_01]
  have hN2_10 : N2 1 0 = 0 := by
    have : N2 = (sl2Lower (-q2)).1 * N1 := by simp [N2, N1, h₁', Matrix.mul_assoc]
    rw [this]
    simp only [sl2Lower, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val_fin_one, hN1_00]
    linarith
  have hdvd11 : (m : ℤ) ∣ N2 1 1 := by
    rw [Int.dvd_iff_emod_eq_zero]
    by_contra hne
    set q3 : ℤ := N2 1 1 / (m : ℤ)
    have hrem : N2 1 1 - q3 * (m : ℤ) = N2 1 1 % (m : ℤ) := by
      have := Int.mul_ediv_add_emod (N2 1 1) (m : ℤ); linarith
    have hent : ((sl2Upper 1 * h₁').1 * M * (h₂' * sl2Upper (-q3)).1) 0 1 =
        N2 1 1 % (m : ℤ) := by
      have : (sl2Upper 1 * h₁').1 * M * (h₂' * sl2Upper (-q3)).1 =
          (sl2Upper 1).1 * N2 * (sl2Upper (-q3)).1 := by simp [N2, Matrix.mul_assoc]
      rw [this, ← hrem]
      simp only [sl2Upper, mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, hN2_00, hN2_01, hN2_10]
      ring
    have hle := hmin (sl2Upper 1 * h₁') (h₂' * sl2Upper (-q3)) 0 1 (by rwa [hent])
    rw [hent] at hle
    have h0 : 0 ≤ N2 1 1 % (m : ℤ) := Int.emod_nonneg _ hmz_pos.ne'
    have hlt : N2 1 1 % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos _ hmz_pos
    omega
  have hm_dvd_gcd : (m : ℤ) ∣ (matGcd N2 : ℤ) := by
    rw [dvd_matGcd_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [hN2_00]
    · simp [hN2_01]
    · simp [hN2_10]
    · exact hdvd11
  have hgcd1 : matGcd N2 = 1 := by
    simp only [N2, matGcd_mul_right, matGcd_mul_left]
    exact hprim
  rw [hgcd1] at hm_dvd_gcd
  have hm1 : m = 1 := Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hm_dvd_gcd)
  have hN2_11 : N2 1 1 = D := by
    have hd : N2.det = D := by simp [N2, det_mul, hdet]
    rw [det_fin_two, hN2_00, hN2_01, hN2_10, hm1] at hd
    push_cast at hd; linarith
  have hN2_eq : N2 = !![1, 0; 0, D] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hN2_00, hN2_01, hN2_10, hN2_11, hm1]
  refine ⟨h₁'⁻¹, h₂'⁻¹, ?_⟩
  rw [← hN2_eq]
  simp only [N2]
  calc M = (h₁'⁻¹.1 * h₁'.1) * M * (h₂'.1 * h₂'⁻¹.1) := by
        rw [sl2_inv_mul_cancel, sl2_mul_inv_cancel, Matrix.one_mul, Matrix.mul_one]
    _ = h₁'⁻¹.1 * (h₁'.1 * M * h₂'.1) * h₂'⁻¹.1 := by simp [Matrix.mul_assoc]

private lemma diag_double_coset_odd {D : ℤ} (hodd : D % 2 = 1) (u₁ u₂ : SL(2, ℤ))
    (hmod : Mod2Eq (u₁.1 * !![1, 0; 0, D] * u₂.1) !![1, 0; 0, D]) :
    ∃ k₁ ∈ Gamma 2, ∃ k₂ ∈ Gamma 2,
      u₁.1 * !![1, 0; 0, D] * u₂.1 = k₁.1 * !![1, 0; 0, D] * k₂.1 := by
  let H : Subgroup SL(2, ℤ) :=
    { carrier := {g | ∃ k₁ ∈ Gamma 2, ∃ k₂ ∈ Gamma 2,
        g.1 * !![1, 0; 0, D] * (g⁻¹ : SL(2, ℤ)).1 = k₁.1 * !![1, 0; 0, D] * k₂.1}
      one_mem' := ⟨1, (Gamma 2).one_mem, 1, (Gamma 2).one_mem, by simp⟩
      mul_mem' := by
        rintro a b ⟨a₁, ha₁, a₂, ha₂, ha⟩ ⟨b₁, hb₁, b₂, hb₂, hb⟩
        have ha' : a * b₁ * a⁻¹ ∈ Gamma 2 := Gamma2_conj_mem hb₁ a
        have hb' : a * b₂ * a⁻¹ ∈ Gamma 2 := Gamma2_conj_mem hb₂ a
        refine ⟨(a * b₁ * a⁻¹) * a₁, mul_mem ha' ha₁, a₂ * (a * b₂ * a⁻¹), mul_mem ha₂ hb', ?_⟩
        have hmi : ((a * b)⁻¹ : SL(2, ℤ)).1 = (b⁻¹ : SL(2, ℤ)).1 * (a⁻¹ : SL(2, ℤ)).1 := by
          rw [_root_.mul_inv_rev]; rfl
        have h1 : (a * b).1 * !![1, 0; 0, D] * ((a * b)⁻¹ : SL(2, ℤ)).1 =
            a.1 * (b.1 * !![1, 0; 0, D] * (b⁻¹ : SL(2, ℤ)).1) * (a⁻¹ : SL(2, ℤ)).1 := by
          rw [hmi, val_mul]; simp only [Matrix.mul_assoc]
        rw [h1, hb]
        have h2 : a.1 * (b₁.1 * !![1, 0; 0, D] * b₂.1) * (a⁻¹ : SL(2, ℤ)).1 =
            (a * b₁ * a⁻¹).1 * (a.1 * !![1, 0; 0, D] * (a⁻¹ : SL(2, ℤ)).1) *
              (a * b₂ * a⁻¹).1 := by
          simp only [val_mul, Matrix.mul_assoc, sl2_inv_mul_left]
        rw [h2, ha]
        simp only [val_mul, Matrix.mul_assoc]
      inv_mem' := by
        rintro a ⟨a₁, ha₁, a₂, ha₂, ha⟩
        refine ⟨a⁻¹ * a₁⁻¹ * a, Gamma2_inv_conj_mem (inv_mem ha₁) a,
          a⁻¹ * a₂⁻¹ * a, Gamma2_inv_conj_mem (inv_mem ha₂) a, ?_⟩
        have heq : !![1, 0; 0, D] =
            (a₁⁻¹ : SL(2, ℤ)).1 * (a.1 * !![1, 0; 0, D] * (a⁻¹ : SL(2, ℤ)).1) *
              (a₂⁻¹ : SL(2, ℤ)).1 := by
          rw [ha]
          simp only [Matrix.mul_assoc, sl2_inv_mul_left, sl2_mul_inv_cancel, Matrix.mul_one]
        rw [inv_inv]
        conv_lhs => rw [heq]
        simp only [val_mul, Matrix.mul_assoc] }
  have hS : ModularGroup.S ∈ H := by
    let k₁ : SL(2, ℤ) := ⟨!![D, D - 1; D + 1, D], by simp [det_fin_two]; ring⟩
    let k₂ : SL(2, ℤ) := ⟨!![D ^ 2, 1 - D; -(D + 1), 1], by simp [det_fin_two]; ring⟩
    have hk₁ : k₁ ∈ Gamma 2 := (mem_Gamma2_iff k₁).mpr
      ⟨hodd, by change (D - 1) % 2 = 0; omega, by change (D + 1) % 2 = 0; omega, hodd⟩
    have hk₂ : k₂ ∈ Gamma 2 := (mem_Gamma2_iff k₂).mpr
      ⟨by change D ^ 2 % 2 = 1; rw [sq, Int.mul_emod, hodd]; norm_num,
       by change (1 - D) % 2 = 0; omega, by change -(D + 1) % 2 = 0; omega, rfl⟩
    refine ⟨k₁, hk₁, k₂, hk₂, ?_⟩
    rw [sl2_inv_expl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [k₁, k₂, ModularGroup.S] <;> ring
  have hT : ModularGroup.T ∈ H := by
    let k₂ : SL(2, ℤ) := sl2Upper (D - 1)
    have hk₂ : k₂ ∈ Gamma 2 := (mem_Gamma2_iff k₂).mpr
      ⟨rfl, by change (D - 1) % 2 = 0; omega, rfl, rfl⟩
    refine ⟨1, (Gamma 2).one_mem, k₂, hk₂, ?_⟩
    rw [sl2_inv_expl, val_one, Matrix.one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [k₂, sl2Upper, ModularGroup.T]; ring
  have hHtop : H = ⊤ := by
    rw [eq_top_iff, ← _root_.SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · exact hS
    · exact hT
  have hdiag : Mod2Eq !![1, 0; 0, D] (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [hodd]
  have hprod_mod : Mod2Eq (u₁ * u₂).1 (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    have h1 : Mod2Eq (u₁.1 * !![1, 0; 0, D] * u₂.1) (u₁.1 * 1 * u₂.1) :=
      (hdiag.mul_left u₁.1).mul_right u₂.1
    rw [Matrix.mul_one] at h1
    exact h1.symm.trans (hmod.trans hdiag)
  have hprod : u₁ * u₂ ∈ Gamma 2 :=
    (mem_Gamma2_iff _).mpr ⟨hprod_mod 0 0, hprod_mod 0 1, hprod_mod 1 0, hprod_mod 1 1⟩
  obtain ⟨k₁, hk₁, k₂, hk₂, hu₁⟩ : u₁ ∈ H := by rw [hHtop]; trivial
  refine ⟨k₁, hk₁, k₂ * (u₁ * u₂), mul_mem hk₂ hprod, ?_⟩
  have h1 : u₁.1 * !![1, 0; 0, D] * u₂.1 =
      (u₁.1 * !![1, 0; 0, D] * (u₁⁻¹ : SL(2, ℤ)).1) * (u₁.1 * u₂.1) := by
    simp only [Matrix.mul_assoc, sl2_inv_mul_left]
  rw [h1, hu₁]
  simp only [val_mul, Matrix.mul_assoc]

private lemma diag_double_coset_even {D : ℤ} (heven : D % 2 = 0) (u₁ u₂ : SL(2, ℤ))
    (hmod : Mod2Eq (u₁.1 * !![1, 0; 0, D] * u₂.1) !![1, 0; 0, D]) :
    ∃ k₁ ∈ Gamma 2, ∃ k₂ ∈ Gamma 2,
      u₁.1 * !![1, 0; 0, D] * u₂.1 = k₁.1 * !![1, 0; 0, D] * k₂.1 := by
  have heq0 : Mod2Eq (u₁.1 * !![1, 0; 0, (0 : ℤ)] * u₂.1) !![1, 0; 0, (0 : ℤ)] := by
    have hd0 : Mod2Eq !![1, 0; 0, D] !![1, 0; 0, (0 : ℤ)] := by
      intro i j; fin_cases i <;> fin_cases j <;> simp [heven]
    exact ((hd0.symm.mul_left u₁.1).mul_right u₂.1).trans (hmod.trans hd0)
  have e00 : (u₁.1 0 0 * u₂.1 0 0) % 2 = 1 := by simpa [mul_apply, Fin.sum_univ_two] using heq0 0 0
  have e01 : (u₁.1 0 0 * u₂.1 0 1) % 2 = 0 := by simpa [mul_apply, Fin.sum_univ_two] using heq0 0 1
  have e10 : (u₁.1 1 0 * u₂.1 0 0) % 2 = 0 := by simpa [mul_apply, Fin.sum_univ_two] using heq0 1 0
  have hu1_00 : u₁.1 0 0 % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (u₁.1 0 0) with h | h
    · rw [Int.mul_emod, h] at e00; norm_num at e00
    · exact h
  have hu2_00 : u₂.1 0 0 % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (u₂.1 0 0) with h | h
    · rw [Int.mul_emod, h] at e00; norm_num at e00
    · exact h
  have hu1_10 : u₁.1 1 0 % 2 = 0 := by
    rw [Int.mul_emod, hu2_00, mul_one, Int.emod_emod] at e10; exact e10
  have hu2_01 : u₂.1 0 1 % 2 = 0 := by
    rw [Int.mul_emod, hu1_00, one_mul, Int.emod_emod] at e01; exact e01
  have hu1_11 : u₁.1 1 1 % 2 = 1 := by
    have hd : (u₁.1 0 0 * u₁.1 1 1 - u₁.1 0 1 * u₁.1 1 0) % 2 = 1 := by
      have := sl2_det_expl u₁; omega
    rw [Int.sub_emod, Int.mul_emod (u₁.1 0 0), hu1_00, one_mul, Int.mul_emod (u₁.1 0 1),
      hu1_10, mul_zero] at hd
    omega
  have hu2_11 : u₂.1 1 1 % 2 = 1 := by
    have hd : (u₂.1 0 0 * u₂.1 1 1 - u₂.1 0 1 * u₂.1 1 0) % 2 = 1 := by
      have := sl2_det_expl u₂; omega
    rw [Int.sub_emod, Int.mul_emod (u₂.1 0 0), hu2_00, one_mul, Int.mul_emod (u₂.1 0 1),
      hu2_01, zero_mul] at hd
    omega
  obtain ⟨k₁, hk₁, r₁, hr₁, hl⟩ : ∃ k₁ ∈ Gamma 2, ∃ r₁ ∈ Gamma 2,
      u₁.1 * !![1, 0; 0, D] = k₁.1 * !![1, 0; 0, D] * r₁.1 := by
    rcases Int.emod_two_eq_zero_or_one (u₁.1 0 1) with hb | hb
    · exact ⟨u₁, (mem_Gamma2_iff u₁).mpr ⟨hu1_00, hb, hu1_10, hu1_11⟩, 1, (Gamma 2).one_mem,
        by simp⟩
    · have hk : u₁ * ModularGroup.T⁻¹ ∈ Gamma 2 := by
        have hm : (u₁ * ModularGroup.T⁻¹).1 = u₁.1 * !![1, -1; 0, 1] := by
          change u₁.1 * (ModularGroup.T⁻¹ : SL(2, ℤ)).1 = _
          rw [sl2_inv_expl]; rfl
        rw [mem_Gamma2_iff, hm]
        simp only [mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
          cons_val_one, cons_val_fin_one]
        omega
      have hr : sl2Upper D ∈ Gamma 2 := (mem_Gamma2_iff _).mpr ⟨rfl, heven, rfl, rfl⟩
      have hT : ModularGroup.T.1 * !![1, 0; 0, D] = !![1, 0; 0, D] * (sl2Upper D).1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, sl2Upper]
      refine ⟨u₁ * ModularGroup.T⁻¹, hk, sl2Upper D, hr, ?_⟩
      change u₁.1 * !![1, 0; 0, D] =
        (u₁.1 * (ModularGroup.T⁻¹ : SL(2, ℤ)).1) * !![1, 0; 0, D] * (sl2Upper D).1
      rw [Matrix.mul_assoc _ !![1, 0; 0, D], ← hT, Matrix.mul_assoc u₁.1, sl2_inv_mul_left]
  set v := r₁ * u₂
  have hrmod := Mod2Eq_Gamma2_mul_left hr₁ u₂.1
  have hv00 : v.1 0 0 % 2 = 1 := (hrmod 0 0).trans hu2_00
  have hv01 : v.1 0 1 % 2 = 0 := (hrmod 0 1).trans hu2_01
  have hv11 : v.1 1 1 % 2 = 1 := (hrmod 1 1).trans hu2_11
  obtain ⟨l₂, hl₂, k₂, hk₂, hr⟩ : ∃ l₂ ∈ Gamma 2, ∃ k₂ ∈ Gamma 2,
      !![1, 0; 0, D] * v.1 = l₂.1 * !![1, 0; 0, D] * k₂.1 := by
    rcases Int.emod_two_eq_zero_or_one (v.1 1 0) with hc | hc
    · exact ⟨1, (Gamma 2).one_mem, v, (mem_Gamma2_iff v).mpr ⟨hv00, hv01, hc, hv11⟩, by simp⟩
    · have hk : (sl2Lower 1)⁻¹ * v ∈ Gamma 2 := by
        have hm : ((sl2Lower 1)⁻¹ * v).1 = !![1, 0; -1, 1] * v.1 := by
          change ((sl2Lower 1)⁻¹ : SL(2, ℤ)).1 * v.1 = _
          rw [sl2_inv_expl]; rfl
        rw [mem_Gamma2_iff, hm]
        simp only [mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero,
          cons_val_one, cons_val_fin_one]
        omega
      have hld : sl2Lower D ∈ Gamma 2 := (mem_Gamma2_iff _).mpr ⟨rfl, rfl, heven, rfl⟩
      have hL : !![1, 0; 0, D] * (sl2Lower 1).1 = (sl2Lower D).1 * !![1, 0; 0, D] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [sl2Lower]
      refine ⟨sl2Lower D, hld, (sl2Lower 1)⁻¹ * v, hk, ?_⟩
      change !![1, 0; 0, D] * v.1 =
        (sl2Lower D).1 * !![1, 0; 0, D] * (((sl2Lower 1)⁻¹ : SL(2, ℤ)).1 * v.1)
      rw [← hL, Matrix.mul_assoc !![1, 0; 0, D], sl2_mul_inv_left]
  refine ⟨k₁ * l₂, mul_mem hk₁ hl₂, k₂, hk₂, ?_⟩
  have hstep : u₁.1 * !![1, 0; 0, D] * u₂.1 = k₁.1 * (!![1, 0; 0, D] * v.1) := by
    rw [hl]; change _ = k₁.1 * (!![1, 0; 0, D] * (r₁.1 * u₂.1))
    simp only [Matrix.mul_assoc]
  rw [hstep, hr]
  simp only [val_mul, Matrix.mul_assoc]

/-- `primClass D M₀` is a single `Γ(2)`-double coset `Γ(2) M₀ Γ(2)`! -/
theorem mem_primClass_iff_doubleCoset {D : ℤ} (hD : 0 < D) {M₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hM₀ : M₀ ∈ primClass D M₀) (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M ∈ primClass D M₀ ↔ ∃ h₁ ∈ Gamma 2, ∃ h₂ ∈ Gamma 2, M = h₁.1 * M₀ * h₂.1 := by
  constructor
  · intro hM
    obtain ⟨a₁, a₂, ha⟩ := smith_prim hD hM₀.1 hM₀.2.1
    obtain ⟨b₁, b₂, hb⟩ := smith_prim hD hM.1 hM.2.1
    set u₁ := a₁⁻¹ * b₁
    set u₂ := b₂ * a₂⁻¹
    have hmod : Mod2Eq (u₁.1 * !![1, 0; 0, D] * u₂.1) !![1, 0; 0, D] := by
      have h1 : u₁.1 * !![1, 0; 0, D] * u₂.1 =
          (a₁⁻¹ : SL(2, ℤ)).1 * M * (a₂⁻¹ : SL(2, ℤ)).1 := by
        rw [hb]; simp only [u₁, u₂, val_mul, Matrix.mul_assoc]
      have h2 : !![1, 0; 0, D] = (a₁⁻¹ : SL(2, ℤ)).1 * M₀ * (a₂⁻¹ : SL(2, ℤ)).1 := by
        rw [ha]
        simp only [Matrix.mul_assoc, sl2_inv_mul_left, sl2_mul_inv_cancel, Matrix.mul_one]
      rw [h1, h2]
      exact (hM.2.2.mul_left (a₁⁻¹ : SL(2, ℤ)).1).mul_right (a₂⁻¹ : SL(2, ℤ)).1
    obtain ⟨k₁, hk₁, k₂, hk₂, hk⟩ :
        ∃ k₁ ∈ Gamma 2, ∃ k₂ ∈ Gamma 2,
          u₁.1 * !![1, 0; 0, D] * u₂.1 = k₁.1 * !![1, 0; 0, D] * k₂.1 := by
      rcases Int.emod_two_eq_zero_or_one D with he | ho
      · exact diag_double_coset_even he u₁ u₂ hmod
      · exact diag_double_coset_odd ho u₁ u₂ hmod
    refine ⟨a₁ * k₁ * a₁⁻¹, Gamma2_conj_mem hk₁ a₁,
      a₂⁻¹ * k₂ * a₂, Gamma2_inv_conj_mem hk₂ a₂, ?_⟩
    have hM1 : M = a₁.1 * (u₁.1 * !![1, 0; 0, D] * u₂.1) * a₂.1 := by
      rw [hb]
      simp only [u₁, u₂, val_mul, Matrix.mul_assoc, sl2_mul_inv_left,
        sl2_inv_mul_cancel, Matrix.mul_one]
    rw [hM1, hk, ha]
    simp only [val_mul, Matrix.mul_assoc, sl2_inv_mul_left, sl2_mul_inv_left]
  · rintro ⟨h₁, hh₁, h₂, hh₂, rfl⟩
    exact primClass_mul_Gamma2_right (primClass_mul_Gamma2_left hM₀ hh₁) hh₂

/-! ## Part 2C: Canonical left-`Γ(2)`-coset representatives and Galois permutations -/

abbrev CanonParam := Fin 3 × ℕ × ℕ × ℕ

def canonMat (q : CanonParam) : Matrix (Fin 2) (Fin 2) ℤ :=
  (cuspRep q.1).1 * !![(q.2.1 : ℤ), (q.2.2.2 : ℤ); 0, (q.2.2.1 : ℤ)]

def canonParamSet (D : ℕ) (M₀ : Matrix (Fin 2) (Fin 2) ℤ) : Finset CanonParam :=
  (Finset.univ ×ˢ (Finset.Icc 1 D ×ˢ (Finset.Icc 1 D ×ˢ Finset.range (2 * D)))).filter
    fun q =>
      q.2.1 * q.2.2.1 = D ∧
      q.2.2.2 < 2 * q.2.2.1 ∧
      Nat.gcd q.2.1 (Nat.gcd q.2.2.2 q.2.2.1) = 1 ∧
      ∀ i j : Fin 2, canonMat q i j % 2 = M₀ i j % 2

lemma mem_canonParamSet {D : ℕ} (hD : 0 < D) {M₀ : Matrix (Fin 2) (Fin 2) ℤ} {q : CanonParam} :
    q ∈ canonParamSet D M₀ ↔
      q.2.1 * q.2.2.1 = D ∧
      q.2.2.2 < 2 * q.2.2.1 ∧
      Nat.gcd q.2.1 (Nat.gcd q.2.2.2 q.2.2.1) = 1 ∧
      Mod2Eq (canonMat q) M₀ := by
  simp only [canonParamSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    Finset.mem_Icc, Finset.mem_range, true_and, Mod2Eq]
  constructor
  · exact fun h => h.2
  · rintro ⟨hps, hu, hgcd, hmod⟩
    have hp1 : 1 ≤ q.2.1 := Nat.one_le_iff_ne_zero.mpr fun h0 => by simp [h0] at hps; omega
    have hs1 : 1 ≤ q.2.2.1 := Nat.one_le_iff_ne_zero.mpr fun h0 => by simp [h0] at hps; omega
    have hpD : q.2.1 ≤ D := by rw [← hps]; exact Nat.le_mul_of_pos_right _ hs1
    have hsD : q.2.2.1 ≤ D := by rw [← hps]; exact Nat.le_mul_of_pos_left _ hp1
    exact ⟨⟨⟨hp1, hpD⟩, ⟨hs1, hsD⟩, by omega⟩, hps, hu, hgcd, hmod⟩

lemma canonMat_mem_primClass {D : ℕ} (hD : 0 < D) {M₀ : Matrix (Fin 2) (Fin 2) ℤ}
    {q : CanonParam} (hq : q ∈ canonParamSet D M₀) :
    canonMat q ∈ primClass (D : ℤ) M₀ := by
  obtain ⟨hps, _, hgcd, hmod⟩ := (mem_canonParamSet hD).mp hq
  refine ⟨?_, ?_, hmod⟩
  · simp only [canonMat, det_mul, (cuspRep q.1).2, one_mul, det_fin_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, sub_zero]
    exact_mod_cast hps
  · unfold IsPrimMat
    change matGcd ((cuspRep q.1).1 * _) = 1
    rw [matGcd_mul_left]
    simp only [matGcd, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one,
      Int.natAbs_natCast, Int.natAbs_zero, Nat.gcd_zero_left]
    rwa [Nat.gcd_assoc]

lemma exists_canonParam_of_mem_primClass {D : ℕ} (hD : 0 < D) {M₀ M : Matrix (Fin 2) (Fin 2) ℤ}
    (hM : M ∈ primClass (D : ℤ) M₀) :
    ∃ q ∈ canonParamSet D M₀, ∃ g ∈ Gamma 2, M = g.1 * canonMat q := by
  have hDpos : (0 : ℤ) < M.det := by rw [hM.1]; exact_mod_cast hD
  obtain ⟨h, p, s, u₀, hp, hs, hMh⟩ := hermite_upper hDpos
  obtain ⟨c, e, g₀, hg₀, hh⟩ := cuspRep_T_decomp h
  set u₁ : ℤ := u₀ + (e.val : ℤ) * (s : ℤ)
  have hstep1 : M = g₀.1 * (cuspRep c).1 * !![(p : ℤ), u₁; 0, (s : ℤ)] := by
    rw [hMh, hh]
    have hTe : ((ModularGroup.T ^ (e.val : ℕ) : SL(2, ℤ)).1) * !![(p : ℤ), u₀; 0, (s : ℤ)] =
        !![(p : ℤ), u₁; 0, (s : ℤ)] := by
      fin_cases e
      · simp [u₁]
      · change (ModularGroup.T ^ 1 : SL(2, ℤ)).1 * _ = _; rw [pow_one]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [u₁, ModularGroup.T, mul_apply, Fin.sum_univ_two]
    simp only [val_mul, Matrix.mul_assoc]
    rw [hTe]
  have h2s : (0 : ℤ) < 2 * (s : ℤ) := by positivity
  set k : ℤ := u₁ / (2 * (s : ℤ))
  set r : ℤ := u₁ % (2 * (s : ℤ))
  have hr0 : 0 ≤ r := Int.emod_nonneg _ h2s.ne'
  have hr_lt : r < 2 * (s : ℤ) := Int.emod_lt_of_pos _ h2s
  have hu₁_eq : u₁ = r + 2 * k * (s : ℤ) := by
    have := Int.mul_ediv_add_emod u₁ (2 * (s : ℤ)); linarith
  set u : ℕ := r.toNat
  have hu_eq : (u : ℤ) = r := Int.toNat_of_nonneg hr0
  have hupper : !![(p : ℤ), u₁; 0, (s : ℤ)] =
      (sl2Upper (2 * k)).1 * !![(p : ℤ), (u : ℤ); 0, (s : ℤ)] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sl2Upper, mul_apply, Fin.sum_univ_two, hu₁_eq, hu_eq]
  set g : SL(2, ℤ) := g₀ * (cuspRep c * sl2Upper (2 * k) * (cuspRep c)⁻¹)
  have hg : g ∈ Gamma 2 := mul_mem hg₀
    (Gamma2_conj_mem (sl2Upper_mem_Gamma2 k) (cuspRep c))
  have hMg : M = g.1 * canonMat (c, p, s, u) := by
    rw [hstep1, hupper]
    simp only [g, canonMat, val_mul, Matrix.mul_assoc, sl2_inv_mul_left]
  have hcm : canonMat (c, p, s, u) ∈ primClass (D : ℤ) M₀ := by
    have : canonMat (c, p, s, u) = g⁻¹.1 * M := by
      rw [hMg, ← Matrix.mul_assoc, ← val_mul, inv_mul_cancel,
        val_one, Matrix.one_mul]
    rw [this]
    exact primClass_mul_Gamma2_left hM (inv_mem hg)
  have hu_lt : u < 2 * s := by
    have hlt' : (u : ℤ) < ((2 * s : ℕ) : ℤ) := by push_cast; rwa [hu_eq]
    exact Int.ofNat_lt.mp hlt'
  refine ⟨(c, p, s, u), (mem_canonParamSet hD).mpr ⟨?_, hu_lt, ?_, hcm.2.2⟩, g, hg, hMg⟩
  · have hd := hcm.1
    simp only [canonMat, det_mul, (cuspRep c).2, one_mul, det_fin_two, of_apply,
      cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, mul_zero, sub_zero] at hd
    exact_mod_cast hd
  · have hp1 : matGcd (canonMat (c, p, s, u)) = 1 := hcm.2.1
    unfold canonMat at hp1
    rw [matGcd_mul_left] at hp1
    rw [← Nat.gcd_assoc]; simpa [matGcd] using hp1

lemma canonParam_unique {D : ℕ} (hD : 0 < D) {M₀ : Matrix (Fin 2) (Fin 2) ℤ}
    {q₁ q₂ : CanonParam} (hq₁ : q₁ ∈ canonParamSet D M₀) (hq₂ : q₂ ∈ canonParamSet D M₀)
    {g : SL(2, ℤ)} (hg : g ∈ Gamma 2) (heq : g.1 * canonMat q₁ = canonMat q₂) :
    q₁ = q₂ := by
  rcases q₁ with ⟨c₁, p₁, s₁, u₁⟩
  rcases q₂ with ⟨c₂, p₂, s₂, u₂⟩
  obtain ⟨hps₁, hu₁, _, _⟩ := (mem_canonParamSet hD).mp hq₁
  obtain ⟨hps₂, hu₂, _, _⟩ := (mem_canonParamSet hD).mp hq₂
  have hp₁ : 0 < p₁ := Nat.pos_of_ne_zero fun h => by simp [h] at hps₁; omega
  have hp₂ : 0 < p₂ := Nat.pos_of_ne_zero fun h => by simp [h] at hps₂; omega
  have hs₁ : 0 < s₁ := Nat.pos_of_ne_zero fun h => by simp [h] at hps₁; omega
  set k : SL(2, ℤ) := (cuspRep c₂)⁻¹ * g * cuspRep c₁
  have hkmat : k.1 * !![(p₁ : ℤ), (u₁ : ℤ); 0, (s₁ : ℤ)] =
      !![(p₂ : ℤ), (u₂ : ℤ); 0, (s₂ : ℤ)] := by
    have hm := congrArg ((cuspRep c₂)⁻¹.1 * ·) heq
    simp only [canonMat, k, val_mul] at hm ⊢
    simpa only [Matrix.mul_assoc, sl2_inv_mul_left] using hm
  have hk10 : k.1 1 0 = 0 := by
    have h := congrFun (congrFun hkmat 1) 0
    simp only [mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (by positivity)
  have hkdet : k.1 0 0 * k.1 1 1 = 1 := by
    have := sl2_det_expl k; rw [hk10] at this; linarith
  have hk00_eq : k.1 0 0 * (p₁ : ℤ) = (p₂ : ℤ) := by
    have h := congrFun (congrFun hkmat 0) 0
    simpa [mul_apply, Fin.sum_univ_two] using h
  have hk00 : k.1 0 0 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hkdet with h | h
    · exact h
    · rw [h] at hk00_eq; omega
  have hk11 : k.1 1 1 = 1 := by nlinarith
  have hp_eq : p₁ = p₂ := by rw [hk00, one_mul] at hk00_eq; exact_mod_cast hk00_eq
  have hs_eq : s₁ = s₂ := by
    have h := congrFun (congrFun hkmat 1) 1
    simp only [mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, hk10, zero_mul, zero_add, hk11, one_mul] at h
    exact_mod_cast h
  have hu_rel : (u₁ : ℤ) + k.1 0 1 * (s₁ : ℤ) = (u₂ : ℤ) := by
    have h := congrFun (congrFun hkmat 0) 1
    simp only [mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
      cons_val_fin_one, hk00, one_mul] at h
    linarith
  -- Compare first columns of `cuspRep c₁` and `cuspRep c₂ * k` mod 2 to deduce `c₁ = c₂`.
  have hcol : Mod2Eq (cuspRep c₁).1 ((cuspRep c₂).1 * k.1) := by
    have hck : (cuspRep c₂).1 * k.1 = g.1 * (cuspRep c₁).1 := by
      simp only [k, val_mul, Matrix.mul_assoc, sl2_mul_inv_left]
    rw [hck]
    exact (Mod2Eq_Gamma2_mul_left hg (cuspRep c₁).1).symm
  have hc0 : (cuspRep c₁).1 0 0 % 2 = (cuspRep c₂).1 0 0 % 2 := by
    have h := hcol 0 0
    simp only [mul_apply, Fin.sum_univ_two, hk00, hk10, mul_one, mul_zero, add_zero] at h
    exact h
  have hc1 : (cuspRep c₁).1 1 0 % 2 = (cuspRep c₂).1 1 0 % 2 := by
    have h := hcol 1 0
    simp only [mul_apply, Fin.sum_univ_two, hk00, hk10, mul_one, mul_zero, add_zero] at h
    exact h
  have hc_eq : c₁ = c₂ := by
    fin_cases c₁ <;> fin_cases c₂ <;>
      simp [cuspRep_matrix_0, cuspRep_matrix_1, cuspRep_matrix_2] at hc0 hc1 ⊢
  subst hc_eq hp_eq hs_eq
  have hkG : k ∈ Gamma 2 := Gamma2_inv_conj_mem hg (cuspRep c₁)
  have hm_even : k.1 0 1 % 2 = 0 := ((mem_Gamma2_iff k).mp hkG).2.1
  have hu_eq : u₁ = u₂ := by
    obtain ⟨t, ht⟩ : ∃ t : ℤ, k.1 0 1 = 2 * t := ⟨k.1 0 1 / 2, by omega⟩
    rw [ht] at hu_rel
    have : t = 0 := by nlinarith
    rw [this] at hu_rel
    omega
  subst hu_eq
  rfl

lemma canonParamSet_nonempty {D : ℕ} (hD : 0 < D) {M₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hM₀ : M₀ ∈ primClass (D : ℤ) M₀) :
    (canonParamSet D M₀).Nonempty := by
  obtain ⟨q, hq, _⟩ := exists_canonParam_of_mem_primClass hD hM₀
  exact ⟨q, hq⟩

/-- Galois action of `v ∈ (ℤ / 2D ℤ)ˣ` on canonical representatives. -/
def galMap (v : ℕ) (q : CanonParam) : CanonParam :=
  (q.1, q.2.1, q.2.2.1, (v * q.2.2.2) % (2 * q.2.2.1))

lemma galMap_mem_canonParamSet {D : ℕ} (hD : 0 < D) {M₀ : Matrix (Fin 2) (Fin 2) ℤ}
    {v : ℕ} (hv : Nat.Coprime v (2 * D)) {q : CanonParam} (hq : q ∈ canonParamSet D M₀) :
    galMap v q ∈ canonParamSet D M₀ := by
  rcases q with ⟨c, p, s, u⟩
  obtain ⟨hps, hu, hgcd, hmod⟩ := (mem_canonParamSet hD).mp hq
  have hs : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at hps; omega
  have hv2 : Nat.Coprime v 2 := hv.coprime_dvd_right (dvd_mul_right 2 D)
  have hv_odd : v % 2 = 1 := by
    have h := hv2.gcd_eq_one
    rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
    · have : 2 ∣ Nat.gcd v 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) dvd_rfl
      omega
    · exact h1
  have hvs : Nat.Coprime v s :=
    hv.coprime_dvd_right (dvd_trans ⟨p, by linarith⟩ (dvd_mul_left D 2))
  refine (mem_canonParamSet hD).mpr ⟨hps, Nat.mod_lt _ (by omega), ?_, ?_⟩
  · change Nat.gcd p (Nat.gcd ((v * u) % (2 * s)) s) = 1
    have hgs : Nat.gcd ((v * u) % (2 * s)) s = Nat.gcd u s := by
      rw [Nat.gcd_comm, Nat.gcd_rec, Nat.mod_mod_of_dvd _ (dvd_mul_left s 2),
        ← Nat.gcd_rec, Nat.gcd_comm]
      exact hvs.gcd_mul_left_cancel u
    rwa [hgs]
  · refine Mod2Eq.trans ?_ hmod
    refine Mod2Eq.mul_left (cuspRep c).1 ?_
    have humod : (((v * u) % (2 * s) : ℕ) : ℤ) % 2 = (u : ℤ) % 2 := by
      have h1 : ((v * u) % (2 * s)) % 2 = u % 2 := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 s), Nat.mul_mod, hv_odd, one_mul, Nat.mod_mod]
      exact_mod_cast h1
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact humod
    · rfl
    · rfl

lemma galMap_comp {D : ℕ} {M₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (v₁ v₂ : ℕ) {q : CanonParam} (hq : q ∈ canonParamSet D M₀) :
    galMap v₁ (galMap v₂ q) = galMap (v₁ * v₂) q := by
  rcases q with ⟨c, p, s, u⟩
  simp only [galMap, Prod.mk.injEq, true_and]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, mul_assoc]

lemma galMap_congr {D : ℕ} (hD : 0 < D) {M₀ : Matrix (Fin 2) (Fin 2) ℤ}
    {v₁ v₂ : ℕ} (hcong : v₁ % (2 * D) = v₂ % (2 * D))
    {q : CanonParam} (hq : q ∈ canonParamSet D M₀) :
    galMap v₁ q = galMap v₂ q := by
  rcases q with ⟨c, p, s, u⟩
  obtain ⟨hps, _, _, _⟩ := (mem_canonParamSet hD).mp hq
  have hdvd : 2 * s ∣ 2 * D := ⟨p, by linarith⟩
  have hcs : v₁ % (2 * s) = v₂ % (2 * s) := by
    rw [← Nat.mod_mod_of_dvd v₁ hdvd, hcong, Nat.mod_mod_of_dvd v₂ hdvd]
  simp only [galMap, Prod.mk.injEq, true_and]
  rw [Nat.mul_mod, hcs, ← Nat.mul_mod]

lemma galMap_one {D : ℕ} (hD : 0 < D) {M₀ : Matrix (Fin 2) (Fin 2) ℤ}
    {q : CanonParam} (hq : q ∈ canonParamSet D M₀) :
    galMap 1 q = q := by
  rcases q with ⟨c, p, s, u⟩
  obtain ⟨_, hu, _, _⟩ := (mem_canonParamSet hD).mp hq
  simp [galMap, Nat.mod_eq_of_lt hu]

/-- For each unit `v : (ZMod (2 * D))ˣ`, `galMap v.val.val` is a bijection on `canonParamSet D M₀`. -/
def galPerm {D : ℕ} (hD : 0 < D) (M₀ : Matrix (Fin 2) (Fin 2) ℤ) (v : (ZMod (2 * D))ˣ) :
    Equiv.Perm {q // q ∈ canonParamSet D M₀} := by
  have : NeZero (2 * D) := ⟨by omega⟩
  have hcop : ∀ u : (ZMod (2 * D))ˣ, Nat.Coprime (u : ZMod (2 * D)).val (2 * D) :=
    fun u => ZMod.val_coe_unit_coprime u
  have hinv : ∀ (u w : (ZMod (2 * D))ˣ), u * w = 1 →
      ((u : ZMod (2 * D)).val * (w : ZMod (2 * D)).val) % (2 * D) = 1 % (2 * D) := by
    intro u w huw
    rw [← ZMod.val_mul, ← Units.val_mul, huw, Units.val_one, ZMod.val_one'' (by omega : 2 * D ≠ 1),
      Nat.mod_eq_of_lt (by omega : 1 < 2 * D)]
  exact
    { toFun := fun q => ⟨galMap (v : ZMod (2 * D)).val q.1,
        galMap_mem_canonParamSet hD (hcop v) q.2⟩
      invFun := fun q => ⟨galMap ((v⁻¹ : (ZMod (2 * D))ˣ) : ZMod (2 * D)).val q.1,
        galMap_mem_canonParamSet hD (hcop v⁻¹) q.2⟩
      left_inv := fun q => Subtype.ext (by
        dsimp only
        rw [galMap_comp _ _ q.2, galMap_congr hD (hinv v⁻¹ v (inv_mul_cancel v)) q.2,
          galMap_one hD q.2])
      right_inv := fun q => Subtype.ext (by
        dsimp only
        rw [galMap_comp _ _ q.2, galMap_congr hD (hinv v v⁻¹ (mul_inv_cancel v)) q.2,
          galMap_one hD q.2]) }

lemma galMap_mul_p_mod {D : ℕ} (hD : 0 < D) {M₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (v : ℕ) {q : CanonParam} (hq : q ∈ canonParamSet D M₀) :
    (q.2.1 * (galMap v q).2.2.2) % (2 * D) = (q.2.1 * (v * q.2.2.2)) % (2 * D) := by
  rcases q with ⟨c, p, s, u⟩
  obtain ⟨hps, _, _, _⟩ := (mem_canonParamSet hD).mp hq
  have h2D : 2 * D = p * (2 * s) := by linarith
  simp only [galMap]
  rw [h2D, Nat.mul_mod_mul_left, Nat.mod_mod, ← Nat.mul_mod_mul_left]

end MO478669P2

noncomputable section

namespace MO478669P3

open Polynomial
open scoped BigOperators

/-! ## Part 3A: Elementary cyclotomic rationality criterion (zero Galois imports needed!) -/

/-- If `ζ ∈ ℂ` is a primitive `N`-th root of unity (`0 < N`), `P ∈ ℚ[X]`, and
`P(ζ^v) = P(ζ)` for every unit `v ∈ (ℤ / N ℤ)ˣ`, then `P(ζ) ∈ ℚ`. -/
theorem rat_of_cyclotomic_fixed {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (P : ℚ[X]) (hfix : ∀ v : (ZMod N)ˣ, Polynomial.aeval (ζ ^ (v : ZMod N).val) P =
      Polynomial.aeval ζ P) :
    ∃ q : ℚ, (q : ℂ) = Polynomial.aeval ζ P := by
  have : NeZero N := ⟨hN.ne'⟩
  set Φ : ℚ[X] := Polynomial.cyclotomic N ℚ
  have hΦm : Φ.Monic := Polynomial.cyclotomic.monic N ℚ
  set R : ℚ[X] := P %ₘ Φ
  have hdeg : R.degree < Φ.degree := Polynomial.degree_modByMonic_lt P hΦm
  have hΦdeg : Φ.degree = (N.totient : WithBot ℕ) := Polynomial.degree_cyclotomic N ℚ
  rw [hΦdeg] at hdeg
  have hReval : ∀ v : (ZMod N)ˣ,
      Polynomial.aeval (ζ ^ (v : ZMod N).val) R = Polynomial.aeval ζ P := by
    intro v
    have hcop : Nat.Coprime (v : ZMod N).val N := ZMod.val_coe_unit_coprime v
    have hζv : IsPrimitiveRoot (ζ ^ (v : ZMod N).val) N := hζ.pow_of_coprime _ hcop
    have hroot : Polynomial.aeval (ζ ^ (v : ZMod N).val) Φ = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
      exact (hζv.isRoot_cyclotomic hN).eq_zero
    have hdiv : P %ₘ Φ + Φ * (P /ₘ Φ) = P := Polynomial.modByMonic_add_div P Φ
    have hev := congrArg (Polynomial.aeval (ζ ^ (v : ZMod N).val)) hdiv
    simp only [map_add, map_mul, hroot, zero_mul, add_zero] at hev
    exact hev.trans (hfix v)
  set x : ℂ := Polynomial.aeval ζ P
  set G : ℂ[X] := R.map (algebraMap ℚ ℂ) - Polynomial.C x
  have hGroot : ∀ v : (ZMod N)ˣ, G.eval (ζ ^ (v : ZMod N).val) = 0 := by
    intro v
    simp only [G, eval_sub, eval_map, eval_C, ← Polynomial.aeval_def, hReval v, x, sub_self]
  by_cases hR0 : R = 0
  · refine ⟨0, ?_⟩
    have h1 := hReval 1
    simp only [hR0, map_zero] at h1
    simpa using h1
  · have hRnat : R.natDegree < N.totient := by
      rw [Polynomial.degree_eq_natDegree hR0] at hdeg
      exact WithBot.coe_lt_coe.mp hdeg
    by_cases htot : N.totient = 1
    · have hRn0 : R.natDegree = 0 := by omega
      refine ⟨R.coeff 0, ?_⟩
      have hRc : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hRn0
      have h1 := hReval 1
      rw [hRc, Polynomial.aeval_C] at h1
      exact h1
    · have htot_pos : 0 < N.totient := Nat.totient_pos.mpr hN
      have htot2 : 2 ≤ N.totient := by omega
      have hGdeg : G.natDegree < N.totient := by
        refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) ?_
        rw [Polynomial.natDegree_map (algebraMap ℚ ℂ), Polynomial.natDegree_C]
        omega
      have hG0 : G = 0 := by
        by_contra hne
        let f : (ZMod N)ˣ → ℂ := fun v => ζ ^ (v : ZMod N).val
        have hinj : Function.Injective f := by
          intro v₁ v₂ hfv
          have hlt1 : (v₁ : ZMod N).val < N := ZMod.val_lt _
          have hlt2 : (v₂ : ZMod N).val < N := ZMod.val_lt _
          have hveq : (v₁ : ZMod N).val = (v₂ : ZMod N).val :=
            hζ.pow_inj hlt1 hlt2 hfv
          exact Units.ext (ZMod.val_injective N hveq)
        let S : Finset ℂ := Finset.univ.image f
        have hScard : S.card = N.totient := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
            ZMod.card_units_eq_totient]
        have hsub : S.val ⊆ G.roots := by
          rw [Multiset.subset_iff]
          intro z hz
          have hzS : z ∈ S := hz
          obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hzS
          exact (Polynomial.mem_roots hne).mpr (hGroot v)
        have hle1 : S.card ≤ G.roots.card :=
          Multiset.card_le_card (Finset.val_le_iff_val_subset.mpr hsub)
        have hle2 : G.roots.card ≤ G.natDegree := Polynomial.card_roots' G
        omega
      have hReq : R.map (algebraMap ℚ ℂ) = Polynomial.C x := sub_eq_zero.mp hG0
      refine ⟨R.coeff 0, ?_⟩
      have hc := congrArg (fun Q : ℂ[X] => Q.coeff 0) hReq
      simpa using hc

/-- Given an `ι`-indexed family of formal power series `n ↦ (P i n)(ζ)` permuted under `ζ ↦ ζ^v`
for every `v ∈ (ℤ / N ℤ)ˣ`, every coefficient of every elementary symmetric power series lies in
`ℚ`. -/
def symmTuples {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (m : ℕ) : Finset (ι → ℕ) :=
  (Fintype.piFinset fun i : ι => if i ∈ s then Finset.range (m + 1) else {0}).filter
    fun f => ∑ i ∈ s, f i = m

lemma elem_symm_series_coeff_rat {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ} (hN : 0 < N)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (P : ι → ℕ → ℚ[X])
    (hperm : ∀ v : (ZMod N)ˣ, ∃ σ : Equiv.Perm ι, ∀ (i : ι) (n : ℕ),
      Polynomial.aeval (ζ ^ (v : ZMod N).val) (P i n) = Polynomial.aeval ζ (P (σ i) n))
    (k m : ℕ) :
    ∃ q : ℚ, (q : ℂ) =
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard k,
        ∑ f ∈ symmTuples s m,
          ∏ i ∈ s, Polynomial.aeval ζ (P i (f i)) := by
  let Q : ℚ[X] :=
    ∑ s ∈ (Finset.univ : Finset ι).powersetCard k,
      ∑ f ∈ symmTuples s m, ∏ i ∈ s, P i (f i)
  have hfix : ∀ v : (ZMod N)ˣ,
      Polynomial.aeval (ζ ^ (v : ZMod N).val) Q = Polynomial.aeval ζ Q := by
    intro v
    obtain ⟨σ, hσ⟩ := hperm v
    simp only [Q, map_sum, map_prod]
    refine Finset.sum_bij (fun s _ => s.map σ.toEmbedding) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powersetCard] at hs ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hs.2]⟩
    · intro s₁ _ s₂ _ h
      exact Finset.map_injective σ.toEmbedding h
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      refine ⟨t.map σ.symm.toEmbedding,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, ht.2]⟩, ?_⟩
      ext j; simp
    · intro s _
      refine Finset.sum_bij (fun f _ => fun j => f (σ.symm j)) ?_ ?_ ?_ ?_
      · intro f hf
        simp only [symmTuples, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_map_equiv] at hf ⊢
        refine ⟨fun j => by simpa using hf.1 (σ.symm j), ?_⟩
        rw [Finset.sum_map]; simpa using hf.2
      · intro f₁ _ f₂ _ h
        funext i; simpa using congrFun h (σ i)
      · intro g hg
        refine ⟨fun i => g (σ i), ?_, by funext j; simp⟩
        simp only [symmTuples, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_map_equiv] at hg ⊢
        refine ⟨fun i => by simpa using hg.1 (σ i), ?_⟩
        have h2 := hg.2; rw [Finset.sum_map] at h2; simpa using h2
      · intro f _
        rw [Finset.prod_map]
        refine Finset.prod_congr rfl fun i _ => ?_
        change Polynomial.aeval (ζ ^ (v : ZMod N).val) (P i (f i)) =
          Polynomial.aeval ζ (P (σ i) (f (σ.symm (σ i))))
        rw [Equiv.symm_apply_apply, hσ i (f i)]
  obtain ⟨q, hq⟩ := rat_of_cyclotomic_fixed hN hζ Q hfix
  exact ⟨q, hq.trans (by simp [Q])⟩

/-! ## Part 3B: Bivariate polynomials `ℚ[X][Y]`, primitive clearing, and `realAlgClosureQ` -/

def evalPlaneQ (P : MvPolynomial (Fin 2) ℚ) (z : ℂ) : ℝ :=
  MvPolynomial.eval ![z.re, z.im] (MvPolynomial.map (algebraMap ℚ ℝ) P)

def realAlgClosureQ (S : Set ℂ) : Set ℂ :=
  {z : ℂ | ∀ P : MvPolynomial (Fin 2) ℚ, (∀ w ∈ S, evalPlaneQ P w = 0) → evalPlaneQ P z = 0}

def bivMapC (Λ : Polynomial (Polynomial ℚ)) : Polynomial (Polynomial ℂ) :=
  Λ.map (Polynomial.mapRingHom (algebraMap ℚ ℂ))

def evalBivC (Q : Polynomial (Polynomial ℂ)) (x y : ℂ) : ℂ :=
  (Q.map (Polynomial.evalRingHom x)).eval y

lemma evalBivC_C (p : ℂ[X]) (x y : ℂ) : evalBivC (Polynomial.C p) x y = p.eval x := by
  simp [evalBivC]

lemma evalBivC_X (x y : ℂ) : evalBivC Polynomial.X x y = y := by
  simp [evalBivC]

lemma evalBivC_add (Q₁ Q₂ : Polynomial (Polynomial ℂ)) (x y : ℂ) :
    evalBivC (Q₁ + Q₂) x y = evalBivC Q₁ x y + evalBivC Q₂ x y := by
  simp [evalBivC]

lemma evalBivC_mul (Q₁ Q₂ : Polynomial (Polynomial ℂ)) (x y : ℂ) :
    evalBivC (Q₁ * Q₂) x y = evalBivC Q₁ x y * evalBivC Q₂ x y := by
  simp [evalBivC]

def evalBivCRingHom (x y : ℂ) : Polynomial (Polynomial ℂ) →+* ℂ :=
  (Polynomial.evalRingHom y).comp (Polynomial.mapRingHom (Polynomial.evalRingHom x))

lemma evalBivCRingHom_apply (Q : Polynomial (Polynomial ℂ)) (x y : ℂ) :
    evalBivCRingHom x y Q = evalBivC Q x y := rfl

lemma bivMapC_ne_zero {Λ : Polynomial (Polynomial ℚ)} (hΛ : Λ ≠ 0) : bivMapC Λ ≠ 0 := by
  intro h0
  apply hΛ
  ext k j
  have hk : (bivMapC Λ).coeff k = 0 := by rw [h0]; simp
  simp only [bivMapC, coeff_map, coe_mapRingHom] at hk
  have hj := congrArg (fun p : ℂ[X] => p.coeff j) hk
  simp only [coeff_map, coeff_zero] at hj
  exact (algebraMap ℚ ℂ).injective (by simpa using hj)

/-- Clearing the content in `ℚ[X]` (a PID / EuclideanDomain) produces a primitive polynomial
`Λ` whose image `bivMapC Λ` in `ℂ[X][Y]` is ALSO primitive! -/
lemma primPart_and_bivMapC_isPrimitive (Λ₀ : Polynomial (Polynomial ℚ)) (hΛ₀ : Λ₀ ≠ 0) :
    ∃ (g : ℚ[X]) (Λ : Polynomial (Polynomial ℚ)),
      g ≠ 0 ∧ Λ₀ = Polynomial.C g * Λ ∧ Λ.IsPrimitive ∧ (bivMapC Λ).IsPrimitive := by
  classical
  -- Use `Finset.gcd` over `Λ₀.support` in `EuclideanDomain ℚ[X]`.
  let g : ℚ[X] := Λ₀.support.gcd Λ₀.coeff
  have hg_dvd : ∀ k : ℕ, g ∣ Λ₀.coeff k := by
    intro k
    by_cases hk : k ∈ Λ₀.support
    · exact Finset.gcd_dvd hk
    · rw [Polynomial.notMem_support_iff.mp hk]; exact dvd_zero g
  have hg0 : g ≠ 0 := by
    intro h0
    have hexk : ∃ k : ℕ, Λ₀.coeff k ≠ 0 := by
      by_contra hall; apply hΛ₀; refine Polynomial.ext fun k => ?_;
      rw [coeff_zero]; exact not_not.mp fun hk => hall ⟨k, hk⟩
    obtain ⟨k, hk⟩ := hexk
    have hd := hg_dvd k
    rw [h0, zero_dvd_iff] at hd
    exact hk hd
  have hex : ∀ k : ℕ, ∃ q : ℚ[X], Λ₀.coeff k = g * q := fun k => hg_dvd k
  choose q hq using hex
  let Λ : Polynomial (Polynomial ℚ) :=
    ∑ k ∈ Λ₀.support, Polynomial.monomial k (q k)
  have hcoeff : ∀ k : ℕ, Λ₀.coeff k = g * Λ.coeff k := by
    intro k
    simp only [Λ, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
    by_cases hk : Λ₀.coeff k = 0
    · simp [hk]
    · rw [if_pos hk, ← hq k]
  have hfac : Λ₀ = Polynomial.C g * Λ := by
    ext k
    rw [coeff_C_mul, hcoeff k]
  have hcop : ∀ d : ℚ[X], (∀ k : ℕ, d ∣ Λ.coeff k) → IsUnit d := by
    intro d hd
    have hgd : g * d ∣ g := by
      refine Finset.dvd_gcd fun k _ => ?_
      rw [hcoeff k]
      exact mul_dvd_mul_left g (hd k)
    rcases hgd with ⟨u, hu⟩
    have hdu : d * u = 1 := mul_left_cancel₀ hg0 (by linear_combination -hu)
    exact IsUnit.of_mul_eq_one u hdu
  have hprimQ : Λ.IsPrimitive := isPrimitive_iff_isUnit_of_C_dvd.mpr fun d hd =>
    hcop d fun k => by
      rcases hd with ⟨H, hH⟩
      have := congrArg (fun P : Polynomial (Polynomial ℚ) => P.coeff k) hH
      rw [coeff_C_mul] at this
      exact ⟨H.coeff k, this⟩
  -- Bezout in PID `ℚ[X]`: `Ideal.span (Set.range Λ.coeff) = ⊤`, so `1` is a combination of coeffs!
  have hspan : Ideal.span (Set.range Λ.coeff) = ⊤ := by
    obtain ⟨d, hd⟩ := (Submodule.IsPrincipal.principal (Ideal.span (Set.range Λ.coeff)))
    have hd_dvd : ∀ k : ℕ, d ∣ Λ.coeff k := fun k => by
      have hmem : Λ.coeff k ∈ Ideal.span (Set.range Λ.coeff) :=
        Ideal.subset_span ⟨k, rfl⟩
      rw [hd, Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨u, hu⟩; exact ⟨u, by rw [← hu, smul_eq_mul, mul_comm]⟩
    have hdu : IsUnit d := hcop d hd_dvd
    change Ideal.span (Set.range Λ.coeff) = (⊤ : Ideal ℚ[X])
    have hd' : Ideal.span (Set.range Λ.coeff) = Ideal.span ({d} : Set ℚ[X]) := hd
    rw [hd', Ideal.span_singleton_eq_top.mpr hdu]
  have hprimC : (bivMapC Λ).IsPrimitive := by
    refine isPrimitive_iff_isUnit_of_C_dvd.mpr fun p hp => ?_
    have hp_dvd : ∀ k : ℕ, p ∣ (bivMapC Λ).coeff k := fun k => by
      rcases hp with ⟨H, hH⟩
      have := congrArg (fun P : Polynomial (Polynomial ℂ) => P.coeff k) hH
      rw [coeff_C_mul] at this
      exact ⟨H.coeff k, this⟩
    have h1mem : (1 : ℚ[X]) ∈ Ideal.span (Set.range Λ.coeff) := by rw [hspan]; trivial
    have hp_mem : ∀ x ∈ Ideal.span (Set.range Λ.coeff),
        p ∣ x.map (algebraMap ℚ ℂ) := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨k, rfl⟩
        simpa [bivMapC] using hp_dvd k
      · simp
      · intro a b _ _ ha hb
        rw [Polynomial.map_add]; exact dvd_add ha hb
      · intro a b _ hb
        rw [smul_eq_mul, Polynomial.map_mul]; exact dvd_mul_of_dvd_right hb _
    have hp1 : p ∣ 1 := by have h := hp_mem 1 h1mem; rwa [Polynomial.map_one] at h
    exact isUnit_of_dvd_one hp1
  exact ⟨g, Λ, hg0, hfac, hprimQ, hprimC⟩

/-- Bézout elimination in `ℂ(X)[Y]`: if `F ∈ ℂ[X][Y]` is primitive and irreducible with
`1 ≤ F.natDegree`, and `S ⊆ ℂ` is infinite with `F(w, conj w) = 0` and `Q(w, conj w) = 0`
for all `w ∈ S`, then `F ∣ Q` in `ℂ[X][Y]`. -/
theorem dvd_of_infinite_conj_zeros {F Q : Polynomial (Polynomial ℂ)}
    (hFprim : F.IsPrimitive) (hFirr : Irreducible F)
    {S : Set ℂ} (hSinf : S.Infinite)
    (hFS : ∀ w ∈ S, evalBivC F w (starRingEnd ℂ w) = 0)
    (hQS : ∀ w ∈ S, evalBivC Q w (starRingEnd ℂ w) = 0) :
    F ∣ Q := by
  by_contra hndvd
  let ι : Polynomial ℂ →+* FractionRing (Polynomial ℂ) := algebraMap _ _
  have hFirrK : Irreducible (F.map ι) :=
    (IsPrimitive.irreducible_iff_irreducible_map_fraction_map hFprim).mp hFirr
  have hndvdK : ¬ (F.map ι ∣ Q.map ι) := by
    intro hdK
    exact hndvd ((IsPrimitive.dvd_iff_fraction_map_dvd_fraction_map (K := FractionRing (Polynomial ℂ)) hFprim).mpr hdK)
  have hcop : IsCoprime (F.map ι) (Q.map ι) :=
    EuclideanDomain.isCoprime_of_dvd (x := F.map ι) (y := Q.map ι)
      (fun h => hFirrK.ne_zero h.1) fun u hu _ huF huQ =>
      hndvdK (by
        rcases huF with ⟨v, hv⟩
        rcases hFirrK.isUnit_or_isUnit hv with h1 | h2
        · exact (hu h1).elim
        ·
          have hv' : IsUnit v := h2
          rcases hv'.exists_right_inv with ⟨w, hw⟩
          have hFu : F.map ι ∣ u := ⟨w, by rw [hv, mul_assoc, hw, mul_one]⟩
          exact dvd_trans hFu huQ)
  obtain ⟨a, b, hab⟩ := hcop
  -- Clear denominators of `a, b ∈ K[Y]` using nonzero elements of `ℂ[X]`.
  have hclear : ∀ P : Polynomial (FractionRing (Polynomial ℂ)), ∃ d : Polynomial ℂ, d ≠ 0 ∧
      ∃ A : Polynomial (Polynomial ℂ), A.map ι = Polynomial.C (ι d) * P := by
    intro P
    refine Polynomial.induction_on' P ?_ ?_
    · rintro P₁ P₂ ⟨d₁, hd₁, A₁, hA₁⟩ ⟨d₂, hd₂, A₂, hA₂⟩
      refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂,
        Polynomial.C d₂ * A₁ + Polynomial.C d₁ * A₂, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA₁, hA₂, map_mul]
      ring
    · intro n c
      obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj (nonZeroDivisors (Polynomial ℂ)) c
      have ht0 : (t : Polynomial ℂ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp t.2
      refine ⟨(t : Polynomial ℂ), ht0, Polynomial.monomial n r, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, mul_comm (ι (t : Polynomial ℂ)) c, hrt]
  obtain ⟨d₁, hd₁, A, hA⟩ := hclear a
  obtain ⟨d₂, hd₂, B, hB⟩ := hclear b
  set d : Polynomial ℂ := d₁ * d₂
  have hd0 : d ≠ 0 := mul_ne_zero hd₁ hd₂
  let A' : Polynomial (Polynomial ℂ) := Polynomial.C d₂ * A
  let B' : Polynomial (Polynomial ℂ) := Polynomial.C d₁ * B
  have hbezK : (A' * F + B' * Q).map ι = (Polynomial.C d).map ι := by
    have hlhs : (A' * F + B' * Q).map ι =
        Polynomial.C (ι d₁) * Polynomial.C (ι d₂) * (a * F.map ι + b * Q.map ι) := by
      simp only [A', B', Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB]
      ring
    rw [hlhs, hab, mul_one, ← Polynomial.C_mul, ← map_mul, Polynomial.map_C]
  have hbez : A' * F + B' * Q = Polynomial.C d :=
    Polynomial.map_injective ι (IsFractionRing.injective (Polynomial ℂ) (FractionRing (Polynomial ℂ))) hbezK
  have hdS : ∀ w ∈ S, d.eval w = 0 := by
    intro w hw
    have hev := congrArg (fun P => evalBivC P w (starRingEnd ℂ w)) hbez
    simp only [evalBivC_add, evalBivC_mul, evalBivC_C, hFS w hw, hQS w hw, mul_zero,
      add_zero] at hev
    exact hev.symm
  have hsub : S ⊆ (d.roots.toFinset : Set ℂ) := fun w hw => by
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hd0).mpr (hdS w hw))
  exact hSinf (Set.Finite.subset (Finset.finite_toSet _) hsub)

/-- Convert `P ∈ ℚ[x, y]` to `toBivC P ∈ ℂ[X][Y]` via `x = (X + Y)/2`, `y = -i (X - Y)/2`. -/
def toBivC (P : MvPolynomial (Fin 2) ℚ) : Polynomial (Polynomial ℂ) :=
  MvPolynomial.eval₂Hom
    (Polynomial.C.comp (Polynomial.C.comp (algebraMap ℚ ℂ)))
    ![Polynomial.C (Polynomial.C (1 / 2 : ℂ)) * (Polynomial.C Polynomial.X + Polynomial.X),
      Polynomial.C (Polynomial.C (-Complex.I / 2 : ℂ)) *
        (Polynomial.C Polynomial.X - Polynomial.X)]
    P

lemma evalBivC_toBivC_conj (P : MvPolynomial (Fin 2) ℚ) (z : ℂ) :
    evalBivC (toBivC P) z (starRingEnd ℂ z) = (evalPlaneQ P z : ℂ) := by
  simp only [toBivC, evalPlaneQ, ← evalBivCRingHom_apply]
  have hre : (1 / 2 : ℂ) * (z + starRingEnd ℂ z) = (z.re : ℂ) := by
    rw [Complex.add_conj]; push_cast; ring
  have him : (-Complex.I / 2 : ℂ) * (z - starRingEnd ℂ z) = (z.im : ℂ) := by
    rw [Complex.sub_conj]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h1 : (-Complex.I / 2 : ℂ) * ((2 : ℂ) * (z.im : ℂ) * Complex.I) =
        -(Complex.I * Complex.I) * (z.im : ℂ) := by ring
    simpa [hI2] using h1
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [evalBivCRingHom]
  | add p q hp hq =>
    rw [map_add, map_add, map_add (MvPolynomial.map (algebraMap ℚ ℝ)), MvPolynomial.eval_add,
      Complex.ofReal_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, MvPolynomial.eval_X, MvPolynomial.eval₂Hom_X',
      Complex.ofReal_mul]
    congr 1
    fin_cases i
    · simpa [evalBivCRingHom, evalBivC] using hre
    · simpa [evalBivCRingHom, evalBivC] using him

/-- Decompose `Λ(x + i y, x - i y) = P_re(x, y) + i P_im(x, y)` into two polynomials
`P_re, P_im ∈ MvPolynomial (Fin 2) ℚ`. -/
private def gaussMul (u v : MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ) :
    MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

private def gaussPow (u : MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ) :
    ℕ → MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ
  | 0 => (1, 0)
  | n + 1 => gaussMul (gaussPow u n) u

private def evalCPlane (P : MvPolynomial (Fin 2) ℚ) (x y : ℂ) : ℂ :=
  MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![x, y] P

private lemma evalCPlane_real (P : MvPolynomial (Fin 2) ℚ) (z : ℂ) :
    evalCPlane P (z.re : ℂ) (z.im : ℂ) = (evalPlaneQ P z : ℂ) := by
  simp only [evalCPlane, evalPlaneQ]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul, MvPolynomial.map_X,
      map_mul, MvPolynomial.eval_X, Complex.ofReal_mul, hp]
    congr 1
    fin_cases i <;> simp

private def gaussToC (u : MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ) (x y : ℂ) : ℂ :=
  evalCPlane u.1 x y + Complex.I * evalCPlane u.2 x y

private lemma gaussToC_mul (u v : MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ) (x y : ℂ) :
    gaussToC (gaussMul u v) x y = gaussToC u x y * gaussToC v x y := by
  simp only [gaussToC, gaussMul, evalCPlane, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_add,
    MvPolynomial.eval₂_mul]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![x, y] u.2 *
    MvPolynomial.eval₂ (algebraMap ℚ ℂ) ![x, y] v.2) * hI2

private lemma gaussToC_pow (u : MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ) (n : ℕ)
    (x y : ℂ) : gaussToC (gaussPow u n) x y = gaussToC u x y ^ n := by
  induction n with
  | zero => simp [gaussPow, gaussToC, evalCPlane]
  | succ n ih => rw [gaussPow, gaussToC_mul, ih, pow_succ]

def bivReIm (Λ : Polynomial (Polynomial ℚ)) :
    MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ :=
  let zPlus : MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.X 0, MvPolynomial.X 1)
  let zMinus : MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ :=
    (MvPolynomial.X 0, -MvPolynomial.X 1)
  let evalX (p : ℚ[X]) : MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ :=
    (∑ j ∈ p.support, MvPolynomial.C (p.coeff j) * (gaussPow zPlus j).1,
     ∑ j ∈ p.support, MvPolynomial.C (p.coeff j) * (gaussPow zPlus j).2)
  (∑ k ∈ Λ.support, (gaussMul (evalX (Λ.coeff k)) (gaussPow zMinus k)).1,
   ∑ k ∈ Λ.support, (gaussMul (evalX (Λ.coeff k)) (gaussPow zMinus k)).2)

lemma bivReIm_spec (Λ : Polynomial (Polynomial ℚ)) (x y : ℂ) :
    evalCPlane (bivReIm Λ).1 x y + Complex.I * evalCPlane (bivReIm Λ).2 x y =
      evalBivC (bivMapC Λ) (x + Complex.I * y) (x - Complex.I * y) := by
  change gaussToC (bivReIm Λ) x y = _
  have hsum : ∀ (s : Finset ℕ)
      (f : ℕ → MvPolynomial (Fin 2) ℚ × MvPolynomial (Fin 2) ℚ),
      gaussToC (∑ a ∈ s, (f a).1, ∑ a ∈ s, (f a).2) x y = ∑ a ∈ s, gaussToC (f a) x y := by
    intro s f
    change (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) ![x, y]) (∑ a ∈ s, (f a).1) +
      Complex.I * (MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) ![x, y]) (∑ a ∈ s, (f a).2) = _
    rw [map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rfl
  simp only [bivReIm]
  rw [hsum Λ.support _]
  have hevalX : ∀ p : ℚ[X],
      gaussToC (∑ j ∈ p.support, MvPolynomial.C (p.coeff j) *
          (gaussPow (MvPolynomial.X 0, MvPolynomial.X 1) j).1,
        ∑ j ∈ p.support, MvPolynomial.C (p.coeff j) *
          (gaussPow (MvPolynomial.X 0, MvPolynomial.X 1) j).2) x y =
        (p.map (algebraMap ℚ ℂ)).eval (x + Complex.I * y) := by
    intro p
    rw [hsum p.support (fun j => (MvPolynomial.C (p.coeff j) * (gaussPow (MvPolynomial.X 0, MvPolynomial.X 1) j).1, MvPolynomial.C (p.coeff j) * (gaussPow (MvPolynomial.X 0, MvPolynomial.X 1) j).2)), Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
    have hterm : ∀ j : ℕ,
        gaussToC (MvPolynomial.C (p.coeff j) *
            (gaussPow (MvPolynomial.X 0, MvPolynomial.X 1) j).1,
          MvPolynomial.C (p.coeff j) *
            (gaussPow (MvPolynomial.X 0, MvPolynomial.X 1) j).2) x y =
          algebraMap ℚ ℂ (p.coeff j) * (x + Complex.I * y) ^ j := by
      intro j
      have hsc : gaussToC (MvPolynomial.C (p.coeff j) *
            (gaussPow (MvPolynomial.X 0, MvPolynomial.X 1) j).1,
          MvPolynomial.C (p.coeff j) *
            (gaussPow (MvPolynomial.X 0, MvPolynomial.X 1) j).2) x y =
          algebraMap ℚ ℂ (p.coeff j) *
            gaussToC (gaussPow (MvPolynomial.X 0, MvPolynomial.X 1) j) x y := by
        simp only [gaussToC, evalCPlane, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
        ring
      rw [hsc, gaussToC_pow]
      congr 1
      simp [gaussToC, evalCPlane]
    simp_rw [hterm]
    refine Finset.sum_subset (fun j hj => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))) ?_
    intro j _ hj
    rw [Polynomial.notMem_support_iff.mp hj, map_zero, zero_mul]
  have htermY : ∀ k : ℕ,
      gaussToC (gaussMul
        (∑ j ∈ (Λ.coeff k).support, MvPolynomial.C ((Λ.coeff k).coeff j) *
            (gaussPow (MvPolynomial.X 0, MvPolynomial.X 1) j).1,
         ∑ j ∈ (Λ.coeff k).support, MvPolynomial.C ((Λ.coeff k).coeff j) *
            (gaussPow (MvPolynomial.X 0, MvPolynomial.X 1) j).2)
        (gaussPow (MvPolynomial.X 0, -MvPolynomial.X 1) k)) x y =
        ((Λ.coeff k).map (algebraMap ℚ ℂ)).eval (x + Complex.I * y) *
          (x - Complex.I * y) ^ k := by
    intro k
    rw [gaussToC_mul, hevalX, gaussToC_pow]
    congr 2
    simp [gaussToC, evalCPlane, sub_eq_add_neg, mul_neg]
  simp_rw [htermY]
  simp only [evalBivC, bivMapC, Polynomial.map_map]
  rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))) ?_
  intro k _ hk
  simp [Polynomial.notMem_support_iff.mp hk]

lemma bivReIm_conj (Λ : Polynomial (Polynomial ℚ)) (z : ℂ) :
    (evalPlaneQ (bivReIm Λ).1 z : ℂ) + Complex.I * (evalPlaneQ (bivReIm Λ).2 z : ℂ) =
      evalBivC (bivMapC Λ) z (starRingEnd ℂ z) := by
  have hz1 : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    rw [mul_comm Complex.I]; exact Complex.re_add_im z
  have hz2 : (z.re : ℂ) - Complex.I * (z.im : ℂ) = starRingEnd ℂ z := by
    apply Complex.ext <;> simp
  rw [← evalCPlane_real, ← evalCPlane_real, bivReIm_spec, hz1, hz2]

lemma bivReIm_ne_zero {Λ : Polynomial (Polynomial ℚ)} (hΛ : Λ ≠ 0) :
    (bivReIm Λ).1 ≠ 0 ∨ (bivReIm Λ).2 ≠ 0 := by
  by_contra hboth
  have h1 : (bivReIm Λ).1 = 0 := not_not.mp (not_or.mp hboth).1
  have h2 : (bivReIm Λ).2 = 0 := not_not.mp (not_or.mp hboth).2
  have hall : ∀ u v : ℂ, evalBivC (bivMapC Λ) u v = 0 := by
    intro u v
    set x : ℂ := (u + v) / 2
    set y : ℂ := -Complex.I * (u - v) / 2
    have hxy1 : x + Complex.I * y = u := by
      simp only [x, y]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (u + v) / 2 + Complex.I * (-Complex.I * (u - v) / 2)
          = (u + v) / 2 - (Complex.I * Complex.I) * ((u - v) / 2) := by ring
        _ = u := by rw [hI]; ring
    have hxy2 : x - Complex.I * y = v := by
      simp only [x, y]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc (u + v) / 2 - Complex.I * (-Complex.I * (u - v) / 2)
          = (u + v) / 2 + (Complex.I * Complex.I) * ((u - v) / 2) := by ring
        _ = v := by rw [hI]; ring
    have hsp := bivReIm_spec Λ x y
    rw [h1, h2, hxy1, hxy2] at hsp
    simpa [evalCPlane] using hsp.symm
  apply bivMapC_ne_zero hΛ
  have hpoly0 : ∀ u : ℂ, (bivMapC Λ).map (Polynomial.evalRingHom u) = 0 := fun u => by
    by_contra hne
    refine (Set.infinite_univ : Set.Infinite (Set.univ : Set ℂ))
      (Set.Finite.subset
        (Finset.finite_toSet ((bivMapC Λ).map (Polynomial.evalRingHom u)).roots.toFinset)
        fun v _ => ?_)
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hall u v))
  refine Polynomial.ext fun k => ?_
  rw [coeff_zero]
  by_contra hne
  refine (Set.infinite_univ : Set.Infinite (Set.univ : Set ℂ))
    (Set.Finite.subset (Finset.finite_toSet ((bivMapC Λ).coeff k).roots.toFinset) fun u _ => ?_)
  have hk := congrArg (fun Q : ℂ[X] => Q.coeff k) (hpoly0 u)
  simp only [coeff_map, coe_evalRingHom, coeff_zero] at hk
  exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hk)

/-- Master Zariski-closure theorem: if `Λ ∈ ℚ[X][Y]` is nonzero with `bivMapC Λ` primitive and
irreducible in `ℂ[X][Y]`, and `S ⊆ ℂ` is infinite with `Λ(w, conj w) = 0` for all `w ∈ S`, then:
1. there exists a nonzero `P ∈ ℚ[x, y]` vanishing on `S`, and
2. `realAlgClosureQ S = {z : ℂ | evalBivC (bivMapC Λ) z (conj z) = 0}`. -/
theorem realAlgClosureQ_eq_of_irred_biv {Λ : Polynomial (Polynomial ℚ)}
    (hΛ0 : Λ ≠ 0) (hprim : (bivMapC Λ).IsPrimitive) (hirr : Irreducible (bivMapC Λ))
    {S : Set ℂ} (hSinf : S.Infinite)
    (hS : ∀ w ∈ S, evalBivC (bivMapC Λ) w (starRingEnd ℂ w) = 0) :
    (∃ P : MvPolynomial (Fin 2) ℚ, P ≠ 0 ∧ ∀ w ∈ S, evalPlaneQ P w = 0) ∧
    realAlgClosureQ S = {z : ℂ | evalBivC (bivMapC Λ) z (starRingEnd ℂ z) = 0} := by
  have hreS : ∀ w ∈ S, evalPlaneQ (bivReIm Λ).1 w = 0 := by
    intro w hw
    have hc := (bivReIm_conj Λ w).trans (hS w hw)
    have hre := congrArg Complex.re hc
    simpa using hre
  have himS : ∀ w ∈ S, evalPlaneQ (bivReIm Λ).2 w = 0 := by
    intro w hw
    have hc := (bivReIm_conj Λ w).trans (hS w hw)
    have him := congrArg Complex.im hc
    simpa using him
  refine ⟨?_, ?_⟩
  · rcases bivReIm_ne_zero hΛ0 with h1 | h2
    · exact ⟨(bivReIm Λ).1, h1, hreS⟩
    · exact ⟨(bivReIm Λ).2, h2, himS⟩
  · ext z
    constructor
    · intro hz
      change evalBivC (bivMapC Λ) z (starRingEnd ℂ z) = 0
      rw [← bivReIm_conj Λ z, hz _ hreS, hz _ himS]; simp
    · intro hz P hPS
      have hQS : ∀ w ∈ S, evalBivC (toBivC P) w (starRingEnd ℂ w) = 0 := fun w hw => by
        rw [evalBivC_toBivC_conj, hPS w hw, Complex.ofReal_zero]
      obtain ⟨H, hH⟩ := dvd_of_infinite_conj_zeros hprim hirr hSinf hS hQS
      have hev : evalBivC (toBivC P) z (starRingEnd ℂ z) = 0 := by
        rw [hH, evalBivC_mul, hz, zero_mul]
      rw [evalBivC_toBivC_conj] at hev
      exact Complex.ofReal_eq_zero.mp hev

end MO478669P3

noncomputable section

namespace MO478669P3B

open Complex UpperHalfPlane Filter Polynomial
open scoped BigOperators Real Topology Manifold MatrixGroups

/-! ## Part 3B.1: Convergent Taylor series at `0` with rational coefficients -/

def HasSeries0 (f : ℂ → ℂ) (c : ℕ → ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), HasSum (fun n : ℕ => c n * z ^ n) (f z)

lemma HasSeries0.hasFPowerSeriesAt {f : ℂ → ℂ} {c : ℕ → ℂ} (hf : HasSeries0 f c) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
  rw [hasFPowerSeriesAt_iff]
  refine hf.mono fun z hz => ?_
  simpa only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm] using hz

lemma HasSeries0.of_analyticAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    ∃ c : ℕ → ℂ, HasSeries0 f c := by
  obtain ⟨p, hp⟩ := hf
  refine ⟨fun n => p.coeff n, ?_⟩
  refine (hasFPowerSeriesAt_iff.mp hp).mono fun z hz => ?_
  simpa only [zero_add, smul_eq_mul, mul_comm] using hz

lemma HasSeries0.analyticAt {f : ℂ → ℂ} {c : ℕ → ℂ} (hf : HasSeries0 f c) :
    AnalyticAt ℂ f 0 := hf.hasFPowerSeriesAt.analyticAt

lemma HasSeries0.unique {f : ℂ → ℂ} {c₁ c₂ : ℕ → ℂ}
    (h1 : HasSeries0 f c₁) (h2 : HasSeries0 f c₂) : c₁ = c₂ := by
  have heq := h1.hasFPowerSeriesAt.eq_formalMultilinearSeries h2.hasFPowerSeriesAt
  funext n
  have := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff n) heq
  simpa only [FormalMultilinearSeries.coeff_ofScalars] using this

lemma HasSeries0.apply_zero {f : ℂ → ℂ} {c : ℕ → ℂ} (hf : HasSeries0 f c) :
    f 0 = c 0 := by
  have h0 : HasSum (fun n : ℕ => c n * (0 : ℂ) ^ n) (f 0) := hf.self_of_nhds
  have h1 : HasSum (fun n : ℕ => c n * (0 : ℂ) ^ n) (c 0) := by
    rw [show c 0 = c 0 * (0 : ℂ) ^ 0 by simp]
    exact hasSum_single 0 fun n hn => by simp [zero_pow hn]
  exact h0.unique h1

lemma HasSeries0.congr {f g : ℂ → ℂ} {c : ℕ → ℂ} (hf : HasSeries0 f c)
    (hfg : f =ᶠ[𝓝 (0 : ℂ)] g) : HasSeries0 g c :=
  (hf.and hfg).mono fun _ ⟨h1, h2⟩ => h2 ▸ h1

lemma HasSeries0.const (a : ℂ) : HasSeries0 (fun _ => a) (fun n => if n = 0 then a else 0) :=
  Eventually.of_forall fun z => by
    simpa using hasSum_single (f := fun n : ℕ => (if n = 0 then a else 0) * z ^ n) 0
      (fun n hn => by simp [hn])

lemma HasSeries0.id : HasSeries0 (fun z => z) (fun n => if n = 1 then 1 else 0) :=
  Eventually.of_forall fun z => by
    simpa using hasSum_single (f := fun n : ℕ => (if n = 1 then (1 : ℂ) else 0) * z ^ n) 1
      (fun n hn => by simp [hn])

lemma HasSeries0.add {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : HasSeries0 f a) (hg : HasSeries0 g b) :
    HasSeries0 (fun z => f z + g z) (fun n => a n + b n) :=
  (hf.and hg).mono fun z ⟨h1, h2⟩ => by simpa only [add_mul] using h1.add h2

lemma HasSeries0.sub {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : HasSeries0 f a) (hg : HasSeries0 g b) :
    HasSeries0 (fun z => f z - g z) (fun n => a n - b n) :=
  (hf.and hg).mono fun z ⟨h1, h2⟩ => by simpa only [sub_mul] using h1.sub h2

lemma HasSeries0.const_mul {f : ℂ → ℂ} {a : ℕ → ℂ} (α : ℂ) (hf : HasSeries0 f a) :
    HasSeries0 (fun z => α * f z) (fun n => α * a n) :=
  hf.mono fun z hz => by simpa only [mul_assoc] using hz.mul_left α

lemma HasSeries0.summable_norm {f : ℂ → ℂ} {a : ℕ → ℂ} (hf : HasSeries0 f a) :
    ∀ᶠ z in 𝓝 (0 : ℂ), Summable (fun n : ℕ => ‖a n * z ^ n‖) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hf
  set r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hsum_r : Summable (fun n : ℕ => a n * (r : ℂ) ^ n) := by
    have hmem : dist (r : ℂ) 0 < δ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact half_lt_self hδ
    exact (hball hmem).summable
  have hlim0 : Tendsto (fun n : ℕ => ‖a n * (r : ℂ) ^ n‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hsum_r.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim0 1 zero_lt_one
  refine Metric.eventually_nhds_iff.mpr ⟨r / 2, half_pos hr, fun z hz => ?_⟩
  rw [dist_zero_right] at hz
  refine (summable_nat_add_iff N).mp ?_
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (f := fun k : ℕ => (1 / 2 : ℝ) ^ (k + N)) ?_
    ((summable_nat_add_iff N).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
  intro k
  have h1 : ‖a (k + N)‖ * r ^ (k + N) ≤ 1 := by
    have hd := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hr.le] at hd
    exact hd.le
  have hz_le : ‖z‖ ≤ r * (1 / 2) := by linarith
  calc ‖a (k + N) * z ^ (k + N)‖
      = ‖a (k + N)‖ * ‖z‖ ^ (k + N) := by rw [norm_mul, norm_pow]
    _ ≤ ‖a (k + N)‖ * (r * (1 / 2)) ^ (k + N) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz_le _) (norm_nonneg _)
    _ = (‖a (k + N)‖ * r ^ (k + N)) * (1 / 2) ^ (k + N) := by rw [mul_pow]; ring
    _ ≤ 1 * (1 / 2) ^ (k + N) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 / 2) ^ (k + N) := one_mul _

lemma HasSeries0.mul {f g : ℂ → ℂ} {a b : ℕ → ℂ}
    (hf : HasSeries0 f a) (hg : HasSeries0 g b) :
    HasSeries0 (fun z => f z * g z)
      (fun n => ∑ k ∈ Finset.range (n + 1), a k * b (n - k)) := by
  refine ((hf.and hg).and (hf.summable_norm.and hg.summable_norm)).mono
    fun z ⟨⟨h1, h2⟩, ⟨hn1, hn2⟩⟩ => ?_
  have hts : (∑' n, a n * z ^ n) * (∑' n, b n * z ^ n) =
      ∑' n, ∑ k ∈ Finset.range (n + 1), (a k * z ^ k) * (b (n - k) * z ^ (n - k)) :=
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hn1 hn2
  have hsum_c : Summable (fun n : ℕ =>
      ∑ k ∈ Finset.range (n + 1), (a k * z ^ k) * (b (n - k) * z ^ (n - k))) := by
    have hrange' : Summable (fun n : ℕ =>
        ∑ k ∈ Finset.range (n + 1), ‖a k * z ^ k‖ * ‖b (n - k) * z ^ (n - k)‖) :=
      summable_of_sum_range_le (c := (∑' n, ‖a n * z ^ n‖) * (∑' n, ‖b n * z ^ n‖))
        (fun n => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        fun N => by
          have hsub : ∀ n ∈ Finset.range N,
              ∑ k ∈ Finset.range (n + 1), ‖a k * z ^ k‖ * ‖b (n - k) * z ^ (n - k)‖ =
              ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 = n),
                ‖a p.1 * z ^ p.1‖ * ‖b p.2 * z ^ p.2‖ := fun n hn => by
            have hnN : n < N := Finset.mem_range.mp hn
            refine Finset.sum_bij (fun k _ => (k, n - k)) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro k hk
              have hk' := Finset.mem_range.mp hk
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
              omega
            · intro k₁ _ k₂ _ h; exact (Prod.mk.inj h).1
            · rintro ⟨i, j⟩ hij
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
              exact ⟨i, Finset.mem_range.mpr (by omega), Prod.ext rfl (by dsimp; omega)⟩
          rw [Finset.sum_congr rfl hsub, ← Finset.sum_biUnion]
          · have hle1 : ∑ p ∈ (Finset.range N).biUnion
                (fun n => (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 = n)),
                ‖a p.1 * z ^ p.1‖ * ‖b p.2 * z ^ p.2‖ ≤
                ∑ p ∈ Finset.range N ×ˢ Finset.range N,
                  ‖a p.1 * z ^ p.1‖ * ‖b p.2 * z ^ p.2‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (fun p hp => (Finset.mem_filter.mp (Finset.mem_biUnion.mp hp).choose_spec.2).1)
                (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
            have hprod_eq : (∑ p ∈ Finset.range N ×ˢ Finset.range N,
                ‖a p.1 * z ^ p.1‖ * ‖b p.2 * z ^ p.2‖) =
                (∑ i ∈ Finset.range N, ‖a i * z ^ i‖) *
                  (∑ j ∈ Finset.range N, ‖b j * z ^ j‖) := by
              rw [Finset.sum_product, Finset.sum_mul]
              exact Finset.sum_congr rfl fun i _ =>
                (Finset.mul_sum (Finset.range N) (fun j => ‖b j * z ^ j‖) ‖a i * z ^ i‖).symm
            rw [hprod_eq] at hle1
            exact le_trans hle1 (mul_le_mul
              (hn1.sum_le_tsum _ fun _ _ => norm_nonneg _)
              (hn2.sum_le_tsum _ fun _ _ => norm_nonneg _)
              (Finset.sum_nonneg fun _ _ => norm_nonneg _)
              (tsum_nonneg fun _ => norm_nonneg _))
          · intro n₁ _ n₂ _ hne
            exact Finset.disjoint_left.mpr fun p h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    exact Summable.of_norm_bounded hrange' fun n =>
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => by rw [norm_mul])
  have hterm : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), (a k * z ^ k) * (b (n - k) * z ^ (n - k))) =
        (∑ k ∈ Finset.range (n + 1), a k * b (n - k)) * z ^ n := fun n => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (a k * z ^ k) * (b (n - k) * z ^ (n - k))
        = a k * b (n - k) * (z ^ k * z ^ (n - k)) := by ring
      _ = a k * b (n - k) * z ^ n := by rw [← pow_add, Nat.add_sub_of_le hle]
  rw [h1.tsum_eq, h2.tsum_eq] at hts
  dsimp only
  rw [hts]
  simpa only [hterm] using hsum_c.hasSum

lemma HasSeries0.mul_z_pow {f : ℂ → ℂ} {a : ℕ → ℂ} (L : ℕ) (hf : HasSeries0 f a) :
    HasSeries0 (fun z => z ^ L * f z) (fun n => if L ≤ n then a (n - L) else 0) := by
  refine hf.mono fun z hz => ?_
  have h1 : HasSum (fun m : ℕ => a m * z ^ (m + L)) (z ^ L * f z) := by
    simpa only [pow_add, show ∀ m, a m * (z ^ m * z ^ L) = z ^ L * (a m * z ^ m) from
      fun _ => by ring] using hz.mul_left (z ^ L)
  have hinj : Function.Injective (fun m : ℕ => m + L) := fun _ _ h => Nat.add_right_cancel h
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    have hlt : ¬ L ≤ n := fun hle => hn ⟨n - L, Nat.sub_add_cancel hle⟩
    simp [hlt]
  · refine h1.congr_fun fun m => ?_
    dsimp only [Function.comp_apply]
    simp

lemma HasSeries0.comp_monomial {f : ℂ → ℂ} {a : ℕ → ℂ} (hf : HasSeries0 f a)
    (α : ℂ) {k : ℕ} (hk : 0 < k) :
    HasSeries0 (fun z => f (α * z ^ k))
      (fun n => if k ∣ n then α ^ (n / k) * a (n / k) else 0) := by
  have hcont : Continuous (fun z : ℂ => α * z ^ k) :=
    continuous_const.mul (continuous_pow k)
  have h0 : α * (0 : ℂ) ^ k = 0 := by simp [zero_pow hk.ne']
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ),
      HasSum (fun m : ℕ => a m * (α * z ^ k) ^ m) (f (α * z ^ k)) := by
    have hf' : ∀ᶠ w in 𝓝 (α * (0 : ℂ) ^ k), HasSum (fun m : ℕ => a m * w ^ m) (f w) := by
      rwa [h0]
    exact hcont.continuousAt.eventually hf'
  refine hev.mono fun z hz => ?_
  have hinj : Function.Injective (fun m : ℕ => k * m) := fun _ _ h => mul_left_cancel₀ hk.ne' h
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    have hnd : ¬ k ∣ n := fun ⟨m, hm⟩ => hn ⟨m, hm.symm⟩
    simp [hnd]
  · refine hz.congr_fun fun m => ?_
    change (if k ∣ k * m then α ^ (k * m / k) * a (k * m / k) else 0) * z ^ (k * m) =
      a m * (α * z ^ k) ^ m
    simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left m hk, mul_pow, ← pow_mul]
    ring

lemma HasSeries0.finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {a : ι → ℕ → ℂ}
    (hf : ∀ i ∈ s, HasSeries0 (f i) (a i)) :
    HasSeries0 (fun z => ∑ i ∈ s, f i z) (fun n => ∑ i ∈ s, a i n) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using HasSeries0.const 0
  | @insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    simpa only [Finset.sum_insert hi] using h1.add h2

def symmTuples' {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (m : ℕ) :
    Finset (ι → ℕ) :=
  (Fintype.piFinset fun i : ι => if i ∈ s then Finset.range (m + 1) else {0}).filter
    fun f => ∑ i ∈ s, f i = m

lemma HasSeries0.finset_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) {f : ι → ℂ → ℂ} {a : ι → ℕ → ℂ}
    (hf : ∀ i ∈ s, HasSeries0 (f i) (a i)) :
    HasSeries0 (fun z => ∏ i ∈ s, f i z)
      (fun m => ∑ t ∈ symmTuples' s m, ∏ i ∈ s, a i (t i)) := by
  induction s using Finset.induction_on with
  | empty =>
    have hcoeff : (fun m : ℕ => if m = 0 then (1 : ℂ) else 0) =
        (fun m : ℕ => ∑ t ∈ symmTuples' (∅ : Finset ι) m, ∏ i ∈ (∅ : Finset ι), a i (t i)) := by
      funext m
      by_cases hm : m = 0
      · subst hm
        have hsing : symmTuples' (∅ : Finset ι) 0 = {fun _ => 0} := by
          ext t; simp [symmTuples', funext_iff]
        simp [hsing]
      · have hemp : symmTuples' (∅ : Finset ι) m = ∅ := by
          ext t
          simp only [symmTuples', Finset.mem_filter, Fintype.mem_piFinset, Finset.notMem_empty,
            ↓reduceIte, Finset.mem_singleton, Finset.sum_empty, Ne.symm hm, and_false]
        simp [hm, hemp]
    rw [← hcoeff]; simpa using HasSeries0.const 1
  | @insert i₀ s hi₀ ih =>
    have h1 := hf i₀ (Finset.mem_insert_self i₀ s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hmul := h1.mul h2
    have hcoeff : (fun m : ℕ => ∑ k ∈ Finset.range (m + 1),
          a i₀ k * ∑ t ∈ symmTuples' s (m - k), ∏ j ∈ s, a j (t j)) =
        (fun m : ℕ => ∑ t ∈ symmTuples' (insert i₀ s) m, ∏ j ∈ insert i₀ s, a j (t j)) := by
      funext m
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma' (Finset.range (m + 1)) (fun k => symmTuples' s (m - k))
        (fun k t => a i₀ k * ∏ j ∈ s, a j (t j))]
      refine Finset.sum_bij (fun p _ => Function.update p.2 i₀ p.1) ?_ ?_ ?_ ?_
      · rintro ⟨k, t⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range, symmTuples', Finset.mem_filter,
          Fintype.mem_piFinset] at hp ⊢
        obtain ⟨hk, ht_dom, ht_sum⟩ := hp
        refine ⟨fun j => ?_, ?_⟩
        · by_cases hji : j = i₀
          · subst hji
            rw [Function.update_self, if_pos (Finset.mem_insert_self _ _)]
            exact Finset.mem_range.mpr hk
          · have hjs := ht_dom j
            simp only [Function.update_of_ne hji, Finset.mem_insert, hji, false_or]
            by_cases hm : j ∈ s
            · simp only [if_pos hm, Finset.mem_range] at hjs ⊢; omega
            · simpa [hm] using hjs
        · rw [Finset.sum_insert hi₀, Function.update_self]
          have hsum_s : ∑ j ∈ s, Function.update t i₀ k j = ∑ j ∈ s, t j :=
            Finset.sum_congr rfl fun j hj =>
              Function.update_of_ne (fun h : j = i₀ => hi₀ (h ▸ hj)) _ _
          rw [hsum_s, ht_sum]; omega
      · rintro ⟨k₁, t₁⟩ hp₁ ⟨k₂, t₂⟩ hp₂ heq
        have hk : k₁ = k₂ := by simpa using congrFun heq i₀
        subst hk
        refine Sigma.ext rfl (heq_of_eq (funext fun j => ?_))
        by_cases hji : j = i₀
        · subst j
          simp only [Finset.mem_sigma, symmTuples', Finset.mem_filter,
            Fintype.mem_piFinset] at hp₁ hp₂
          have h1' := hp₁.2.1 i₀; have h2' := hp₂.2.1 i₀
          rw [if_neg hi₀, Finset.mem_singleton] at h1' h2'
          exact h1'.trans h2'.symm
        · simpa [Function.update_of_ne hji] using congrFun heq j
      · intro t ht
        simp only [symmTuples', Finset.mem_filter, Fintype.mem_piFinset] at ht
        obtain ⟨ht_dom, ht_sum⟩ := ht
        rw [Finset.sum_insert hi₀] at ht_sum
        refine ⟨⟨t i₀, Function.update t i₀ 0⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range, symmTuples', Finset.mem_filter,
            Fintype.mem_piFinset]
          have hti : t i₀ < m + 1 := by
            have := ht_dom i₀; simpa using this
          refine ⟨hti, fun j => ?_, ?_⟩
          · by_cases hji : j = i₀
            · subst j; rw [Function.update_self, if_neg hi₀]; exact Finset.mem_singleton_self 0
            · simp only [Function.update_of_ne hji]
              by_cases hjs : j ∈ s
              · simp only [if_pos hjs, Finset.mem_range]
                have hle : t j ≤ ∑ x ∈ s, t x :=
                  Finset.single_le_sum (fun _ _ => Nat.zero_le _) hjs
                omega
              · have := ht_dom j
                simpa [Finset.mem_insert, hji, hjs] using this
          · have hsum_s : ∑ j ∈ s, Function.update t i₀ 0 j = ∑ j ∈ s, t j :=
              Finset.sum_congr rfl fun j hj =>
                Function.update_of_ne (fun h : j = i₀ => hi₀ (h ▸ hj)) _ _
            rw [hsum_s]; omega
        · funext j
          by_cases hji : j = i₀
          · subst hji; simp
          · simp [Function.update_of_ne hji]
      · rintro ⟨k, t⟩ _
        rw [Finset.prod_insert hi₀, Function.update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj =>
          by rw [Function.update_of_ne (fun h : j = i₀ => hi₀ (h ▸ hj))]
    rw [hcoeff] at hmul
    simpa only [Finset.prod_insert hi₀] using hmul

def IsRatSeries0 (f : ℂ → ℂ) : Prop :=
  ∃ a : ℕ → ℚ, HasSeries0 f (fun n => (a n : ℂ))

lemma IsRatSeries0.of_hasSeries0 {f : ℂ → ℂ} {c : ℕ → ℂ} (hf : HasSeries0 f c)
    (hrat : ∀ n : ℕ, ∃ q : ℚ, (q : ℂ) = c n) : IsRatSeries0 f := by
  choose a ha using hrat
  exact ⟨a, by simpa only [ha] using hf⟩

lemma IsRatSeries0.const (q : ℚ) : IsRatSeries0 (fun _ => (q : ℂ)) :=
  ⟨fun n => if n = 0 then q else 0, by
    simpa [apply_ite (fun x : ℚ => (x : ℂ))] using HasSeries0.const (q : ℂ)⟩

lemma IsRatSeries0.id : IsRatSeries0 (fun z => z) :=
  ⟨fun n => if n = 1 then 1 else 0, by
    simpa [apply_ite (fun x : ℚ => (x : ℂ))] using HasSeries0.id⟩

lemma IsRatSeries0.add {f g : ℂ → ℂ} (hf : IsRatSeries0 f) (hg : IsRatSeries0 g) :
    IsRatSeries0 (fun z => f z + g z) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨fun n => a n + b n, by simpa only [Rat.cast_add] using ha.add hb⟩

lemma IsRatSeries0.sub {f g : ℂ → ℂ} (hf : IsRatSeries0 f) (hg : IsRatSeries0 g) :
    IsRatSeries0 (fun z => f z - g z) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨fun n => a n - b n, by simpa only [Rat.cast_sub] using ha.sub hb⟩

lemma IsRatSeries0.mul {f g : ℂ → ℂ} (hf : IsRatSeries0 f) (hg : IsRatSeries0 g) :
    IsRatSeries0 (fun z => f z * g z) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨fun n => ∑ k ∈ Finset.range (n + 1), a k * b (n - k), by
    simpa only [Rat.cast_sum, Rat.cast_mul] using ha.mul hb⟩

lemma IsRatSeries0.pow {f : ℂ → ℂ} (hf : IsRatSeries0 f) (m : ℕ) :
    IsRatSeries0 (fun z => f z ^ m) := by
  induction m with
  | zero => simpa using IsRatSeries0.const 1
  | succ k ih => simpa only [pow_succ] using ih.mul hf

lemma IsRatSeries0.inv {f : ℂ → ℂ} (hf : IsRatSeries0 f) (hf0 : f 0 ≠ 0) :
    IsRatSeries0 (fun z => (f z)⁻¹) := by
  obtain ⟨a, ha⟩ := hf
  have ha0_c : (a 0 : ℂ) ≠ 0 := by rwa [← ha.apply_zero]
  have ha0 : a 0 ≠ 0 := fun h => ha0_c (by simp [h])
  have hinv_ana : AnalyticAt ℂ (fun z => (f z)⁻¹) 0 := ha.analyticAt.inv hf0
  obtain ⟨b, hb⟩ := HasSeries0.of_analyticAt hinv_ana
  have hprod : HasSeries0 (fun _ => (1 : ℂ))
      (fun n => ∑ k ∈ Finset.range (n + 1), (a k : ℂ) * b (n - k)) := by
    refine (ha.mul hb).congr ?_
    exact (ha.analyticAt.continuousAt.eventually (isOpen_ne.mem_nhds hf0)).mono
      fun z hz => mul_inv_cancel₀ hz
  have hrel := congrFun (hprod.unique (HasSeries0.const 1))
  refine IsRatSeries0.of_hasSeries0 hb fun n => ?_
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · have h0 : (a 0 : ℂ) * b 0 = 1 := by simpa using hrel 0
      refine ⟨(a 0)⁻¹, ?_⟩
      rw [Rat.cast_inv]
      exact mul_left_cancel₀ ha0_c (by rw [mul_inv_cancel₀ ha0_c, h0])
    · have hn := hrel n
      simp only [if_neg hpos.ne'] at hn
      rw [Finset.sum_range_succ', Nat.sub_zero] at hn
      have hprev : ∀ k ∈ Finset.range n, ∃ q : ℚ, (q : ℂ) = b (n - (k + 1)) :=
        fun k hk => ih (n - (k + 1)) (by have := Finset.mem_range.mp hk; omega)
      choose qr hqr using hprev
      let s : ℚ := ∑ k ∈ Finset.range n,
        if hk : k ∈ Finset.range n then a (k + 1) * qr k hk else 0
      have hsc : (s : ℂ) = ∑ k ∈ Finset.range n, (a (k + 1) : ℂ) * b (n - (k + 1)) := by
        simp only [s, Rat.cast_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [dif_pos hk, Rat.cast_mul, hqr k hk]
      refine ⟨-(a 0)⁻¹ * s, ?_⟩
      rw [Rat.cast_mul, Rat.cast_neg, Rat.cast_inv, hsc]
      apply mul_left_cancel₀ ha0_c
      have hcancel : (a 0 : ℂ) * (-(a 0 : ℂ)⁻¹ *
          ∑ k ∈ Finset.range n, (a (k + 1) : ℂ) * b (n - (k + 1))) =
          -(∑ k ∈ Finset.range n, (a (k + 1) : ℂ) * b (n - (k + 1))) := by
        field_simp
      rw [hcancel]
      linear_combination -hn

lemma IsRatSeries0.comp_pow {f : ℂ → ℂ} (hf : IsRatSeries0 f) {k : ℕ} (hk : 0 < k) :
    IsRatSeries0 (fun z => f (z ^ k)) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun n => if k ∣ n then a (n / k) else 0, ?_⟩
  have h := ha.comp_monomial 1 hk
  simpa [apply_ite (fun x : ℚ => (x : ℂ))] using h

/-- If `hLam` has a rational Taylor series with `a 0 = 0` and `a 1 = 16`, and `A.eval ∘ hLam`
has a rational Taylor series, then every coefficient of `A : ℂ[X]` is rational. -/
lemma rat_coeff_of_eval_series {h : ℂ → ℂ} {a : ℕ → ℚ}
    (hh : HasSeries0 h (fun n => (a n : ℂ))) (ha0 : a 0 = 0) (ha1 : a 1 = 16)
    {A : ℂ[X]} (hA : IsRatSeries0 (fun w => A.eval (h w))) :
    ∃ Q : ℚ[X], Q.map (algebraMap ℚ ℂ) = A := by
  -- Track series of `h ^ j`: `HasSeries0 (fun w => h w ^ j) (fun n => (ap j n : ℂ))`
  -- with `ap j n = 0` for `n < j` and `ap j j = 16 ^ j`.
  have hpow : ∀ j : ℕ, ∃ ap : ℕ → ℚ,
      HasSeries0 (fun w => h w ^ j) (fun n => (ap n : ℂ)) ∧
      (∀ n < j, ap n = 0) ∧ ap j = 16 ^ j := by
    intro j
    induction j with
    | zero =>
      refine ⟨fun n => if n = 0 then 1 else 0, ?_, fun n hn => by omega, by simp⟩
      simpa [apply_ite (fun x : ℚ => (x : ℂ))] using HasSeries0.const 1
    | succ j ih =>
      obtain ⟨ap, hap, hlt, hdiag⟩ := ih
      let ap' : ℕ → ℚ := fun n => ∑ k ∈ Finset.range (n + 1), ap k * a (n - k)
      refine ⟨ap', ?_, ?_, ?_⟩
      · simpa only [ap', pow_succ, Rat.cast_sum, Rat.cast_mul] using hap.mul hh
      · intro n hn
        refine Finset.sum_eq_zero fun k hk => ?_
        by_cases hkj : k < j
        · simp [hlt k hkj]
        · have hnk : n - k = 0 := by omega
          simp [hnk, ha0]
      · simp only [ap']
        rw [Finset.sum_eq_single j]
        · rw [hdiag, show j + 1 - j = 1 by omega, ha1, pow_succ]
        · intro k hk hne
          have hkle : k ≤ j + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          by_cases hkj : k < j
          · simp [hlt k hkj]
          · have hnk : j + 1 - k = 0 := by omega
            simp [hnk, ha0]
        · intro hj; exact absurd (Finset.mem_range.mpr (by omega)) hj
  choose ap hap hlt hdiag using hpow
  let M := A.natDegree + 1
  have heval_ser : HasSeries0 (fun w => A.eval (h w))
      (fun n => ∑ j ∈ Finset.range M, A.coeff j * (ap j n : ℂ)) := by
    have hsum := HasSeries0.finset_sum (Finset.range M)
      (f := fun j w => A.coeff j * h w ^ j)
      (a := fun j n => A.coeff j * (ap j n : ℂ))
      (fun j _ => (hap j).const_mul (A.coeff j))
    refine hsum.congr (Eventually.of_forall fun w => ?_)
    simp [Polynomial.eval_eq_sum_range, M]
  obtain ⟨r, hr⟩ := hA
  have hceq := congrFun (heval_ser.unique hr)
  have hcoeff_rat : ∀ d : ℕ, ∃ q : ℚ, (q : ℂ) = A.coeff d := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      by_cases hdM : d < M
      · have hd := hceq d
        have hsplit : (∑ j ∈ Finset.range M, A.coeff j * (ap j d : ℂ)) =
            (∑ j ∈ Finset.range d, A.coeff j * (ap j d : ℂ)) +
              A.coeff d * ((16 : ℚ) ^ d : ℂ) := by
          have hsub : Finset.range (d + 1) ⊆ Finset.range M :=
            Finset.range_mono (by omega)
          rw [← Finset.sum_subset hsub]
          · rw [Finset.sum_range_succ, hdiag d, Rat.cast_pow]
          · intro j _ hnot
            have hdj : d < j := by simp only [Finset.mem_range] at hnot; omega
            simp [hlt j d hdj]
        rw [hsplit] at hd
        have hprev : ∀ j ∈ Finset.range d, ∃ q : ℚ, (q : ℂ) = A.coeff j :=
          fun j hj => ih j (Finset.mem_range.mp hj)
        choose qr hqr using hprev
        let s : ℚ := ∑ j ∈ Finset.range d,
          if hj : j ∈ Finset.range d then qr j hj * ap j d else 0
        have hsc : (s : ℂ) = ∑ j ∈ Finset.range d, A.coeff j * (ap j d : ℂ) := by
          simp only [s, Rat.cast_sum]
          refine Finset.sum_congr rfl fun j hj => by
            rw [dif_pos hj, Rat.cast_mul, hqr j hj]
        have h16q : (16 : ℚ) ^ d ≠ 0 := pow_ne_zero d (by norm_num)
        have h16 : (((16 : ℚ) ^ d : ℚ) : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr h16q
        refine ⟨(r d - s) / (16 : ℚ) ^ d, ?_⟩
        rw [Rat.cast_div, Rat.cast_sub, hsc, div_eq_iff h16]
        push_cast at hd ⊢
        linear_combination -hd
      · refine ⟨0, ?_⟩
        have hgt : A.natDegree < d := by omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Rat.cast_zero]
  choose qf hqf using hcoeff_rat
  refine ⟨∑ d ∈ Finset.range M, Polynomial.C (qf d) * Polynomial.X ^ d, ?_⟩
  ext d
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, eq_ratCast, hqf, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single d]
  · simp
  · intro b _ hbd; simp [Ne.symm hbd]
  · intro hnot
    have hd : A.natDegree < d := by
      have : ¬ d < A.natDegree + 1 := by simpa [M, Finset.mem_range] using hnot
      omega
    simp only [↓reduceIte]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hd

/-! ## Part 3B.2: Rational `qHalf`-series of `g2Series`, `g3Series`, and the 3 cusp branches -/

def g2S (w : ℂ) : ℂ := ∑' n : ℕ, (2 : ℂ) * w ^ (n * (n + 1))
def g3S (w : ℂ) : ℂ := 1 + ∑' n : ℕ, (2 : ℂ) * w ^ ((n + 1) ^ 2)

lemma g2S_rat : ∃ a : ℕ → ℚ, a 0 = 2 ∧ HasSeries0 g2S (fun n => (a n : ℂ)) := by
  classical
  let a : ℕ → ℚ := fun n => if ∃ m : ℕ, m * (m + 1) = n then 2 else 0
  have ha0 : a 0 = 2 := by
    have hex : ∃ m : ℕ, m * (m + 1) = 0 := ⟨0, rfl⟩
    exact if_pos hex
  refine ⟨a, ha0, Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun w hw => ?_⟩⟩
  rw [dist_zero_right] at hw
  have hsum : Summable (fun m : ℕ => (2 : ℂ) * w ^ (m * (m + 1))) := by
    refine Summable.of_norm_bounded (g := fun m : ℕ => 2 * ‖w‖ ^ m)
      ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left 2) fun m => ?_
    rw [norm_mul, norm_pow, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (norm_nonneg w) hw.le (by nlinarith)) (by norm_num)
  have hinj : Function.Injective (fun m : ℕ => m * (m + 1)) := by
    intro m₁ m₂ h
    rcases lt_trichotomy m₁ m₂ with hlt | heq | hgt
    · nlinarith
    · exact heq
    · nlinarith
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    have hnex : ¬ ∃ m : ℕ, m * (m + 1) = n := hn
    simp [a, hnex]
  · refine hsum.hasSum.congr_fun fun m => ?_
    have hex : ∃ k : ℕ, k * (k + 1) = m * (m + 1) := ⟨m, rfl⟩
    dsimp only [Function.comp_apply, a]
    rw [if_pos hex]; norm_cast

lemma g3S_rat : ∃ a : ℕ → ℚ, a 0 = 1 ∧ HasSeries0 g3S (fun n => (a n : ℂ)) := by
  classical
  let b : ℕ → ℚ := fun n => if ∃ m : ℕ, (m + 1) ^ 2 = n then 2 else 0
  have hb0 : b 0 = 0 := if_neg (fun ⟨m, hm⟩ => pow_ne_zero 2 (Nat.succ_ne_zero m) hm)
  have hb_ser : HasSeries0 (fun w => ∑' m : ℕ, (2 : ℂ) * w ^ ((m + 1) ^ 2))
      (fun n => (b n : ℂ)) := by
    refine Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun w hw => ?_⟩
    rw [dist_zero_right] at hw
    have hsum : Summable (fun m : ℕ => (2 : ℂ) * w ^ ((m + 1) ^ 2)) := by
      refine Summable.of_norm_bounded (g := fun m : ℕ => 2 * ‖w‖ ^ m)
        ((summable_geometric_of_lt_one (norm_nonneg w) hw).mul_left 2) fun m => ?_
      rw [norm_mul, norm_pow, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (norm_nonneg w) hw.le (by nlinarith)) (by norm_num)
    have hinj : Function.Injective (fun m : ℕ => (m + 1) ^ 2) := by
      intro m₁ m₂ h; nlinarith
    refine (hinj.hasSum_iff ?_).mp ?_
    · intro n hn; simp [b, show ¬ ∃ m : ℕ, (m + 1) ^ 2 = n from hn]
    · refine hsum.hasSum.congr_fun fun m => ?_
      have hex : ∃ k : ℕ, (k + 1) ^ 2 = (m + 1) ^ 2 := ⟨m, rfl⟩
      dsimp only [Function.comp_apply, b]
      rw [if_pos hex]; norm_cast
  let a : ℕ → ℚ := fun n => (if n = 0 then 1 else 0) + b n
  refine ⟨a, by simp [a, hb0], ?_⟩
  have hc1 : HasSeries0 (fun _ => (1 : ℂ)) (fun n => ((if n = 0 then (1 : ℚ) else 0) : ℂ)) := by
    simpa [apply_ite (fun x : ℚ => (x : ℂ))] using HasSeries0.const 1
  have hadd := hc1.add hb_ser
  have hca : (fun n : ℕ => ((if n = 0 then (1 : ℚ) else 0) : ℂ) + (b n : ℂ)) =
      (fun n => (a n : ℂ)) := by funext n; by_cases hn : n = 0 <;> simp [a, hn]
  rw [hca] at hadd
  exact hadd.congr (Eventually.of_forall fun _ => rfl)

def hLam0 (w : ℂ) : ℂ := w * (g2S w ^ 4 * (g3S w ^ 4)⁻¹)
def hLam1 (w : ℂ) : ℂ := 1 - hLam0 w
def hLam2 (w : ℂ) : ℂ := g3S w ^ 4 * (g2S w ^ 4)⁻¹

lemma hLam_branches_rat :
    ∃ (a0 a1 a2 : ℕ → ℚ),
      a0 0 = 0 ∧ a0 1 = 16 ∧
      HasSeries0 hLam0 (fun n => (a0 n : ℂ)) ∧
      HasSeries0 hLam1 (fun n => (a1 n : ℂ)) ∧
      HasSeries0 hLam2 (fun n => (a2 n : ℂ)) := by
  obtain ⟨ag2, hag2_0, hg2⟩ := g2S_rat
  obtain ⟨ag3, hag3_0, hg3⟩ := g3S_rat
  have hg2_0 : g2S 0 = 2 := by rw [hg2.apply_zero, hag2_0]; norm_num
  have hg3_0 : g3S 0 = 1 := by rw [hg3.apply_zero, hag3_0]; norm_num
  have h24_rat : IsRatSeries0 (fun w => g2S w ^ 4) := (IsRatSeries0.pow ⟨ag2, hg2⟩ 4)
  have h34_rat : IsRatSeries0 (fun w => g3S w ^ 4) := (IsRatSeries0.pow ⟨ag3, hg3⟩ 4)
  have hu_rat : IsRatSeries0 (fun w => g2S w ^ 4 * (g3S w ^ 4)⁻¹) :=
    h24_rat.mul (h34_rat.inv (by rw [hg3_0]; norm_num))
  obtain ⟨au, hau⟩ := hu_rat
  have hau0 : au 0 = 16 := by
    have h0 : (au 0 : ℂ) = 16 := by
      rw [← hau.apply_zero, hg2_0, hg3_0]; norm_num
    exact_mod_cast h0
  let a0 : ℕ → ℚ := fun n => if 1 ≤ n then au (n - 1) else 0
  have ha0_ser : HasSeries0 hLam0 (fun n => (a0 n : ℂ)) := by
    have h := hau.mul_z_pow 1
    have hc : (fun n : ℕ => if 1 ≤ n then (au (n - 1) : ℂ) else 0) = (fun n => (a0 n : ℂ)) := by
      funext n; simp [a0, apply_ite (fun x : ℚ => (x : ℂ))]
    rw [hc] at h
    exact h.congr (Eventually.of_forall fun w => by simp [hLam0])
  have ha0_0 : a0 0 = 0 := rfl
  have ha0_1 : a0 1 = 16 := by simp [a0, hau0]
  obtain ⟨a1, ha1_ser⟩ : IsRatSeries0 hLam1 := by
    obtain ⟨c1, hc1⟩ := (IsRatSeries0.const 1).sub ⟨a0, ha0_ser⟩
    exact ⟨c1, hc1.congr (Eventually.of_forall fun _ => by simp [hLam1])⟩
  obtain ⟨a2, ha2_ser⟩ : IsRatSeries0 hLam2 :=
    h34_rat.mul (h24_rat.inv (by rw [hg2_0]; norm_num))
  exact ⟨a0, a1, a2, ha0_0, ha0_1, ha0_ser, ha1_ser, ha2_ser⟩

/-! ## Part 3B.3: Galois-equivariant `qD`-series of `mLambda (actMat (canonMat q) τ)` & `ℚ`-descent -/

lemma qD_series_of_cusp_upper {D : ℕ} (hD : 2 ≤ D)
    {a0 a1 a2 : ℕ → ℚ}
    (ha0 : HasSeries0 hLam0 (fun n => (a0 n : ℂ)))
    (ha1 : HasSeries0 hLam1 (fun n => (a1 n : ℂ)))
    (ha2 : HasSeries0 hLam2 (fun n => (a2 n : ℂ)))
    (c : Fin 3) (p s u : ℕ) (hps : p * s = D) :
    let ζ : ℂ := cexp (2 * ↑π * Complex.I / ((2 * D : ℕ) : ℂ))
    let r : ℕ → ℚ := fun n =>
      match c with
      | 0 => if D ^ 2 ≤ n ∧ p ^ 2 ∣ n - D ^ 2 then a0 ((n - D ^ 2) / p ^ 2) else 0
      | 1 => if D ^ 2 ≤ n ∧ p ^ 2 ∣ n - D ^ 2 then a1 ((n - D ^ 2) / p ^ 2) else 0
      | 2 => if D ^ 2 - p ^ 2 ≤ n ∧ p ^ 2 ∣ n - (D ^ 2 - p ^ 2)
             then a2 ((n - (D ^ 2 - p ^ 2)) / p ^ 2) else 0
    let Mexp : ℕ → ℕ := fun n =>
      match c with
      | 0 => (n - D ^ 2) / p ^ 2
      | 1 => (n - D ^ 2) / p ^ 2
      | 2 => (n - (D ^ 2 - p ^ 2)) / p ^ 2 + (2 * D - 1)
    let P : ℕ → ℚ[X] := fun n =>
      Polynomial.C (r n) * Polynomial.X ^ ((p * u * Mexp n) % (2 * D))
    let H : ℂ → ℂ := fun z =>
      match c with
      | 0 => z ^ (D ^ 2) * hLam0 (ζ ^ (p * u) * z ^ (p ^ 2))
      | 1 => z ^ (D ^ 2) * hLam1 (ζ ^ (p * u) * z ^ (p ^ 2))
      | 2 => ζ ^ ((p * u * (2 * D - 1)) % (2 * D)) *
               (z ^ (D ^ 2 - p ^ 2) * hLam2 (ζ ^ (p * u) * z ^ (p ^ 2)))
    HasSeries0 H (fun n => Polynomial.aeval ζ (P n)) := by
  intro ζ r Mexp P H
  have h2D_pos : 0 < 2 * D := by omega
  have hζ : IsPrimitiveRoot ζ (2 * D) := Complex.isPrimitiveRoot_exp (2 * D) h2D_pos.ne'
  have hζ_pow_mod : ∀ e : ℕ, ζ ^ (e % (2 * D)) = ζ ^ e := fun e => by
    conv_rhs => rw [← Nat.div_add_mod e (2 * D), pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  have hp_pos : 0 < p := Nat.pos_of_ne_zero fun h => by simp [h] at hps; omega
  have hp2_pos : 0 < p ^ 2 := pow_pos hp_pos 2
  fin_cases c
  · have hs := (ha0.comp_monomial (ζ ^ (p * u)) hp2_pos).mul_z_pow (D ^ 2)
    convert hs using 1
    funext n
    simp only [P, r, Mexp, map_mul, Polynomial.aeval_C, eq_ratCast, map_pow, Polynomial.aeval_X,
      hζ_pow_mod]
    by_cases h1 : D ^ 2 ≤ n
    · by_cases h2 : p ^ 2 ∣ n - D ^ 2
      · simp only [h1, h2, and_self, ↓reduceIte, pow_mul]; ring
      · simp [h1, h2]
    · simp [h1]
  · have hs := (ha1.comp_monomial (ζ ^ (p * u)) hp2_pos).mul_z_pow (D ^ 2)
    convert hs using 1
    funext n
    simp only [P, r, Mexp, map_mul, Polynomial.aeval_C, eq_ratCast, map_pow, Polynomial.aeval_X,
      hζ_pow_mod]
    by_cases h1 : D ^ 2 ≤ n
    · by_cases h2 : p ^ 2 ∣ n - D ^ 2
      · simp only [h1, h2, and_self, ↓reduceIte, pow_mul]; ring
      · simp [h1, h2]
    · simp [h1]
  · have hs := ((ha2.comp_monomial (ζ ^ (p * u)) hp2_pos).mul_z_pow (D ^ 2 - p ^ 2)).const_mul
      (ζ ^ ((p * u * (2 * D - 1)) % (2 * D)))
    convert hs using 1
    funext n
    simp only [P, r, Mexp, map_mul, Polynomial.aeval_C, eq_ratCast, map_pow, Polynomial.aeval_X,
      hζ_pow_mod]
    by_cases h1 : D ^ 2 - p ^ 2 ≤ n
    · by_cases h2 : p ^ 2 ∣ n - (D ^ 2 - p ^ 2)
      · simp only [h1, h2, and_self, ↓reduceIte]
        rw [← pow_mul, mul_add, pow_add]; ring
      · simp [h1, h2]
    · simp [h1]

lemma galois_monomial_eq {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    (r : ℚ) (M pu pu' v : ℕ) (hmod : pu' % N = (v * pu) % N) :
    Polynomial.aeval (ζ ^ v) (Polynomial.C r * Polynomial.X ^ ((pu * M) % N)) =
      Polynomial.aeval ζ (Polynomial.C r * Polynomial.X ^ ((pu' * M) % N)) := by
  have hpow : ∀ e : ℕ, ζ ^ (e % N) = ζ ^ e := fun e => by
    conv_rhs => rw [← Nat.div_add_mod e N, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
  simp only [map_mul, Polynomial.aeval_C, eq_ratCast, map_pow, Polynomial.aeval_X]
  congr 1
  have hζv : IsPrimitiveRoot (ζ ^ v) 1 ∨ (ζ ^ v) ^ N = 1 :=
    Or.inr (by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow])
  have h1 : (ζ ^ v) ^ ((pu * M) % N) = ζ ^ (v * pu * M) := by
    have hvN : (ζ ^ v) ^ N = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hmodv : (ζ ^ v) ^ ((pu * M) % N) = (ζ ^ v) ^ (pu * M) := by
      conv_rhs => rw [← Nat.div_add_mod (pu * M) N, pow_add, pow_mul, hvN, one_pow, one_mul]
    rw [hmodv, ← pow_mul, mul_assoc]
  have h2 : ζ ^ ((pu' * M) % N) = ζ ^ ((v * pu * M) % N) := by
    congr 1
    rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
  rw [h1, h2, hpow]

/-! ## Part 3B.4: Analytic identity along `i * y` (`y → +∞`) & descent from `qD` to `qHalf` -/

lemma analytic_eq_of_exp_ray {F G : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (hG : AnalyticAt ℂ G 0)
    {D : ℕ} (hD : 0 < D) {Y₀ : ℝ}
    (heq : ∀ y : ℝ, Y₀ ≤ y →
      F (cexp (-↑π * (y : ℂ) / (D : ℂ))) = G (cexp (-↑π * (y : ℂ) / (D : ℂ)))) :
    F =ᶠ[𝓝 (0 : ℂ)] G := by
  have hana : AnalyticAt ℂ (fun z => F z - G z) 0 := hF.sub hG
  rcases hana.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
  · exact h0.mono fun z hz => sub_eq_zero.mp hz
  · exfalso
    rw [eventually_nhdsWithin_iff] at hne
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hne
    have hDr : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
    have hlim : Tendsto (fun y : ℝ => Real.exp (-π * y / (D : ℝ))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hc : -(π / (D : ℝ)) < 0 := neg_neg_of_pos (div_pos Real.pi_pos hDr)
      have ht := Filter.Tendsto.const_mul_atTop_of_neg hc tendsto_id
      exact ht.congr fun y => by simp only [id_eq]; ring
    obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp
      (hlim.eventually (Metric.ball_mem_nhds 0 hδ))
    set y := max Y₀ Y₁
    let z : ℂ := cexp (-↑π * (y : ℂ) / (D : ℂ))
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hz_eq : z = ((Real.exp (-π * y / (D : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; simp only [z]; push_cast; ring_nf
    have hz_dist : dist z 0 < δ := by
      have hd := hY₁ y (le_max_right _ _)
      rw [hz_eq, dist_zero_right, Complex.norm_real]
      rwa [dist_zero_right] at hd
    exact hball hz_dist hz_ne (sub_eq_zero.mpr (heq y (le_max_left _ _)))

lemma rat_of_mul_z_pow_comp_pow {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    {D : ℕ} (hD : 0 < D) (L : ℕ)
    (hrat : IsRatSeries0 (fun z => z ^ L * g (z ^ D))) :
    IsRatSeries0 g := by
  obtain ⟨c, hc⟩ := HasSeries0.of_analyticAt hg
  have h1 : HasSeries0 (fun z => z ^ L * g (z ^ D))
      (fun n => if L ≤ n then (if D ∣ n - L then c ((n - L) / D) else 0) else 0) := by
    have hcomp := hc.comp_monomial 1 hD
    simp only [one_pow, one_mul] at hcomp
    exact hcomp.mul_z_pow L
  obtain ⟨a, ha⟩ := hrat
  have heq := congrFun (ha.unique h1)
  refine IsRatSeries0.of_hasSeries0 hc fun m => ⟨a (D * m + L), ?_⟩
  have hm := heq (D * m + L)
  simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, dvd_mul_right,
    Nat.mul_div_cancel_left m hD] at hm
  exact hm

/-! ## Part 3B.5: Two-point Möbius uniqueness, discrete-zero countability, and irreducibility of `Λ` -/

lemma mobius_agree_finite {M₁ M₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : M₁.det = M₂.det) (hpos : 0 < M₁.det)
    (hne : M₁ ≠ M₂) (hneg : M₁ ≠ -M₂) :
    Set.Finite {t : ℝ |
      ((M₁ 0 0 : ℂ) * ((t : ℂ) + Complex.I) + (M₁ 0 1 : ℂ)) *
        ((M₂ 1 0 : ℂ) * ((t : ℂ) + Complex.I) + (M₂ 1 1 : ℂ)) =
      ((M₂ 0 0 : ℂ) * ((t : ℂ) + Complex.I) + (M₂ 0 1 : ℂ)) *
        ((M₁ 1 0 : ℂ) * ((t : ℂ) + Complex.I) + (M₁ 1 1 : ℂ))} := by
  set a₁ := M₁ 0 0; set b₁ := M₁ 0 1; set c₁ := M₁ 1 0; set d₁ := M₁ 1 1
  set a₂ := M₂ 0 0; set b₂ := M₂ 0 1; set c₂ := M₂ 1 0; set d₂ := M₂ 1 1
  have hd1 : a₁ * d₁ - b₁ * c₁ = M₁.det := (Matrix.det_fin_two M₁).symm
  have hd2 : a₂ * d₂ - b₂ * c₂ = M₁.det := by rw [hdet]; exact (Matrix.det_fin_two M₂).symm
  let Q : ℂ[X] :=
    Polynomial.C ((a₁ * c₂ - a₂ * c₁ : ℤ) : ℂ) * Polynomial.X ^ 2 +
    Polynomial.C ((a₁ * d₂ + b₁ * c₂ - a₂ * d₁ - b₂ * c₁ : ℤ) : ℂ) * Polynomial.X +
    Polynomial.C ((b₁ * d₂ - b₂ * d₁ : ℤ) : ℂ)
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hc2 : a₁ * c₂ - a₂ * c₁ = 0 := by
      have h := congrArg (fun P : ℂ[X] => P.coeff 2) hQ0
      simp only [Q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h
      norm_num at h; exact_mod_cast h
    have hc0 : b₁ * d₂ - b₂ * d₁ = 0 := by
      have h := congrArg (fun P : ℂ[X] => P.coeff 0) hQ0
      simp only [Q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h
      norm_num at h; exact_mod_cast h
    have hc1 : a₁ * d₂ - b₂ * c₁ = a₂ * d₁ - b₁ * c₂ := by
      have h := congrArg (fun P : ℂ[X] => P.coeff 1) hQ0
      simp only [Q, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C, coeff_zero] at h
      norm_num at h
      have hz : a₁ * d₂ + b₁ * c₂ - a₂ * d₁ - b₂ * c₁ = 0 := by exact_mod_cast h
      linarith
    set u : ℤ := a₁ * d₂ - b₂ * c₁
    set v : ℤ := a₂ * d₁ - b₁ * c₂
    have huv : u = v := hc1
    have hu_sq : u ^ 2 = M₁.det ^ 2 := by
      have hid : u * v = (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) -
          (a₁ * c₂ - a₂ * c₁) * (b₁ * d₂ - b₂ * d₁) := by ring
      rw [← huv, hd1, hd2, hc2, hc0] at hid
      linarith
    have hpm : u = M₁.det ∨ u = -M₁.det := sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq
    have ha : u * a₂ = M₁.det * a₁ := by linear_combination a₁ * hd2 + b₂ * hc2
    have hb : u * b₂ = M₁.det * b₁ := by linear_combination b₁ * hd2 - a₂ * hc0 + b₂ * huv
    have hc : u * c₂ = M₁.det * c₁ := by linear_combination c₁ * hd2 + d₂ * hc2
    have hd : u * d₂ = M₁.det * d₁ := by linear_combination d₁ * hd2 - c₂ * hc0 + d₂ * huv
    rcases hpm with hu | hu
    · apply hne
      rw [hu] at ha hb hc hd
      ext i j; fin_cases i <;> fin_cases j
      · exact mul_left_cancel₀ hpos.ne' ha.symm
      · exact mul_left_cancel₀ hpos.ne' hb.symm
      · exact mul_left_cancel₀ hpos.ne' hc.symm
      · exact mul_left_cancel₀ hpos.ne' hd.symm
    · apply hneg
      rw [hu] at ha hb hc hd
      ext i j; fin_cases i <;> fin_cases j
      · exact mul_left_cancel₀ hpos.ne' (by change M₁.det * a₁ = M₁.det * (-a₂); linarith)
      · exact mul_left_cancel₀ hpos.ne' (by change M₁.det * b₁ = M₁.det * (-b₂); linarith)
      · exact mul_left_cancel₀ hpos.ne' (by change M₁.det * c₁ = M₁.det * (-c₂); linarith)
      · exact mul_left_cancel₀ hpos.ne' (by change M₁.det * d₁ = M₁.det * (-d₂); linarith)
  have hinj : Function.Injective (fun t : ℝ => (t : ℂ) + Complex.I) := fun t₁ t₂ h =>
    Complex.ofReal_injective (add_right_cancel h)
  have hfin_roots : Set.Finite {z : ℂ | Q.eval z = 0} := by
    refine Q.roots.toFinset.finite_toSet.subset fun z hz => ?_
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr hz)
  refine (hfin_roots.preimage hinj.injOn).subset fun t ht => ?_
  have ht' : ((a₁ : ℂ) * ((t : ℂ) + Complex.I) + (b₁ : ℂ)) *
        ((c₂ : ℂ) * ((t : ℂ) + Complex.I) + (d₂ : ℂ)) =
      ((a₂ : ℂ) * ((t : ℂ) + Complex.I) + (b₂ : ℂ)) *
        ((c₁ : ℂ) * ((t : ℂ) + Complex.I) + (d₁ : ℂ)) := ht
  change Q.eval ((t : ℂ) + Complex.I) = 0
  simp only [Q, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  push_cast
  linear_combination ht'

def horoLine (t : ℝ) : ℍ :=
  ⟨(t : ℂ) + Complex.I, by simp [Complex.I_im]⟩

lemma countable_horoLine_zeros {Φ : ℍ → ℂ} (hΦ : MDiff Φ)
    (hnc : ∃ τ₀ : ℍ, Φ τ₀ ≠ 0) :
    Set.Countable {t : ℝ | Φ (horoLine t) = 0} := by
  obtain ⟨τ₀, hτ₀⟩ := hnc
  set Z : Set ℝ := {t : ℝ | Φ (horoLine t) = 0}
  have hcont_h : Continuous horoLine :=
    continuous_induced_rng.mpr (continuous_ofReal.add continuous_const)
  have hdisc : DiscreteTopology Z := by
    rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨t, ht⟩
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hpre : IsPreconnected {z : ℂ | 0 < z.im} := (convex_halfSpace_im_gt 0).isPreconnected
    have hana_on : AnalyticOnNhd ℂ (Φ ∘ ofComplex) {z : ℂ | 0 < z.im} :=
      (UpperHalfPlane.mdifferentiable_iff.mp hΦ).analyticOnNhd hopen
    have hana : AnalyticAt ℂ (Φ ∘ ofComplex) (horoLine t : ℂ) := hana_on _ (horoLine t).2
    have hisol : ∀ᶠ z in 𝓝[≠] (horoLine t : ℂ), (Φ ∘ ofComplex) z ≠ 0 := by
      rcases hana.eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · exfalso
        have hfreq : ∃ᶠ z in 𝓝[≠] (horoLine t : ℂ), (Φ ∘ ofComplex) z = 0 :=
          (eventually_nhdsWithin_of_eventually_nhds h0).frequently
        have hall := hana_on.eqOn_zero_of_preconnected_of_frequently_eq_zero
          hpre (horoLine t).2 hfreq
        have : Φ τ₀ = 0 := by simpa using hall τ₀.2
        exact hτ₀ this
      · exact hne
    rw [eventually_nhdsWithin_iff] at hisol
    have hev : ∀ᶠ s : ℝ in 𝓝 t,
        (horoLine s : ℂ) ≠ (horoLine t : ℂ) → (Φ ∘ ofComplex) (horoLine s : ℂ) ≠ 0 :=
      (UpperHalfPlane.continuous_coe.comp hcont_h).continuousAt.eventually hisol
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    exact isOpen_induced_iff.mpr ⟨Metric.ball t δ, Metric.isOpen_ball, Set.ext fun ⟨s, hs⟩ => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.mk.injEq]
      refine ⟨fun hsd => not_not.mp fun hne => ?_, fun heq => heq ▸ Metric.mem_ball_self hδ⟩
      have hcne : (horoLine s : ℂ) ≠ (horoLine t : ℂ) := fun h =>
        hne (Complex.ofReal_injective (add_right_cancel h))
      have hnz := hball hsd hcne
      simp only [Function.comp_apply, ofComplex_apply] at hnz
      exact hnz hs⟩
  have : Countable Z := by
    have hball : ∀ z : Z, ∃ r : ℝ, 0 < r ∧ ∀ w : Z, |w.1 - z.1| < r → w = z := fun z => by
      obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.mp (isOpen_discrete ({z} : Set Z))
      have hzU : z.1 ∈ U := by
        have : z ∈ (Subtype.val ⁻¹' U : Set Z) := by rw [hUeq]; exact rfl
        exact this
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hUo z.1 hzU
      refine ⟨r, hr, fun w hw => ?_⟩
      have hwU : w ∈ (Subtype.val ⁻¹' U : Set Z) :=
        hsub (by rwa [Metric.mem_ball, Real.dist_eq])
      rwa [hUeq, Set.mem_singleton_iff] at hwU
    choose r hr hiso using hball
    have hrat : ∀ z : Z, ∃ q : ℚ, |z.1 - (q : ℝ)| < r z / 2 := fun z => by
      obtain ⟨q, hq⟩ := exists_rat_btwn (show z.1 - r z / 2 < z.1 + r z / 2 by linarith [hr z])
      exact ⟨q, abs_lt.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩⟩
    choose q hq using hrat
    refine Function.Injective.countable (f := q) fun z₁ z₂ heq => ?_
    have h1 := hq z₁; have h2 := hq z₂; rw [← heq] at h2
    have htri : |z₁.1 - z₂.1| ≤ |z₁.1 - (q z₁ : ℝ)| + |z₂.1 - (q z₁ : ℝ)| := by
      have : z₁.1 - z₂.1 = (z₁.1 - (q z₁ : ℝ)) - (z₂.1 - (q z₁ : ℝ)) := by ring
      rw [this]; exact abs_sub _ _
    rcases le_total (r z₁) (r z₂) with hle | hle
    · exact hiso z₂ z₁ (by linarith)
    · exact (hiso z₁ z₂ (by rw [abs_sub_comm]; linarith)).symm
  exact Set.countable_coe_iff.mp this

lemma sl2_countable : Countable SL(2, ℤ) :=
  Function.Injective.countable (f := fun g : SL(2, ℤ) => fun i j : Fin 2 => g.1 i j)
    (fun _ _ h => Subtype.ext (Matrix.ext fun i j => congrFun (congrFun h i) j))

def evalBivC' (F : Polynomial ℂ[X]) (x y : ℂ) : ℂ :=
  (F.map (Polynomial.evalRingHom x)).eval y

lemma evalBivC'_mul (F G : Polynomial ℂ[X]) (x y : ℂ) :
    evalBivC' (F * G) x y = evalBivC' F x y * evalBivC' G x y := by
  simp [evalBivC', Polynomial.map_mul]

lemma evalBivC'_mdiff (F : Polynomial ℂ[X]) {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g) :
    MDiff (fun τ : ℍ => evalBivC' F (f τ) (g τ)) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hf' : DifferentiableOn ℂ (f ∘ ofComplex) {z | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp hf
  have hg' : DifferentiableOn ℂ (g ∘ ofComplex) {z | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp hg
  have hpoly : ∀ P : ℂ[X],
      DifferentiableOn ℂ (fun z => P.eval (f (ofComplex z))) {z | 0 < z.im} := fun P => by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => exact (hP.add hQ).congr fun _ _ => by simp
    | monomial n c =>
      exact ((differentiableOn_const c).mul (hf'.pow n)).congr fun _ _ => by simp
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h1 h2 =>
    exact (h1.add h2).congr fun z _ => by
      simp [Function.comp_apply, evalBivC', Polynomial.map_add]
  | monomial n P =>
    exact ((hpoly P).mul (hg'.pow n)).congr fun z _ => by
      simp [Function.comp_apply, evalBivC', Polynomial.map_monomial]

/-- Given a primitive `L ∈ ℂ[X][Y]` of `Y`-degree `r ≥ 1` whose leading coefficient never vanishes
on `mLambda(ℍ)` and which splits at every `τ : ℍ` as `lc(λ(τ)) * ∏ i : ι, (Y - λ(actMat (M i) τ))`,
where the matrices `M i` have equal positive determinant `D`, satisfy `g * M i₁ ≠ M i₂` for all
`g ∈ Γ(2)` and `i₁ ≠ i₂`, and lie in a single `Γ(2)` double coset, `L` is irreducible in
`ℂ[X][Y]`. -/
theorem irreducible_modular_biv {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {mLambda : ℍ → ℂ} (hmL_mdiff : MDiff mLambda)
    (hmL_eq_iff : ∀ τ₁ τ₂ : ℍ,
      mLambda τ₁ = mLambda τ₂ ↔ ∃ g ∈ CongruenceSubgroup.Gamma 2, g • τ₁ = τ₂)
    {D : ℤ} (hD : 0 < D)
    (M : ι → Matrix (Fin 2) (Fin 2) ℤ)
    (hM_det : ∀ i : ι, (M i).det = D)
    (hM_sep : ∀ {i₁ i₂ : ι}, i₁ ≠ i₂ →
      ∀ g ∈ CongruenceSubgroup.Gamma 2, g.1 * M i₁ ≠ M i₂)
    (hM_trans : ∀ i₁ i₂ : ι, ∃ g₁ ∈ CongruenceSubgroup.Gamma 2,
      ∃ g₂ ∈ CongruenceSubgroup.Gamma 2, M i₂ = g₁.1 * M i₁ * g₂.1)
    (actM : ∀ (N : Matrix (Fin 2) (Fin 2) ℤ), 0 < N.det → ℍ → ℍ)
    (hact_def : ∀ (N : Matrix (Fin 2) (Fin 2) ℤ) (hN : 0 < N.det) (τ : ℍ),
      ((actM N hN τ : ℍ) : ℂ) =
        ((N 0 0 : ℂ) * (τ : ℂ) + (N 0 1 : ℂ)) / ((N 1 0 : ℂ) * (τ : ℂ) + (N 1 1 : ℂ)))
    (hact_denom : ∀ (N : Matrix (Fin 2) (Fin 2) ℤ), 0 < N.det → ∀ τ : ℍ,
      (N 1 0 : ℂ) * (τ : ℂ) + (N 1 1 : ℂ) ≠ 0)
    (hact_mul : ∀ {N₁ N₂ : Matrix (Fin 2) (Fin 2) ℤ} (h1 : 0 < N₁.det) (h2 : 0 < N₂.det)
      (h12 : 0 < (N₁ * N₂).det) (τ : ℍ),
      actM (N₁ * N₂) h12 τ = actM N₁ h1 (actM N₂ h2 τ))
    (hact_sl2 : ∀ (g : SL(2, ℤ)) (hg : 0 < g.1.det) (τ : ℍ), actM g.1 hg τ = g • τ)
    {L : Polynomial ℂ[X]} (hL_prim : L.IsPrimitive)
    (hL_deg : L.natDegree = Fintype.card ι)
    (hL_lc : ∀ τ : ℍ, L.leadingCoeff.eval (mLambda τ) ≠ 0)
    (hL_split : ∀ τ : ℍ, L.map (Polynomial.evalRingHom (mLambda τ)) =
      Polynomial.C (L.leadingCoeff.eval (mLambda τ)) *
        ∏ i : ι, (Polynomial.X -
          Polynomial.C (mLambda (actM (M i) (by rw [hM_det i]; exact hD) τ)))) :
    Irreducible L := by
  have hmL_inv : ∀ g ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ, mLambda (g • τ) = mLambda τ :=
    fun g hg τ => (hmL_eq_iff (g • τ) τ).mpr ⟨g⁻¹, inv_mem hg, inv_smul_smul g τ⟩
  have hDi : ∀ i : ι, 0 < (M i).det := fun i => by rw [hM_det i]; exact hD
  have hr_pos : 0 < Fintype.card ι := Fintype.card_pos
  have hL_ne : L ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hL_deg; omega
  have hact_mdiff : ∀ i : ι, MDiff (fun τ : ℍ => actM (M i) (hDi i) τ) := fun i => by
    have hcoe_mdiff : MDiff (fun τ : ℍ => ((actM (M i) (hDi i) τ : ℍ) : ℂ)) := by
      rw [UpperHalfPlane.mdifferentiable_iff]
      intro z hz
      let τ : ℍ := ⟨z, hz⟩
      have hnum : DifferentiableAt ℂ
          (fun w : ℂ => (M i 0 0 : ℂ) * w + (M i 0 1 : ℂ)) z :=
        (differentiableAt_id.const_mul _).add (differentiableAt_const _)
      have hden : DifferentiableAt ℂ
          (fun w : ℂ => (M i 1 0 : ℂ) * w + (M i 1 1 : ℂ)) z :=
        (differentiableAt_id.const_mul _).add (differentiableAt_const _)
      have hd : DifferentiableAt ℂ
          ((fun u : ℍ => ((actM (M i) (hDi i) u : ℍ) : ℂ)) ∘ ofComplex) z := by
        refine (hnum.div hden (hact_denom (M i) (hDi i) τ)).congr_of_eventuallyEq ?_
        have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
        refine Filter.mem_of_superset (hopen.mem_nhds hz) fun w hw => ?_
        change ((actM (M i) (hDi i) (ofComplex w) : ℍ) : ℂ) = _
        rw [hact_def, ofComplex_apply_of_im_pos hw]; rfl
      exact hd.differentiableWithinAt
    intro τ
    have hof : MDiffAt ofComplex ((actM (M i) (hDi i) τ : ℍ) : ℂ) :=
      UpperHalfPlane.mdifferentiableAt_ofComplex (actM (M i) (hDi i) τ).2
    have hcomp := hof.comp τ (hcoe_mdiff τ)
    simpa only [Function.comp_def, ofComplex_apply] using hcomp
  have hnot_unit : ¬ IsUnit L := by
    intro hu
    have hd0 : L.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  refine irreducible_iff.mpr ⟨hnot_unit, fun F₁ F₂ hfac => ?_⟩
  have hF1_ne : F₁ ≠ 0 := left_ne_zero_of_mul (hfac ▸ hL_ne)
  have hF2_ne : F₂ ≠ 0 := right_ne_zero_of_mul (hfac ▸ hL_ne)
  by_cases hd1 : F₁.natDegree = 0
  · left
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd1
    have hc_dvd : Polynomial.C c ∣ L := ⟨F₂, hfac⟩
    have hc_unit : IsUnit c := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hL_prim c hc_dvd
    exact hc_unit.map Polynomial.C
  · by_cases hd2 : F₂.natDegree = 0
    · right
      obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hd2
      have hc_dvd : Polynomial.C c ∣ L := ⟨F₁, by rw [hfac, mul_comm]⟩
      have hc_unit : IsUnit c := Polynomial.isPrimitive_iff_isUnit_of_C_dvd.mp hL_prim c hc_dvd
      exact hc_unit.map Polynomial.C
    · exfalso
      have hd1_pos : 0 < F₁.natDegree := Nat.pos_of_ne_zero hd1
      have hd2_pos : 0 < F₂.natDegree := Nat.pos_of_ne_zero hd2
      have hm1_mem : (-(1 : SL(2, ℤ))) ∈ CongruenceSubgroup.Gamma 2 := by
        rw [CongruenceSubgroup.Gamma_mem]; simp
      let BadPair : ι × ι → Set ℝ := fun p =>
        if p.1 = p.2 then ∅ else
          {t : ℝ | mLambda (actM (M p.1) (hDi p.1) (horoLine t)) =
                   mLambda (actM (M p.2) (hDi p.2) (horoLine t))}
      have hBP_cnt : ∀ p : ι × ι, (BadPair p).Countable := by
        classical
        rintro ⟨i₁, i₂⟩
        by_cases hij : i₁ = i₂
        · simp [BadPair, hij]
        · simp only [BadPair, if_neg hij]
          have : Countable SL(2, ℤ) := sl2_countable
          let Sg : SL(2, ℤ) → Set ℝ := fun g =>
            {t : ℝ | g ∈ CongruenceSubgroup.Gamma 2 ∧
              g • actM (M i₁) (hDi i₁) (horoLine t) = actM (M i₂) (hDi i₂) (horoLine t)}
          have hsub : {t : ℝ | mLambda (actM (M i₁) (hDi i₁) (horoLine t)) =
              mLambda (actM (M i₂) (hDi i₂) (horoLine t))} ⊆ ⋃ g : SL(2, ℤ), Sg g := by
            intro t ht
            obtain ⟨g, hg, hgt⟩ := (hmL_eq_iff _ _).mp ht
            exact Set.mem_iUnion.mpr ⟨g, hg, hgt⟩
          refine (Set.countable_iUnion fun g => ?_).mono hsub
          by_cases hg : g ∈ CongruenceSubgroup.Gamma 2
          · have hgdet : 0 < (g.1 * M i₁).det := by
              rw [Matrix.det_mul, g.2, one_mul]; exact hDi i₁
            have hdet_eq : (g.1 * M i₁).det = (M i₂).det := by
              rw [Matrix.det_mul, g.2, one_mul, hM_det i₁, hM_det i₂]
            have hne1 : g.1 * M i₁ ≠ M i₂ := hM_sep hij g hg
            have hne2 : g.1 * M i₁ ≠ -M i₂ := fun h => by
              have : ((-(1 : SL(2, ℤ)) * g).1) * M i₁ = M i₂ := by
                change (-(1 : Matrix (Fin 2) (Fin 2) ℤ) * g.1) * M i₁ = M i₂
                rw [Matrix.neg_mul, Matrix.one_mul, Matrix.neg_mul, h, neg_neg]
              exact hM_sep hij (-(1 : SL(2, ℤ)) * g) (mul_mem hm1_mem hg) this
            refine (mobius_agree_finite hdet_eq hgdet hne1 hne2).countable.mono fun t ht => ?_
            have hact_eq : actM (g.1 * M i₁) hgdet (horoLine t) =
                actM (M i₂) (hDi i₂) (horoLine t) := by
              rw [hact_mul (by rw [g.2]; exact zero_lt_one) (hDi i₁) hgdet, hact_sl2]
              exact ht.2
            have hce := congrArg (fun w : ℍ => (w : ℂ)) hact_eq
            rw [hact_def, hact_def,
              div_eq_div_iff (hact_denom _ hgdet _) (hact_denom _ (hDi i₂) _)] at hce
            exact hce
          · have hemp : Sg g = ∅ := Set.eq_empty_of_forall_notMem fun _ h => hg h.1
            rw [hemp]; exact Set.countable_empty
      let Bad : Set ℝ := ⋃ p : ι × ι, BadPair p
      have hBad_cnt : Bad.Countable := Set.countable_iUnion hBP_cnt
      -- For every `t : ℝ`, both `F₁(λ(horoLine t), ·)` and `F₂(λ(horoLine t), ·)` vanish at
      -- some `λ(actM (M i) (horoLine t))`!
      let Z₁ : ι → Set ℝ := fun i =>
        {t : ℝ | evalBivC' F₁ (mLambda (horoLine t))
          (mLambda (actM (M i) (hDi i) (horoLine t))) = 0}
      let Z₂ : ι → Set ℝ := fun i =>
        {t : ℝ | evalBivC' F₂ (mLambda (horoLine t))
          (mLambda (actM (M i) (hDi i) (horoLine t))) = 0}
      have hcover : ∀ t : ℝ, ∃ p : ι × ι, t ∈ Z₁ p.1 ∩ Z₂ p.2 := by
        intro t
        set x := mLambda (horoLine t)
        let y : ι → ℂ := fun i => mLambda (actM (M i) (hDi i) (horoLine t))
        have hlc_prod : F₁.leadingCoeff.eval x * F₂.leadingCoeff.eval x =
            L.leadingCoeff.eval x := by
          rw [hfac, Polynomial.leadingCoeff_mul, Polynomial.eval_mul]
        have hlc_ne := hL_lc (horoLine t)
        have hlc1 : F₁.leadingCoeff.eval x ≠ 0 := left_ne_zero_of_mul (hlc_prod.symm ▸ hlc_ne)
        have hlc2 : F₂.leadingCoeff.eval x ≠ 0 := right_ne_zero_of_mul (hlc_prod.symm ▸ hlc_ne)
        let f₁ : ℂ[X] := F₁.map (Polynomial.evalRingHom x)
        let f₂ : ℂ[X] := F₂.map (Polynomial.evalRingHom x)
        have hf1_deg : f₁.natDegree = F₁.natDegree :=
          Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc1
        have hf2_deg : f₂.natDegree = F₂.natDegree :=
          Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ hlc2
        have hprod_eq : f₁ * f₂ =
            Polynomial.C (L.leadingCoeff.eval x) *
              ∏ i : ι, (Polynomial.X - Polynomial.C (y i)) := by
          have hs := hL_split (horoLine t)
          have hfm : L.map (Polynomial.evalRingHom x) = f₁ * f₂ := by
            rw [hfac, Polynomial.map_mul]
          exact hfm.symm.trans hs
        have hpick_root : ∀ g : ℂ[X], 0 < g.natDegree →
            g ∣ Polynomial.C (L.leadingCoeff.eval x) *
              ∏ i : ι, (Polynomial.X - Polynomial.C (y i)) →
            ∃ i : ι, g.eval (y i) = 0 := by
          intro g hg_deg hgdvd
          obtain ⟨p, hp_irr, hp_dvd⟩ := Polynomial.exists_irreducible_of_natDegree_pos hg_deg
          have hp_prod : p ∣ ∏ i : ι, (Polynomial.X - Polynomial.C (y i)) := by
            rcases hp_irr.prime.dvd_mul.mp (dvd_trans hp_dvd hgdvd) with hc | hpr
            · exfalso
              exact hp_irr.not_isUnit (isUnit_of_dvd_unit hc
                ((isUnit_iff_ne_zero.mpr hlc_ne).map Polynomial.C))
            · exact hpr
          obtain ⟨i, _, hpi⟩ := (hp_irr.prime.dvd_finsetProd_iff _).mp hp_prod
          have hlin_irr : Irreducible (Polynomial.X - Polynomial.C (y i)) :=
            Polynomial.irreducible_X_sub_C (y i)
          have hassoc : Associated p (Polynomial.X - Polynomial.C (y i)) := by
            rcases hpi with ⟨q, hq⟩
            rcases hlin_irr.isUnit_or_isUnit hq with hp_u | hq_u
            · exact absurd hp_u hp_irr.not_isUnit
            · exact ⟨hq_u.unit, hq.symm⟩
          have hlin_dvd : Polynomial.X - Polynomial.C (y i) ∣ g :=
            hassoc.symm.dvd.trans hp_dvd
          exact ⟨i, Polynomial.dvd_iff_isRoot.mp hlin_dvd⟩
        obtain ⟨i₁, hi₁⟩ := hpick_root f₁ (by omega) ⟨f₂, hprod_eq.symm⟩
        obtain ⟨i₂, hi₂⟩ := hpick_root f₂ (by omega) ⟨f₁, hprod_eq.symm.trans (mul_comm f₁ f₂)⟩
        exact ⟨(i₁, i₂), hi₁, hi₂⟩
      have huniv_sub : (Set.univ : Set ℝ) ⊆
          Bad ∪ ⋃ p : ι × ι, ((Z₁ p.1 ∩ Z₂ p.2) \ Bad) := by
        intro t _
        by_cases hB : t ∈ Bad
        · exact Or.inl hB
        · obtain ⟨p, hp⟩ := hcover t
          exact Or.inr (Set.mem_iUnion.mpr ⟨p, hp, hB⟩)
      have hnot_all_cnt : ∃ p : ι × ι, ¬ ((Z₁ p.1 ∩ Z₂ p.2) \ Bad).Countable := by
        by_contra hall
        push Not at hall
        have hcnt : (Set.univ : Set ℝ).Countable :=
          (hBad_cnt.union (Set.countable_iUnion hall)).mono huniv_sub
        exact Cardinal.not_countable_real hcnt
      obtain ⟨⟨i₁, i₂⟩, hunc⟩ := hnot_all_cnt
      have hnonempty : ((Z₁ i₁ ∩ Z₂ i₂) \ Bad).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun he => hunc (by simp [he])
      have hZ1_unc : ¬ (Z₁ i₁).Countable := fun hc =>
        hunc (hc.mono fun _ h => h.1.1)
      have hF1_zero : ∀ τ : ℍ,
          evalBivC' F₁ (mLambda τ) (mLambda (actM (M i₁) (hDi i₁) τ)) = 0 := by
        by_contra hnz
        push Not at hnz
        have hmd : MDiff (fun τ : ℍ =>
            evalBivC' F₁ (mLambda τ) (mLambda (actM (M i₁) (hDi i₁) τ))) :=
          evalBivC'_mdiff F₁ hmL_mdiff (hmL_mdiff.comp (hact_mdiff i₁))
        exact hZ1_unc (countable_horoLine_zeros hmd hnz)
      -- Transport `hF1_zero` from `i₁` to `i₂` using single-double-coset transitivity!
      obtain ⟨g₁, hg₁, g₂, hg₂, htrans⟩ := hM_trans i₁ i₂
      have hF1_i2 : ∀ τ : ℍ,
          evalBivC' F₁ (mLambda τ) (mLambda (actM (M i₂) (hDi i₂) τ)) = 0 := by
        intro τ
        have h0 := hF1_zero (g₂ • τ)
        rw [hmL_inv g₂ hg₂ τ] at h0
        have hy_eq : mLambda (actM (M i₂) (hDi i₂) τ) =
            mLambda (actM (M i₁) (hDi i₁) (g₂ • τ)) := by
          have hg1_pos : 0 < g₁.1.det := by rw [g₁.2]; exact zero_lt_one
          have hg2_pos : 0 < g₂.1.det := by rw [g₂.2]; exact zero_lt_one
          have hg1M_pos : 0 < (g₁.1 * M i₁).det := by
            rw [Matrix.det_mul, g₁.2, one_mul]; exact hDi i₁
          have h12_pos : 0 < (g₁.1 * M i₁ * g₂.1).det := by
            rw [Matrix.det_mul, g₂.2, mul_one]; exact hg1M_pos
          have hact_eq : actM (M i₂) (hDi i₂) τ = g₁ • actM (M i₁) (hDi i₁) (g₂ • τ) := by
            have hc : actM (M i₂) (hDi i₂) τ = actM (g₁.1 * M i₁ * g₂.1) h12_pos τ := by
              congr 1
            rw [hc, hact_mul hg1M_pos hg2_pos h12_pos, hact_sl2 g₂ hg2_pos,
              hact_mul hg1_pos (hDi i₁) hg1M_pos, hact_sl2 g₁ hg1_pos]
          rw [hact_eq, hmL_inv g₁ hg₁]
        rwa [hy_eq]
      -- Contradict simple roots of `L(λ(horoLine t₀), ·)` at any `t₀ ∈ (Z₁ i₁ ∩ Z₂ i₂) \ Bad`!
      obtain ⟨t₀, ⟨_, ht₀_2⟩, ht₀_good⟩ := hnonempty
      set x₀ := mLambda (horoLine t₀)
      let y₀ : ι → ℂ := fun i => mLambda (actM (M i) (hDi i) (horoLine t₀))
      let f₁ : ℂ[X] := F₁.map (Polynomial.evalRingHom x₀)
      let f₂ : ℂ[X] := F₂.map (Polynomial.evalRingHom x₀)
      have hdvd1 : Polynomial.X - Polynomial.C (y₀ i₂) ∣ f₁ :=
        Polynomial.dvd_iff_isRoot.mpr (hF1_i2 (horoLine t₀))
      have hdvd2 : Polynomial.X - Polynomial.C (y₀ i₂) ∣ f₂ :=
        Polynomial.dvd_iff_isRoot.mpr ht₀_2
      obtain ⟨q₁, hq₁⟩ := hdvd1
      obtain ⟨q₂, hq₂⟩ := hdvd2
      have hprod : f₁ * f₂ = Polynomial.C (L.leadingCoeff.eval x₀) *
          ∏ i : ι, (Polynomial.X - Polynomial.C (y₀ i)) := by
        have hs := hL_split (horoLine t₀)
        have hfm : L.map (Polynomial.evalRingHom x₀) = f₁ * f₂ := by
          rw [hfac, Polynomial.map_mul]
        exact hfm.symm.trans hs
      set lin : ℂ[X] := Polynomial.X - Polynomial.C (y₀ i₂)
      set rest : ℂ[X] := ∏ i ∈ Finset.univ.erase i₂, (Polynomial.X - Polynomial.C (y₀ i))
      have herase : (∏ i : ι, (Polynomial.X - Polynomial.C (y₀ i))) = lin * rest :=
        (Finset.mul_prod_erase Finset.univ
          (fun i : ι => Polynomial.X - Polynomial.C (y₀ i)) (Finset.mem_univ i₂)).symm
      have hprod' : (lin * q₁) * (lin * q₂) =
          Polynomial.C (L.leadingCoeff.eval x₀) * (lin * rest) := by
        rw [← hq₁, ← hq₂, ← herase]; exact hprod
      have hlin_ne : lin ≠ 0 := Polynomial.X_sub_C_ne_zero (y₀ i₂)
      have hcancel : lin * (q₁ * q₂) = Polynomial.C (L.leadingCoeff.eval x₀) * rest :=
        mul_left_cancel₀ hlin_ne (by
          calc lin * (lin * (q₁ * q₂)) = (lin * q₁) * (lin * q₂) := by ring
            _ = Polynomial.C (L.leadingCoeff.eval x₀) * (lin * rest) := hprod'
            _ = lin * (Polynomial.C (L.leadingCoeff.eval x₀) * rest) := by ring)
      have hev := congrArg (fun P : ℂ[X] => P.eval (y₀ i₂)) hcancel
      simp only [lin, rest, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
        eval_prod] at hev
      have hrhs_ne : L.leadingCoeff.eval x₀ *
          ∏ i ∈ Finset.univ.erase i₂, (y₀ i₂ - y₀ i) ≠ 0 := by
        refine mul_ne_zero (hL_lc (horoLine t₀)) (Finset.prod_ne_zero_iff.mpr fun i hi => ?_)
        have hne : i ≠ i₂ := (Finset.mem_erase.mp hi).1
        refine sub_ne_zero.mpr fun heq => ht₀_good ?_
        refine Set.mem_iUnion.mpr ⟨(i, i₂), ?_⟩
        simp only [BadPair, if_neg hne]
        exact heq.symm
      exact hrhs_ne hev.symm

end MO478669P3B

noncomputable section

namespace MO478669P4

open Complex UpperHalfPlane Matrix CongruenceSubgroup ModularGroup Filter
open scoped BigOperators Real MatrixGroups Topology

/-! ## Part 4A: Möbius action of `det > 0` integer matrices, hyperbolic axes, and Pell matrices -/

lemma mem_Gamma2_iff' (g : SL(2, ℤ)) :
    g ∈ CongruenceSubgroup.Gamma 2 ↔ g.1 0 0 % 2 = 1 ∧ g.1 0 1 % 2 = 0 ∧ g.1 1 0 % 2 = 0 ∧ g.1 1 1 % 2 = 1 := by
  rw [Gamma_mem]
  have h1 : ∀ n : ℤ, (n : ZMod 2) = 1 ↔ n % 2 = 1 := fun n => by
    rw [show (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) by rfl, ZMod.intCast_eq_intCast_iff']; omega
  have h0 : ∀ n : ℤ, (n : ZMod 2) = 0 ↔ n % 2 = 0 := fun n => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; omega
  simp only [h1, h0]

def IsHyperbolic' (A : SL(2, ℤ)) : Prop := 2 < |A.1 0 0 + A.1 1 1|

def geodesicAxis' (A : SL(2, ℤ)) : Set ℍ :=
  {τ : ℍ | (A.1 1 0 : ℝ) * Complex.normSq (τ : ℂ) +
    ((A.1 1 1 - A.1 0 0 : ℤ) : ℝ) * (τ : ℂ).re - (A.1 0 1 : ℝ) = 0}

def negConj (τ : ℍ) : ℍ := ⟨-starRingEnd ℂ (τ : ℂ), by simpa using τ.2⟩

lemma actMat_denom_ne_zero {M : Matrix (Fin 2) (Fin 2) ℤ} (hD : 0 < M.det) (τ : ℍ) :
    (M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ) ≠ 0 := by
  intro h0
  have him : (M 1 0 : ℝ) * τ.im = 0 := by
    have := congrArg Complex.im h0
    simpa using this
  have h10 : M 1 0 = 0 := by
    have : (M 1 0 : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right τ.2.ne'
    exact_mod_cast this
  have h11 : M 1 1 = 0 := by
    simp only [h10, Int.cast_zero, zero_mul, zero_add] at h0
    exact_mod_cast h0
  have : M.det = 0 := by simp [det_fin_two, h10, h11]
  omega

lemma actMat_im_pos {M : Matrix (Fin 2) (Fin 2) ℤ} (hD : 0 < M.det) (τ : ℍ) :
    0 < (((M 0 0 : ℂ) * (τ : ℂ) + (M 0 1 : ℂ)) /
      ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ))).im := by
  have hden : (M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ) ≠ 0 := actMat_denom_ne_zero hD τ
  have hns : 0 < Complex.normSq ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)) :=
    Complex.normSq_pos.mpr hden
  rw [Complex.div_im]
  have hnum : ((M 0 0 : ℂ) * (τ : ℂ) + (M 0 1 : ℂ)).im *
        ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)).re /
        Complex.normSq ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)) -
      ((M 0 0 : ℂ) * (τ : ℂ) + (M 0 1 : ℂ)).re *
        ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)).im /
        Complex.normSq ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)) =
      (M.det : ℝ) * τ.im / Complex.normSq ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)) := by
    rw [← sub_div]
    congr 1
    simp only [det_fin_two, add_re, add_im, mul_re, mul_im, intCast_re, intCast_im,
      zero_mul, sub_zero, add_zero, Int.cast_sub, Int.cast_mul, coe_im]
    ring
  rw [hnum]
  have hDr : (0 : ℝ) < (M.det : ℝ) := by exact_mod_cast hD
  exact div_pos (mul_pos hDr τ.2) hns

def actMat (M : Matrix (Fin 2) (Fin 2) ℤ) (hD : 0 < M.det) (τ : ℍ) : ℍ :=
  ⟨((M 0 0 : ℂ) * (τ : ℂ) + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)),
   actMat_im_pos hD τ⟩

lemma actMat_mul {M N : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det) (hN : 0 < N.det) (τ : ℍ) :
    actMat (M * N) (by rw [det_mul]; exact mul_pos hM hN) τ =
      actMat M hM (actMat N hN τ) := by
  apply UpperHalfPlane.ext
  have hdN := actMat_denom_ne_zero hN τ
  have hdM := actMat_denom_ne_zero hM (actMat N hN τ)
  have hdMN := actMat_denom_ne_zero (by rw [det_mul]; exact mul_pos hM hN) τ
  simp only [actMat, coe_mk, mul_apply, Fin.sum_univ_two, Int.cast_add, Int.cast_mul] at hdM hdMN ⊢
  field_simp
  ring

lemma actMat_sl2 (g : SL(2, ℤ)) (τ : ℍ) :
    actMat g.1 (by rw [g.2]; exact zero_lt_one) τ = g • τ := by
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp [actMat]

def conjSL2 (g : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![g.1 0 0, -g.1 0 1; -g.1 1 0, g.1 1 1], by
    have h : g.1.det = 1 := g.2
    rw [det_fin_two] at h
    simp only [det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    linarith⟩

lemma conjSL2_mem_Gamma2 {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma 2) : conjSL2 g ∈ CongruenceSubgroup.Gamma 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := (mem_Gamma2_iff' g).mp hg
  refine (mem_Gamma2_iff' _).mpr ⟨h00, ?_, ?_, h11⟩
  · change (-g.1 0 1) % 2 = 0; omega
  · change (-g.1 1 0) % 2 = 0; omega

lemma negConj_smul (g : SL(2, ℤ)) (τ : ℍ) :
    negConj (g • τ) = conjSL2 g • negConj τ := by
  rw [← actMat_sl2 g τ, ← actMat_sl2 (conjSL2 g) (negConj τ)]
  apply UpperHalfPlane.ext
  simp only [negConj, actMat, conjSL2, coe_mk, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one, Int.cast_neg, map_div₀, map_add, map_mul, map_intCast]
  rw [← neg_div]
  congr 1 <;> ring

lemma actMat_eq_negConj_iff {M : Matrix (Fin 2) (Fin 2) ℤ} (hD : 0 < M.det) (τ : ℍ) :
    actMat M hD τ = negConj τ ↔
      M 0 0 = M 1 1 ∧
      (M 1 0 : ℝ) * Complex.normSq (τ : ℂ) +
        (2 : ℝ) * (M 0 0 : ℝ) * (τ : ℂ).re + (M 0 1 : ℝ) = 0 := by
  have hden := actMat_denom_ne_zero hD τ
  rw [UpperHalfPlane.ext_iff]
  simp only [actMat, negConj, coe_mk, div_eq_iff hden]
  have hmul : -starRingEnd ℂ (τ : ℂ) * ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ)) =
      -((M 1 0 : ℂ) * (Complex.normSq (τ : ℂ) : ℂ)) - (M 1 1 : ℂ) * starRingEnd ℂ (τ : ℂ) := by
    have hns : starRingEnd ℂ (τ : ℂ) * (τ : ℂ) = (Complex.normSq (τ : ℂ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    calc -starRingEnd ℂ (τ : ℂ) * ((M 1 0 : ℂ) * (τ : ℂ) + (M 1 1 : ℂ))
        = -((M 1 0 : ℂ) * (starRingEnd ℂ (τ : ℂ) * (τ : ℂ))) -
            (M 1 1 : ℂ) * starRingEnd ℂ (τ : ℂ) := by ring
      _ = _ := by rw [hns]
  rw [hmul, Complex.ext_iff]
  simp only [add_re, add_im, sub_re, sub_im, neg_re, neg_im, mul_re, mul_im, intCast_re,
    intCast_im, ofReal_re, ofReal_im, conj_re, conj_im, zero_mul, mul_zero, sub_zero, add_zero,
    neg_zero, mul_neg, sub_neg_eq_add, coe_im]
  constructor
  · rintro ⟨hre, him⟩
    have him' : (M 0 0 : ℝ) * τ.im = (M 1 1 : ℝ) * τ.im := by simpa using him
    have hp : (M 0 0 : ℝ) = (M 1 1 : ℝ) := mul_right_cancel₀ τ.2.ne' him'
    have hpz : M 0 0 = M 1 1 := by exact_mod_cast hp
    refine ⟨hpz, ?_⟩
    rw [hp] at hre ⊢
    linarith
  · rintro ⟨hpz, hre⟩
    have hp : (M 0 0 : ℝ) = (M 1 1 : ℝ) := by exact_mod_cast hpz
    exact ⟨by rw [← hp]; linarith, by rw [hp, zero_add]⟩

lemma twisted_conj_actMat {M : Matrix (Fin 2) (Fin 2) ℤ} (hD : 0 < M.det)
    (g : SL(2, ℤ)) (τ : ℍ) :
    let M' := (conjSL2 g).1 * M * (g⁻¹ : SL(2, ℤ)).1
    have hD' : 0 < M'.det := by
      rw [det_mul, det_mul, (conjSL2 g).2, (g⁻¹ : SL(2, ℤ)).2]; linarith
    actMat M' hD' (g • τ) = negConj (g • τ) ↔ actMat M hD τ = negConj τ := by
  intro M' hD'
  have h1 : actMat M' hD' (g • τ) = conjSL2 g • actMat M hD τ := by
    have hMg : 0 < ((conjSL2 g).1 * M).det := by rw [det_mul, (conjSL2 g).2, one_mul]; exact hD
    have hg1 : 0 < (g⁻¹ : SL(2, ℤ)).1.det := by rw [(g⁻¹ : SL(2, ℤ)).2]; exact zero_lt_one
    have hcg : 0 < (conjSL2 g).1.det := by rw [(conjSL2 g).2]; exact zero_lt_one
    rw [actMat_mul hMg hg1, actMat_sl2 g⁻¹, inv_smul_smul, actMat_mul hcg hD, actMat_sl2]
  rw [h1, negConj_smul]
  exact ⟨fun h => by simpa using congrArg ((conjSL2 g)⁻¹ • ·) h,
    fun h => congrArg (conjSL2 g • ·) h⟩

/-! ## Part 4B: Primitive matrix `B₀` attached to a hyperbolic `A ∈ Γ(2)` -/

def matGcd (M : Matrix (Fin 2) (Fin 2) ℤ) : ℕ :=
  Nat.gcd (Nat.gcd (M 0 0).natAbs (M 0 1).natAbs) (Nat.gcd (M 1 0).natAbs (M 1 1).natAbs)

def IsPrimMat (M : Matrix (Fin 2) (Fin 2) ℤ) : Prop := matGcd M = 1

def Mod2Eq (M N : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  ∀ i j : Fin 2, M i j % 2 = N i j % 2

def primClass (D : ℤ) (M₀ : Matrix (Fin 2) (Fin 2) ℤ) : Set (Matrix (Fin 2) (Fin 2) ℤ) :=
  {M | M.det = D ∧ IsPrimMat M ∧ Mod2Eq M M₀}

lemma hyp_to_primMat (A : SL(2, ℤ)) (hhyp : IsHyperbolic' A) :
    ∃ (D : ℕ) (B₀ : Matrix (Fin 2) (Fin 2) ℤ),
      2 ≤ D ∧
      ¬ IsSquare (D : ℤ) ∧
      ¬ IsSquare (4 * (D : ℤ)) ∧
      B₀ ∈ primClass (D : ℤ) B₀ ∧
      B₀ 0 0 = B₀ 1 1 ∧
      B₀ 1 0 ≠ 0 ∧
      ∀ (hD : 0 < B₀.det),
        geodesicAxis' A = {τ : ℍ | actMat B₀ hD τ = negConj τ} := by
  set a := A.1 0 0
  set b := A.1 0 1
  set c := A.1 1 0
  set d := A.1 1 1
  have hdet : a * d - b * c = 1 := by
    have h : A.1.det = 1 := A.2; rwa [det_fin_two] at h
  have htr : 3 ≤ |a + d| := by
    have : 2 < |a + d| := hhyp; omega
  have htr_sq : 9 ≤ (a + d) ^ 2 := by
    have h1 : (3 : ℤ) ^ 2 ≤ |a + d| ^ 2 := by nlinarith
    rwa [sq_abs] at h1
  set gn : ℕ := Nat.gcd (a - d).natAbs (Nat.gcd (2 * b).natAbs (2 * c).natAbs)
  have hgn_pos : 0 < gn := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have had0 : a - d = 0 := by
      have : (a - d).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left h0
      exact Int.natAbs_eq_zero.mp this
    have hbc0 : Nat.gcd (2 * b).natAbs (2 * c).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right h0
    have hb0 : b = 0 := by
      have : (2 * b).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_left hbc0
      have : 2 * b = 0 := Int.natAbs_eq_zero.mp this; omega
    have hc0 : c = 0 := by
      have : (2 * c).natAbs = 0 := Nat.eq_zero_of_gcd_eq_zero_right hbc0
      have : 2 * c = 0 := Int.natAbs_eq_zero.mp this; omega
    have haeq : d = a := by omega
    rw [haeq, hb0, hc0] at hdet
    have : (a + d) ^ 2 = 4 := by rw [haeq]; nlinarith
    omega
  set g : ℤ := (gn : ℤ)
  have hg_pos : 0 < g := Nat.cast_pos.mpr hgn_pos
  have hdvd1 : g ∣ a - d := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hdvd2 : g ∣ 2 * b :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
  have hdvd3 : g ∣ 2 * c :=
    Int.natCast_dvd.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))
  set α : ℤ := (a - d) / g
  set β : ℤ := (2 * b) / g
  set γ₀ : ℤ := (2 * c) / g
  have hα : a - d = g * α := (Int.mul_ediv_cancel' hdvd1).symm
  have hβ : 2 * b = g * β := (Int.mul_ediv_cancel' hdvd2).symm
  have hγ : 2 * c = g * γ₀ := (Int.mul_ediv_cancel' hdvd3).symm
  let B₀ : Matrix (Fin 2) (Fin 2) ℤ := !![-α, -β; γ₀, -α]
  have hBdet : B₀.det = α ^ 2 + β * γ₀ := by simp [B₀, det_fin_two]; ring
  have hgD : g ^ 2 * B₀.det = (a + d) ^ 2 - 4 := by
    rw [hBdet]
    calc g ^ 2 * (α ^ 2 + β * γ₀)
        = (g * α) ^ 2 + (g * β) * (g * γ₀) := by ring
      _ = (a - d) ^ 2 + (2 * b) * (2 * c) := by rw [← hα, ← hβ, ← hγ]
      _ = (a + d) ^ 2 - 4 * (a * d - b * c) := by ring
      _ = (a + d) ^ 2 - 4 := by rw [hdet]; ring
  have hDpos : 0 < B₀.det := by nlinarith
  have hnsq : ¬ IsSquare B₀.det := by
    rintro ⟨k, hk⟩
    have hdiff : (|a + d| - |g * k|) * (|a + d| + |g * k|) = 4 := by
      have h1 : |a + d| ^ 2 = (a + d) ^ 2 := sq_abs _
      have h2 : |g * k| ^ 2 = g ^ 2 * B₀.det := by rw [sq_abs, hk]; ring
      linear_combination h1 - h2 - hgD
    set u := |a + d| - |g * k|
    set v := |a + d| + |g * k|
    have hv3 : 3 ≤ v := by have := abs_nonneg (g * k); omega
    have hu_pos : 0 < u := by nlinarith
    have hu1 : u = 1 := by nlinarith
    have hv4 : v = 4 := by nlinarith
    have : 2 * |a + d| = 5 := by omega
    omega
  have hD2 : 2 ≤ B₀.det := by
    by_contra hlt
    have h1 : B₀.det = 1 := by omega
    exact hnsq ⟨1, by omega⟩
  have hnsq4 : ¬ IsSquare (4 * B₀.det) := by
    rintro ⟨m, hm⟩
    have hev : m % 2 = 0 := by
      rcases Int.emod_two_eq_zero_or_one m with h0 | h1
      · exact h0
      · have : (m * m) % 2 = 1 := by rw [Int.mul_emod, h1]; norm_num
        omega
    obtain ⟨k, rfl⟩ : ∃ k : ℤ, m = 2 * k := ⟨m / 2, by omega⟩
    exact hnsq ⟨k, by linarith⟩
  have hprim : IsPrimMat B₀ := by
    unfold IsPrimMat
    apply Nat.dvd_one.mp
    set m : ℕ := matGcd B₀
    have hm1 : (m : ℤ) ∣ α := by
      have : m ∣ (-α).natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      exact dvd_neg.mp (Int.natCast_dvd.mpr this)
    have hm2 : (m : ℤ) ∣ β := by
      have : m ∣ (-β).natAbs := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      exact dvd_neg.mp (Int.natCast_dvd.mpr this)
    have hm3 : (m : ℤ) ∣ γ₀ := by
      have : m ∣ γ₀.natAbs := dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
      exact Int.natCast_dvd.mpr this
    have hgm : gn * m ∣ gn := by
      refine Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ ?_)
      · rw [← Int.natCast_dvd, Nat.cast_mul, hα]; exact mul_dvd_mul_left g hm1
      · rw [← Int.natCast_dvd, Nat.cast_mul, hβ]; exact mul_dvd_mul_left g hm2
      · rw [← Int.natCast_dvd, Nat.cast_mul, hγ]; exact mul_dvd_mul_left g hm3
    rcases hgm with ⟨t, ht⟩
    have hmt : m * t = 1 := mul_left_cancel₀ hgn_pos.ne' (by linarith)
    exact ⟨t, hmt.symm⟩
  have hγ0 : γ₀ ≠ 0 := by
    intro h0
    apply hnsq
    exact ⟨α, by rw [hBdet, h0]; ring⟩
  set Dn : ℕ := B₀.det.toNat
  have hDn : (Dn : ℤ) = B₀.det := Int.toNat_of_nonneg hDpos.le
  refine ⟨Dn, B₀, by omega, by rwa [hDn], by rwa [hDn],
    ⟨hDn.symm, hprim, fun _ _ => rfl⟩, rfl, hγ0, fun hD => ?_⟩
  ext τ
  change _ = 0 ↔ actMat B₀ hD τ = negConj τ
  rw [actMat_eq_negConj_iff hD]
  have hB00 : B₀ 0 0 = -α := rfl
  have hB01 : B₀ 0 1 = -β := rfl
  have hB10 : B₀ 1 0 = γ₀ := rfl
  have hB11 : B₀ 1 1 = -α := rfl
  rw [hB00, hB01, hB10, hB11]
  have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have hαr : (a : ℝ) - (d : ℝ) = (g : ℝ) * (α : ℝ) := by exact_mod_cast hα
  have hβr : (2 : ℝ) * (b : ℝ) = (g : ℝ) * (β : ℝ) := by exact_mod_cast hβ
  have hγr : (2 : ℝ) * (c : ℝ) = (g : ℝ) * (γ₀ : ℝ) := by exact_mod_cast hγ
  have hscale : (2 : ℝ) * ((c : ℝ) * Complex.normSq (τ : ℂ) +
        ((d - a : ℤ) : ℝ) * (τ : ℂ).re - (b : ℝ)) =
      (g : ℝ) * ((γ₀ : ℝ) * Complex.normSq (τ : ℂ) +
        (2 : ℝ) * ((-α : ℤ) : ℝ) * (τ : ℂ).re + ((-β : ℤ) : ℝ)) := by
    push_cast
    linear_combination Complex.normSq (τ : ℂ) * hγr - (2 : ℝ) * (τ : ℂ).re * hαr - hβr
  constructor
  · intro h
    refine ⟨rfl, mul_left_cancel₀ hgr ?_⟩
    rw [mul_zero, ← hscale, h, mul_zero]
  · rintro ⟨_, h⟩
    have h2 : (2 : ℝ) * ((c : ℝ) * Complex.normSq (τ : ℂ) +
        ((d - a : ℤ) : ℝ) * (τ : ℂ).re - (b : ℝ)) = 0 := by rw [hscale, h, mul_zero]
    linarith

/-! ## Part 4C: Semicircle parametrization & infinitude of `geodesicProjection` -/

/-- For any `M = [[p, q], [r, p]]` with `D = M.det > 0` and `r ≠ 0`, and any `f : ℍ → ℂ`
that is continuous and has discrete fibers (e.g. nonconstant holomorphic on `ℍ`), the image
`f '' {τ : ℍ | actMat M hD τ = negConj τ}` is infinite. -/
lemma image_axis_infinite {M : Matrix (Fin 2) (Fin 2) ℤ} (hD : 0 < M.det)
    (hp : M 0 0 = M 1 1) (hr : M 1 0 ≠ 0)
    {f : ℍ → ℂ} (hf_cont : Continuous f)
    (hf_isol : ∀ (c : ℂ) (τ₀ : ℍ), ∀ᶠ z in 𝓝[≠] τ₀, f z ≠ c) :
    (f '' {τ : ℍ | actMat M hD τ = negConj τ}).Infinite := by
  -- Note: the hypothesis actually needed is `¬ (∀ᶠ z in 𝓝[≠] τ₀, f z = c)`! Wait: `∃ᶠ z, f z ≠ c`
  -- is equivalent to `¬ (∀ᶠ z in 𝓝[≠] τ₀, f z = c)`! Even cleaner: pass the exact statement
  -- `∀ (c : ℂ) (τ₀ : ℍ), ∀ᶠ z in 𝓝[≠] τ₀, f z ≠ c` (isolated zeros of nonconstant holomorphic `f - c`!).
  set p : ℝ := (M 0 0 : ℝ)
  set q : ℝ := (M 0 1 : ℝ)
  set r : ℝ := (M 1 0 : ℝ)
  set D : ℝ := (M.det : ℝ)
  have hDr : 0 < D := Int.cast_pos.mpr hD
  have hrr : r ≠ 0 := Int.cast_ne_zero.mpr hr
  have har : 0 < |r| := abs_pos.mpr hrr
  have hdet_r : p ^ 2 - q * r = D := by
    have hd : M.det = M 0 0 * M 1 1 - M 0 1 * M 1 0 := det_fin_two M
    rw [← hp] at hd
    have hdr : (M.det : ℝ) = (M 0 0 : ℝ) * (M 0 0 : ℝ) - (M 0 1 : ℝ) * (M 1 0 : ℝ) := by
      exact_mod_cast hd
    simpa [p, q, r, D, sq] using hdr.symm
  set x₀ : ℝ := -p / r
  set R : ℝ := Real.sqrt D / |r|
  have hR_pos : 0 < R := div_pos (Real.sqrt_pos.mpr hDr) har
  have hR_sq : R ^ 2 = D / r ^ 2 := by
    rw [div_pow, Real.sq_sqrt hDr.le, sq_abs]
  let γc : ℝ → ℂ := fun θ =>
    ((x₀ + R * Real.cos θ : ℝ) : ℂ) + ((R * Real.sin θ : ℝ) : ℂ) * Complex.I
  have hγ_im : ∀ θ ∈ Set.Ioo (0 : ℝ) π, 0 < (γc θ).im := fun θ hθ => by
    have him : (γc θ).im = R * Real.sin θ := by
      simp only [γc, add_im, ofReal_im, mul_im, ofReal_re, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, add_zero, zero_add]
    rw [him]
    exact mul_pos hR_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hsub_oo : Set.Icc (π / 4) (3 * π / 4) ⊆ Set.Ioo 0 π := fun θ hθ =>
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  let γ : Set.Icc (π / 4) (3 * π / 4) → ℍ :=
    fun θ => UpperHalfPlane.mk (γc θ.1) (hγ_im θ.1 (hsub_oo θ.2))
  have hγ_cont : Continuous γ := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun θ : Set.Icc (π / 4) (3 * π / 4) => γc θ.1)
    refine Continuous.add ?_ (Continuous.mul ?_ continuous_const)
    · exact continuous_ofReal.comp
        (continuous_const.add
          (continuous_const.mul (Real.continuous_cos.comp continuous_subtype_val)))
    · exact continuous_ofReal.comp
        (continuous_const.mul (Real.continuous_sin.comp continuous_subtype_val))
  have hγ_axis : ∀ θ : Set.Icc (π / 4) (3 * π / 4), actMat M hD (γ θ) = negConj (γ θ) := by
    intro θ
    rw [actMat_eq_negConj_iff hD]
    refine ⟨hp, ?_⟩
    have hre : ((γ θ : ℍ) : ℂ).re = x₀ + R * Real.cos θ.1 := by
      change (γc θ.1).re = _
      simp only [γc, add_re, ofReal_re, mul_re, ofReal_im, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, sub_zero, add_zero]
    have him : ((γ θ : ℍ) : ℂ).im = R * Real.sin θ.1 := by
      change (γc θ.1).im = _
      simp only [γc, add_im, ofReal_im, mul_im, ofReal_re, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, add_zero, zero_add]
    have hns : Complex.normSq ((γ θ : ℍ) : ℂ) = x₀ ^ 2 + 2 * x₀ * R * Real.cos θ.1 + R ^ 2 := by
      rw [Complex.normSq_apply, hre, him]
      have hcs := Real.sin_sq_add_cos_sq θ.1
      linear_combination R ^ 2 * hcs
    rw [hns, hre]
    change r * (x₀ ^ 2 + 2 * x₀ * R * Real.cos θ.1 + R ^ 2) +
      2 * p * (x₀ + R * Real.cos θ.1) + q = 0
    have hlin : r * (2 * x₀) + 2 * p = 0 := by simp only [x₀]; field_simp; ring
    have hconst : r * (x₀ ^ 2 + R ^ 2) + 2 * p * x₀ + q = 0 := by
      rw [hR_sq]; simp only [x₀]; field_simp; linarith [hdet_r]
    linear_combination hconst + R * Real.cos θ.1 * hlin
  set K : Set ℂ := Set.range (f ∘ γ)
  have hK_sub : K ⊆ f '' {τ : ℍ | actMat M hD τ = negConj τ} := by
    rintro _ ⟨θ, rfl⟩
    exact ⟨γ θ, hγ_axis θ, rfl⟩
  have hK_conn : IsPreconnected K := by
    have hIcc : IsPreconnected (Set.univ : Set (Set.Icc (π / 4) (3 * π / 4))) := by
      have : ConnectedSpace (Set.Icc (π / 4) (3 * π / 4)) :=
        Subtype.connectedSpace ⟨⟨π / 4, Set.left_mem_Icc.mpr (by linarith [Real.pi_pos])⟩,
          isPreconnected_Icc⟩
      exact isPreconnected_univ
    change IsPreconnected (Set.range (f ∘ γ))
    rw [← Set.image_univ]
    exact hIcc.image (f ∘ γ) (hf_cont.comp hγ_cont).continuousOn
  let θ₀ : Set.Icc (π / 4) (3 * π / 4) := ⟨π / 2, by constructor <;> linarith [Real.pi_pos]⟩
  by_cases htwo : ∃ z ∈ K, z ≠ f (γ θ₀)
  · obtain ⟨z₂, hz₂, hne⟩ := htwo
    have hz₁ : f (γ θ₀) ∈ K := ⟨θ₀, rfl⟩
    have hd_pos : 0 < dist (f (γ θ₀)) z₂ := dist_pos.mpr hne.symm
    have hconn_d : IsPreconnected ((fun w => dist (f (γ θ₀)) w) '' K) :=
      hK_conn.image _ (continuous_const.dist continuous_id).continuousOn
    have h0_mem : (0 : ℝ) ∈ (fun w => dist (f (γ θ₀)) w) '' K := ⟨f (γ θ₀), hz₁, dist_self _⟩
    have hd_mem : dist (f (γ θ₀)) z₂ ∈ (fun w => dist (f (γ θ₀)) w) '' K := ⟨z₂, hz₂, rfl⟩
    have hIcc_sub : Set.Icc 0 (dist (f (γ θ₀)) z₂) ⊆ (fun w => dist (f (γ θ₀)) w) '' K :=
      hconn_d.Icc_subset h0_mem hd_mem
    have hinf_d : ((fun w => dist (f (γ θ₀)) w) '' K).Infinite :=
      (Set.Icc_infinite hd_pos).mono hIcc_sub
    exact (hinf_d.of_image _).mono hK_sub
  · exfalso
    have hconstK : ∀ θ : Set.Icc (π / 4) (3 * π / 4), f (γ θ) = f (γ θ₀) := fun θ =>
      not_not.mp fun hne => htwo ⟨f (γ θ), ⟨θ, rfl⟩, hne⟩
    have hinj : ∀ θ : Set.Icc (π / 4) (3 * π / 4), θ ≠ θ₀ → γ θ ≠ γ θ₀ := by
      intro θ hne hγeq
      have hre : (γc θ.1).re = (γc θ₀.1).re := congrArg (fun w : ℍ => (w : ℂ).re) hγeq
      simp only [γc, add_re, ofReal_re, mul_re, ofReal_im, Complex.I_re, mul_zero,
        Complex.I_im, mul_one, sub_zero, add_zero] at hre
      have hcos : Real.cos θ.1 = Real.cos θ₀.1 :=
        mul_left_cancel₀ hR_pos.ne' (by linarith)
      have hθeq : θ.1 = θ₀.1 :=
        Real.injOn_cos ⟨by linarith [θ.2.1, Real.pi_pos], by linarith [θ.2.2, Real.pi_pos]⟩
          ⟨by linarith [θ₀.2.1, Real.pi_pos], by linarith [θ₀.2.2, Real.pi_pos]⟩ hcos
      exact hne (Subtype.ext hθeq)
    have hisol := hf_isol (f (γ θ₀)) (γ θ₀)
    rw [eventually_nhdsWithin_iff] at hisol
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hγ_cont.continuousAt.eventually hisol)
    set ε : ℝ := min (δ / 2) (π / 8)
    have hε_pos : 0 < ε := lt_min (half_pos hδ) (by linarith [Real.pi_pos])
    let θ₁ : Set.Icc (π / 4) (3 * π / 4) := ⟨π / 2 + ε,
      ⟨by linarith [Real.pi_pos],
       by have : ε ≤ π / 8 := min_le_right _ _; linarith [Real.pi_pos]⟩⟩
    have hθ_ne : θ₁ ≠ θ₀ := fun h => by
      have : π / 2 + ε = π / 2 := congrArg Subtype.val h
      linarith
    have hdist : dist θ₁ θ₀ < δ := by
      have h1 : dist θ₁ θ₀ = ε := by
        change |π / 2 + ε - π / 2| = ε
        rw [add_sub_cancel_left, abs_of_pos hε_pos]
      rw [h1]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    exact hball hdist (hinj θ₁ hθ_ne) (hconstK θ₁)

/-! ## Part 4D: Pell matrices and finite reduction of symmetric matrices in `primClass D B₀` -/

lemma pell_solution_exists {D : ℕ} (hD : 2 ≤ D) (hnsq4 : ¬ IsSquare (4 * (D : ℤ))) :
    ∃ X Y : ℤ, X ^ 2 - 4 * (D : ℤ) * Y ^ 2 = 1 ∧ Y ≠ 0 ∧ 3 ≤ |X| ∧ X % 2 = 1 := by
  have h4pos : (0 : ℤ) < 4 * (D : ℤ) := by omega
  obtain ⟨X, Y, hXY, hY0⟩ := Pell.exists_of_not_isSquare h4pos hnsq4
  have hY2 : 1 ≤ Y ^ 2 := by
    have : 1 ≤ |Y| := Int.one_le_abs hY0
    have : (1 : ℤ) ^ 2 ≤ |Y| ^ 2 := by nlinarith
    rwa [sq_abs] at this
  have hD2 : (2 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
  have hX2 : 9 ≤ X ^ 2 := by nlinarith
  have hX3 : 3 ≤ |X| := by
    rw [← sq_abs] at hX2
    have := abs_nonneg X
    nlinarith
  have hXodd : X % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one X with h0 | h1
    · have hX20 : X ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, h0]; norm_num
      have h40 : (4 * (D : ℤ) * Y ^ 2) % 2 = 0 := by
        rw [show 4 * (D : ℤ) * Y ^ 2 = 2 * (2 * (D : ℤ) * Y ^ 2) by ring, Int.mul_emod_right]
      have : (X ^ 2 - 4 * (D : ℤ) * Y ^ 2) % 2 = 0 := by omega
      rw [hXY] at this; norm_num at this
    · exact h1
  exact ⟨X, Y, by linarith, hY0, hX3, hXodd⟩

def pellMat (D : ℕ) (X Y : ℤ) (hXY : X ^ 2 - 4 * (D : ℤ) * Y ^ 2 = 1)
    (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = (D : ℤ)) (hp : M 0 0 = M 1 1) : SL(2, ℤ) :=
  ⟨!![X - 2 * Y * M 0 0, -2 * Y * M 0 1; 2 * Y * M 1 0, X + 2 * Y * M 0 0], by
    have hd : M 0 0 ^ 2 - M 0 1 * M 1 0 = (D : ℤ) := by
      rw [det_fin_two, ← hp] at hdet; linarith
    simp only [det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    linear_combination hXY - 4 * Y ^ 2 * hd⟩

lemma pellMat_mem_Gamma2 (D : ℕ) (X Y : ℤ) (hXY : X ^ 2 - 4 * (D : ℤ) * Y ^ 2 = 1)
    (hXodd : X % 2 = 1) (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = (D : ℤ))
    (hp : M 0 0 = M 1 1) :
    pellMat D X Y hXY M hdet hp ∈ CongruenceSubgroup.Gamma 2 := by
  refine (mem_Gamma2_iff' _).mpr ?_
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (X - 2 * Y * M 0 0) % 2 = 1
    rw [show X - 2 * Y * M 0 0 = X - 2 * (Y * M 0 0) by ring]; omega
  · change (-2 * Y * M 0 1) % 2 = 0
    rw [show -2 * Y * M 0 1 = 2 * (-Y * M 0 1) by ring]; exact Int.mul_emod_right _ _
  · change (2 * Y * M 1 0) % 2 = 0
    rw [show 2 * Y * M 1 0 = 2 * (Y * M 1 0) by ring]; exact Int.mul_emod_right _ _
  · change (X + 2 * Y * M 0 0) % 2 = 1
    rw [show X + 2 * Y * M 0 0 = X + 2 * (Y * M 0 0) by ring]; omega

lemma pellMat_isHyperbolic (D : ℕ) (X Y : ℤ) (hXY : X ^ 2 - 4 * (D : ℤ) * Y ^ 2 = 1)
    (hX3 : 3 ≤ |X|) (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = (D : ℤ))
    (hp : M 0 0 = M 1 1) :
    IsHyperbolic' (pellMat D X Y hXY M hdet hp) := by
  unfold IsHyperbolic'
  have htr : (X - 2 * Y * M 0 0) + (X + 2 * Y * M 0 0) = 2 * X := by ring
  change 2 < |(X - 2 * Y * M 0 0) + (X + 2 * Y * M 0 0)|
  rw [htr, abs_mul]
  have h2 : |(2 : ℤ)| = 2 := rfl
  rw [h2]; omega

lemma pellMat_axis (D : ℕ) (X Y : ℤ) (hXY : X ^ 2 - 4 * (D : ℤ) * Y ^ 2 = 1)
    (hY0 : Y ≠ 0) (M : Matrix (Fin 2) (Fin 2) ℤ) (hdet : M.det = (D : ℤ))
    (hp : M 0 0 = M 1 1) (hDpos : 0 < M.det) :
    geodesicAxis' (pellMat D X Y hXY M hdet hp) =
      {τ : ℍ | actMat M hDpos τ = negConj τ} := by
  ext τ
  have hYr : (2 : ℝ) * (Y : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hY0)
  have heq : (((2 * Y * M 1 0 : ℤ) : ℝ) * Complex.normSq (τ : ℂ) +
      (((X + 2 * Y * M 0 0) - (X - 2 * Y * M 0 0) : ℤ) : ℝ) * (τ : ℂ).re -
      ((-2 * Y * M 0 1 : ℤ) : ℝ)) =
      ((2 : ℝ) * (Y : ℝ)) * ((M 1 0 : ℝ) * Complex.normSq (τ : ℂ) +
        (2 : ℝ) * (M 0 0 : ℝ) * (τ : ℂ).re + (M 0 1 : ℝ)) := by
    push_cast; ring
  change (((2 * Y * M 1 0 : ℤ) : ℝ) * Complex.normSq (τ : ℂ) +
      (((X + 2 * Y * M 0 0) - (X - 2 * Y * M 0 0) : ℤ) : ℝ) * (τ : ℂ).re -
      ((-2 * Y * M 0 1 : ℤ) : ℝ)) = 0 ↔ actMat M hDpos τ = negConj τ
  rw [actMat_eq_negConj_iff hDpos, heq, mul_eq_zero]
  exact ⟨fun h => ⟨hp, h.resolve_left hYr⟩, fun h => Or.inr h.2⟩

/-- Explicit entry bound `5 * D²` for a symmetric matrix `M''` of non-square det `D ≥ 2` whose
axis meets the standard fundamental domain `ℱ`, and `20 * D²` after conjugating by an `S₃` matrix
with entries in `{-1, 0, 1}`. -/
lemma sym_fd_entry_bound {D : ℕ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare (D : ℤ))
    {N : Matrix (Fin 2) (Fin 2) ℤ} (hdet : N.det = (D : ℤ)) (hDpos : 0 < N.det)
    {z : ℍ} (hz : z ∈ ModularGroup.fd) (haxis : actMat N hDpos z = negConj z) :
    ∀ i j : Fin 2, |N i j| ≤ 5 * (D : ℤ) ^ 2 := by
  obtain ⟨hp, heq⟩ := (actMat_eq_negConj_iff hDpos z).mp haxis
  set p := N 0 0
  set q := N 0 1
  set r := N 1 0
  have hdet_eq : p ^ 2 - q * r = (D : ℤ) := by
    rw [det_fin_two, ← hp] at hdet; linarith
  have hr0 : r ≠ 0 := fun h0 => hnsq ⟨p, by rw [h0] at hdet_eq; linarith⟩
  have hD2 : (2 : ℤ) ≤ (D : ℤ) := by exact_mod_cast hD
  have hDr : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  obtain ⟨hnorm, hx_half⟩ := hz
  have hy2 : (3 / 4 : ℝ) ≤ z.im ^ 2 := by
    have hns : (1 : ℝ) ≤ (z : ℂ).re ^ 2 + z.im ^ 2 := by
      simpa [Complex.normSq_apply, sq] using hnorm
    have hx_half' : |(z : ℂ).re| ≤ 1 / 2 := hx_half
    have hx2 : (z : ℂ).re ^ 2 ≤ 1 / 4 := by
      have : |(z : ℂ).re| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        nlinarith [abs_nonneg (z : ℂ).re, hx_half']
      rw [sq_abs] at this; linarith
    linarith
  have hsq_id : ((r : ℝ) * (z : ℂ).re + (p : ℝ)) ^ 2 + ((r : ℝ) * z.im) ^ 2 = (D : ℝ) := by
    have hd_r : (p : ℝ) ^ 2 - (q : ℝ) * (r : ℝ) = (D : ℝ) := by exact_mod_cast hdet_eq
    have hns : Complex.normSq (z : ℂ) = (z : ℂ).re ^ 2 + z.im ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [hns] at heq
    linear_combination (r : ℝ) * heq + hd_r
  have hr_sq : (r : ℝ) ^ 2 ≤ 2 * (D : ℝ) := by
    have h1 : (r : ℝ) ^ 2 * (3 / 4) ≤ (r : ℝ) ^ 2 * z.im ^ 2 :=
      mul_le_mul_of_nonneg_left hy2 (sq_nonneg _)
    have h2 : (r : ℝ) ^ 2 * z.im ^ 2 ≤ (D : ℝ) := by
      have := sq_nonneg ((r : ℝ) * (z : ℂ).re + (p : ℝ)); nlinarith
    linarith
  have hr_bound : |r| ≤ 2 * (D : ℤ) := by
    have h1 : r ^ 2 ≤ 2 * (D : ℤ) := by exact_mod_cast hr_sq
    have h2 : |r| ^ 2 ≤ (2 * (D : ℤ)) ^ 2 := by rw [sq_abs]; nlinarith
    have := abs_nonneg r; nlinarith
  have hp_bound : |p| ≤ 2 * (D : ℤ) := by
    have h1 : ((r : ℝ) * (z : ℂ).re + (p : ℝ)) ^ 2 ≤ (D : ℝ) := by
      have := sq_nonneg ((r : ℝ) * z.im); linarith
    have h2 : |(r : ℝ) * (z : ℂ).re + (p : ℝ)| ≤ (D : ℝ) := by
      have : |(r : ℝ) * (z : ℂ).re + (p : ℝ)| ^ 2 ≤ (D : ℝ) ^ 2 := by
        rw [sq_abs]; nlinarith
      have := abs_nonneg ((r : ℝ) * (z : ℂ).re + (p : ℝ)); nlinarith
    have h3 : |(r : ℝ) * (z : ℂ).re| ≤ (D : ℝ) := by
      rw [abs_mul]
      have hr_abs : |(r : ℝ)| ≤ 2 * (D : ℝ) := by exact_mod_cast hr_bound
      have hx_half' : |(z : ℂ).re| ≤ 1 / 2 := hx_half
      nlinarith [abs_nonneg (r : ℝ), abs_nonneg (z : ℂ).re, hx_half']
    have h4 : |(p : ℝ)| ≤ 2 * (D : ℝ) := by
      have htri : |(p : ℝ)| ≤ |(r : ℝ) * (z : ℂ).re + (p : ℝ)| + |(r : ℝ) * (z : ℂ).re| := by
        have hsub : (p : ℝ) = ((r : ℝ) * (z : ℂ).re + (p : ℝ)) - (r : ℝ) * (z : ℂ).re := by ring
        conv_lhs => rw [hsub]
        exact abs_sub _ _
      linarith
    exact_mod_cast h4
  have hq_bound : |q| ≤ 5 * (D : ℤ) ^ 2 := by
    have hr1 : 1 ≤ |r| := Int.one_le_abs hr0
    have hqr : |q| ≤ |q * r| := by
      rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg q) hr1
    have hqr_eq : q * r = p ^ 2 - (D : ℤ) := by linarith
    have hp2 : p ^ 2 ≤ 4 * (D : ℤ) ^ 2 := by
      have : |p| ^ 2 ≤ (2 * (D : ℤ)) ^ 2 := by nlinarith [abs_nonneg p]
      rw [sq_abs] at this; linarith
    have hqr_le : |p ^ 2 - (D : ℤ)| ≤ 5 * (D : ℤ) ^ 2 := by
      rw [abs_le]; exact ⟨by nlinarith [sq_nonneg p], by nlinarith⟩
    rw [hqr_eq] at hqr
    exact le_trans hqr hqr_le
  have h5 : 2 * (D : ℤ) ≤ 5 * (D : ℤ) ^ 2 := by nlinarith
  intro i j
  fin_cases i <;> fin_cases j
  · exact le_trans hp_bound h5
  · exact hq_bound
  · exact le_trans hr_bound h5
  · change |N 1 1| ≤ _; rw [← hp]; exact le_trans hp_bound h5

lemma mul_pm1_entry_bound {B : ℤ} (hB : 0 ≤ B) {L N R : Matrix (Fin 2) (Fin 2) ℤ}
    (hL : ∀ i j, |L i j| ≤ 1) (hN : ∀ i j, |N i j| ≤ B) (hR : ∀ i j, |R i j| ≤ 1) :
    ∀ i j : Fin 2, |(L * N * R) i j| ≤ 4 * B := by
  have hstep : ∀ {C : ℤ}, 0 ≤ C → ∀ {X Y : Matrix (Fin 2) (Fin 2) ℤ},
      (∀ i j, |X i j| ≤ 1) → (∀ i j, |Y i j| ≤ C) → ∀ i j, |(X * Y) i j| ≤ 2 * C := by
    intro C hC X Y hX hY i j
    simp only [mul_apply, Fin.sum_univ_two]
    refine le_trans (abs_add_le _ _) ?_
    have t0 : |X i 0 * Y 0 j| ≤ C := by
      rw [abs_mul]; nlinarith [hX i 0, hY 0 j, abs_nonneg (X i 0), abs_nonneg (Y 0 j)]
    have t1 : |X i 1 * Y 1 j| ≤ C := by
      rw [abs_mul]; nlinarith [hX i 1, hY 1 j, abs_nonneg (X i 1), abs_nonneg (Y 1 j)]
    linarith
  have hLN : ∀ i j, |(L * N) i j| ≤ 2 * B := hstep hB hL hN
  set LN := L * N
  intro i j
  simp only [mul_apply, Fin.sum_univ_two]
  refine le_trans (abs_add_le _ _) ?_
  have t0 : |LN i 0 * R 0 j| ≤ 2 * B := by
    rw [abs_mul]; nlinarith [hLN i 0, hR 0 j, abs_nonneg (LN i 0), abs_nonneg (R 0 j)]
  have t1 : |LN i 1 * R 1 j| ≤ 2 * B := by
    rw [abs_mul]; nlinarith [hLN i 1, hR 1 j, abs_nonneg (LN i 1), abs_nonneg (R 1 j)]
  linarith

/-- Apex point `(-p/r) + i (√D / |r|) ∈ ℍ` lying on the axis `actMat M τ₀ = negConj τ₀`. -/
lemma exists_point_on_sym_axis {D : ℕ} (hD : 2 ≤ D) (hnsq : ¬ IsSquare (D : ℤ))
    {M : Matrix (Fin 2) (Fin 2) ℤ} (hdet : M.det = (D : ℤ)) (hDpos : 0 < M.det)
    (hp : M 0 0 = M 1 1) :
    ∃ τ₀ : ℍ, actMat M hDpos τ₀ = negConj τ₀ := by
  have hdet_eq : M 0 0 ^ 2 - M 0 1 * M 1 0 = (D : ℤ) := by
    rw [det_fin_two, ← hp] at hdet; linarith
  have hr0 : M 1 0 ≠ 0 := fun h0 => hnsq ⟨M 0 0, by rw [h0] at hdet_eq; linarith⟩
  have hDr : (0 : ℝ) < (D : ℝ) := by positivity
  have hrr : (M 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hr0
  have him : 0 < Real.sqrt (D : ℝ) / |(M 1 0 : ℝ)| :=
    div_pos (Real.sqrt_pos.mpr hDr) (abs_pos.mpr hrr)
  let τ₀ : ℍ := ⟨((-(M 0 0 : ℝ) / (M 1 0 : ℝ) : ℝ) : ℂ) +
    ((Real.sqrt (D : ℝ) / |(M 1 0 : ℝ)| : ℝ) : ℂ) * Complex.I, by simpa using him⟩
  refine ⟨τ₀, (actMat_eq_negConj_iff hDpos τ₀).mpr ⟨hp, ?_⟩⟩
  have hre : (τ₀ : ℂ).re = -(M 0 0 : ℝ) / (M 1 0 : ℝ) := by simp [τ₀]
  have him' : (τ₀ : ℂ).im = Real.sqrt (D : ℝ) / |(M 1 0 : ℝ)| := by simp [τ₀]
  rw [Complex.normSq_apply, hre, him', ← sq, ← sq, div_pow, div_pow,
    Real.sq_sqrt hDr.le, sq_abs]
  have hd_r : (M 0 0 : ℝ) ^ 2 - (M 0 1 : ℝ) * (M 1 0 : ℝ) = (D : ℝ) := by exact_mod_cast hdet_eq
  field_simp
  linarith

end MO478669P4

/-! ## Capstone: Level-2 modular polynomials over `ℚ` and main theorem -/

namespace MO478669Main

open Complex UpperHalfPlane Filter Polynomial
open scoped BigOperators Real Topology Manifold MatrixGroups

lemma mLambda_mdiff : MDiff MO478669P1.mLambda :=
  (MO478669P1.th2_mdiff.pow 4).div (MO478669P1.th3_mdiff.pow 4)
    (fun τ => pow_ne_zero 4 (MO478669P1.th3_ne_zero τ))

lemma mLambda_asy :
    Tendsto (fun τ : ℍ => MO478669P1.mLambda τ / MO478669P1B.qHalf' τ) atImInfty (𝓝 16) := by
  have h3 : Tendsto (fun τ : ℍ => MO478669P1.th3 τ ^ 4) atImInfty (𝓝 1) := by
    simpa using MO478669P1.tendsto_th3.pow 4
  have h := MO478669P1.tendsto_th2_pow4_div_qHalf.div h3 one_ne_zero
  rw [div_one] at h
  exact h.congr fun τ => div_right_comm (MO478669P1.th2 τ ^ 4)
    (MO478669P1.qHalf τ) (MO478669P1.th3 τ ^ 4)

lemma mLambda_tendsto_zero : Tendsto MO478669P1.mLambda atImInfty (𝓝 0) := by
  have h := mLambda_asy.mul MO478669P1.tendsto_qHalf_atImInfty
  rw [mul_zero] at h
  exact h.congr fun τ => div_mul_cancel₀ _ (Complex.exp_ne_zero _)

lemma gamma2_ind_p1b {P : SL(2, ℤ) → Prop}
    (_ : (∀ g, g ∈ CongruenceSubgroup.Gamma 2 → P g) ∨ True)
    (h1 : P 1)
    (hm1 : P ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩)
    (hT2 : P (ModularGroup.T ^ 2))
    (hTm2 : P (ModularGroup.T ^ (-2 : ℤ)))
    (hSm2 : P (ModularGroup.S * ModularGroup.T ^ (-2 : ℤ) * (ModularGroup.S)⁻¹))
    (hS2 : P (ModularGroup.S * ModularGroup.T ^ 2 * (ModularGroup.S)⁻¹))
    (hmul : ∀ a b, P a → P b → P (a * b)) :
    ∀ g ∈ CongruenceSubgroup.Gamma 2, P g := by
  have hzpow : ∀ {x : SL(2, ℤ)}, P x → P x⁻¹ → ∀ k : ℤ, P (x ^ k) := by
    intro x hx hxi k
    induction k using Int.induction_on with
    | zero => simpa using h1
    | succ n ih => rw [zpow_add_one]; exact hmul _ _ ih hx
    | pred n ih => rw [zpow_sub_one]; exact hmul _ _ ih hxi
  have hT2z : P (ModularGroup.T ^ (2 : ℤ)) := hT2
  have hT2i : (ModularGroup.T ^ (2 : ℤ))⁻¹ = ModularGroup.T ^ (-2 : ℤ) := by group
  have hU_pow : ∀ k : ℤ, P (MO478669P2.sl2Upper (2 * k)) := fun k => by
    rw [MO478669P2.sl2Upper_eq_T_zpow, zpow_mul]
    exact hzpow hT2z (hT2i ▸ hTm2) k
  let cL : SL(2, ℤ) := ModularGroup.S * ModularGroup.T ^ (-2 : ℤ) * (ModularGroup.S)⁻¹
  have hcLi : cL⁻¹ = ModularGroup.S * ModularGroup.T ^ 2 * (ModularGroup.S)⁻¹ := by
    dsimp only [cL]; group
  have hcL_pow : ∀ k : ℤ,
      ModularGroup.S * ModularGroup.T ^ (-(2 * k)) * (ModularGroup.S)⁻¹ = cL ^ k := fun k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [zpow_add_one, ← ih]; dsimp only [cL]
      have he : -(2 * ((n : ℤ) + 1)) = -(2 * (n : ℤ)) + (-2 : ℤ) := by ring
      rw [he, zpow_add]; group
    | pred n ih =>
      rw [zpow_sub_one, ← ih]; dsimp only [cL]
      have he : -(2 * (-(n : ℤ) - 1)) = -(2 * -(n : ℤ)) - (-2 : ℤ) := by ring
      rw [he, zpow_sub]; group
  have hL_pow : ∀ k : ℤ, P (MO478669P2.sl2Lower (2 * k)) := fun k => by
    rw [MO478669P2.sl2Lower_eq_conj, hcL_pow]
    exact hzpow hSm2 (hcLi ▸ hS2) k
  let m1 : SL(2, ℤ) := ⟨!![-1, 0; 0, -1], by simp [Matrix.det_fin_two]⟩
  refine MO478669P2.Gamma2_induction h1 (fun g _ hg => ?_)
    (fun k g _ hg => hmul _ _ (hU_pow k) hg)
    (fun k g _ hg => hmul _ _ (hL_pow k) hg)
  have hneg : -g = m1 * g := by
    ext i j
    change -g.1 i j = (m1.1 * g.1) i j
    fin_cases i <;> fin_cases j <;> simp [m1, Matrix.mul_apply]
  rw [hneg]; exact hmul _ _ hm1 hg

lemma mLambda_gamma2' {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma 2) (τ : ℍ) :
    MO478669P1.mLambda (g • τ) = MO478669P1.mLambda τ :=
  MO478669P1B.mLambda_gamma2 MO478669P1.mLambda MO478669P1.mLambda_ne_one
    MO478669P1.mLambda_S MO478669P1.mLambda_T gamma2_ind_p1b hg τ

lemma mLambda_cuspRep' (c : Fin 3) (τ : ℍ) :
    MO478669P1.mLambda (MO478669P2.cuspRep c • τ) =
      match c with
      | 0 => MO478669P1.mLambda τ
      | 1 => 1 - MO478669P1.mLambda τ
      | 2 => 1 / MO478669P1.mLambda τ :=
  MO478669P1B.mLambda_cuspRep MO478669P1.mLambda MO478669P1.mLambda_ne_zero
    MO478669P1.mLambda_ne_one MO478669P1.mLambda_S MO478669P1.mLambda_T c τ

lemma mLambda_eq_iff' (τ₁ τ₂ : ℍ) :
    MO478669P1.mLambda τ₁ = MO478669P1.mLambda τ₂ ↔
      ∃ g ∈ CongruenceSubgroup.Gamma 2, g • τ₁ = τ₂ :=
  MO478669P1B.mLambda_eq_iff MO478669P1.mLambda MO478669P1.mLambda_ne_zero
    MO478669P1.mLambda_ne_one MO478669P1.mLambda_S MO478669P1.mLambda_T
    MO478669P1.jRat_mLambda MO478669P1.jInv_surjective gamma2_ind_p1b
    MO478669P2.s3Rep_decomp

lemma mLambda_isolated (c : ℂ) (τ₀ : ℍ) :
    ∀ᶠ z in 𝓝[≠] τ₀, MO478669P1.mLambda z ≠ c := by
  obtain ⟨τ₁, h₁⟩ := MO478669P1.mLambda_surjective (w := 2) (by norm_num) (by norm_num)
  obtain ⟨τ₂, h₂⟩ := MO478669P1.mLambda_surjective (w := 3) (by norm_num) (by norm_num)
  exact MO478669P1B.uhp_isolated_fiber mLambda_mdiff
    ⟨τ₁, τ₂, by rw [h₁, h₂]; norm_num⟩ c τ₀

lemma mLambda_hauptmodul {f : ℍ → ℂ} (hf : MDiff f)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma 2, ∀ τ : ℍ, f (γ • τ) = f τ)
    (hpoles : ∀ c : Fin 3, ∃ M : ℕ,
      IsBoundedAtImInfty (fun τ => MO478669P1.qHalf τ ^ M * f (MO478669P2.cuspRep c • τ))) :
    ∃ (a b : ℕ) (A : ℂ[X]),
      ∀ τ : ℍ, MO478669P1.mLambda τ ^ a * (1 - MO478669P1.mLambda τ) ^ b * f τ =
        A.eval (MO478669P1.mLambda τ) :=
  MO478669P1B.gamma2_hauptmodul_poly MO478669P1.mLambda mLambda_mdiff
    MO478669P1.mLambda_ne_zero MO478669P1.mLambda_ne_one MO478669P1.mLambda_S
    MO478669P1.mLambda_T gamma2_ind_p1b MO478669P2.s3Rep_decomp_left
    MO478669P2.s3Rep_inv_mul_mem_Gamma2 mLambda_asy MO478669P2.cuspRep_T_decomp
    hf hinv hpoles

lemma mLambda_comp_actMat_mdiff (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : 0 < M.det) :
    MDiff (fun τ : ℍ => MO478669P1.mLambda (MO478669P4.actMat M hM τ)) := by
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmL_diff : DifferentiableOn ℂ (MO478669P1.mLambda ∘ ofComplex) {w : ℂ | 0 < w.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp mLambda_mdiff
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  let τ : ℍ := ⟨z, hz⟩
  let g : ℂ → ℂ := fun w =>
    ((M 0 0 : ℂ) * w + (M 0 1 : ℂ)) / ((M 1 0 : ℂ) * w + (M 1 1 : ℂ))
  have hg_diff : DifferentiableAt ℂ g z :=
    (((differentiableAt_id.const_mul _).add (differentiableAt_const _)).div
      ((differentiableAt_id.const_mul _).add (differentiableAt_const _))
      (MO478669P4.actMat_denom_ne_zero hM τ))
  have hgz : 0 < (g z).im := MO478669P4.actMat_im_pos hM τ
  have hfm : DifferentiableAt ℂ (MO478669P1.mLambda ∘ ofComplex) (g z) :=
    hmL_diff.differentiableAt (hopen.mem_nhds hgz)
  refine ((hfm.comp z hg_diff).congr_of_eventuallyEq
    (Filter.mem_of_superset (hopen.mem_nhds hz) fun w hw => ?_)).differentiableWithinAt
  have hgw : 0 < (g w).im := MO478669P4.actMat_im_pos hM ⟨w, hw⟩
  change MO478669P1.mLambda (MO478669P4.actMat M hM (ofComplex w)) =
    MO478669P1.mLambda (ofComplex (g w))
  rw [ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hgw]
  rfl

lemma mdiff_finset_prod {α : Type*} (s : Finset α) {f : α → ℍ → ℂ}
    (hf : ∀ a ∈ s, MDiff (f a)) : MDiff (fun τ : ℍ => ∏ a ∈ s, f a τ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mdifferentiable_const : MDiff (fun _ : ℍ => (1 : ℂ)))
  | @insert a s has ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have h12 : MDiff (fun τ : ℍ => f a τ * ∏ b ∈ s, f b τ) := h1.mul h2
    simpa only [Finset.prod_insert has] using h12

lemma mdiff_finset_sum {α : Type*} (s : Finset α) {f : α → ℍ → ℂ}
    (hf : ∀ a ∈ s, MDiff (f a)) : MDiff (fun τ : ℍ => ∑ a ∈ s, f a τ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (mdifferentiable_const : MDiff (fun _ : ℍ => (0 : ℂ)))
  | @insert a s has ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    have h12 : MDiff (fun τ : ℍ => f a τ + ∑ b ∈ s, f b τ) := h1.add h2
    simpa only [Finset.sum_insert has] using h12

lemma bdd_finset_prod {α : Type*} (s : Finset α) {f : α → ℍ → ℂ}
    (hf : ∀ a ∈ s, IsBoundedAtImInfty (f a)) :
    IsBoundedAtImInfty (fun τ : ℍ => ∏ a ∈ s, f a τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (MO478669P1B.bdd_of_tendsto tendsto_const_nhds :
      IsBoundedAtImInfty (fun _ : ℍ => (1 : ℂ)))
  | @insert a s has ih =>
    have h := MO478669P1B.bdd_mul (hf a (Finset.mem_insert_self a s))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    simpa [Finset.prod_insert has] using h

lemma bdd_finset_sum {α : Type*} (s : Finset α) {f : α → ℍ → ℂ}
    (hf : ∀ a ∈ s, IsBoundedAtImInfty (f a)) :
    IsBoundedAtImInfty (fun τ : ℍ => ∑ a ∈ s, f a τ) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (MO478669P1B.bdd_of_tendsto tendsto_const_nhds :
      IsBoundedAtImInfty (fun _ : ℍ => (0 : ℂ)))
  | @insert a s has ih =>
    rw [UpperHalfPlane.isBoundedAtImInfty_iff]
    obtain ⟨M₁, A₁, h₁⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp
      (hf a (Finset.mem_insert_self a s))
    obtain ⟨M₂, A₂, h₂⟩ := UpperHalfPlane.isBoundedAtImInfty_iff.mp
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))
    refine ⟨M₁ + M₂, max A₁ A₂, fun τ hτ => ?_⟩
    rw [Finset.sum_insert has]
    exact (norm_add_le _ _).trans
      (add_le_add (h₁ τ ((le_max_left _ _).trans hτ)) (h₂ τ ((le_max_right _ _).trans hτ)))

lemma upper_actMat_bdd {D : ℕ} (hD : 2 ≤ D) (M : Matrix (Fin 2) (Fin 2) ℤ)
    (hdet : M.det = (D : ℤ)) (hM : 0 < M.det) (c : Fin 3) :
    IsBoundedAtImInfty (fun τ : ℍ =>
      MO478669P1.qHalf τ ^ D *
        MO478669P1.mLambda (MO478669P4.actMat M hM (MO478669P2.cuspRep c • τ))) := by
  let N : Matrix (Fin 2) (Fin 2) ℤ := M * (MO478669P2.cuspRep c).1
  have hNdet : N.det = (D : ℤ) := by
    simp only [N, Matrix.det_mul, hdet, (MO478669P2.cuspRep c).2, mul_one]
  have hNpos : 0 < N.det := by rw [hNdet]; exact_mod_cast (by omega : 0 < D)
  obtain ⟨h₀, p, s, u, hp, hs, hN⟩ := MO478669P2.hermite_upper hNpos
  have hps : p * s = D := by
    have hd := congrArg Matrix.det hN
    rw [hNdet, Matrix.det_mul, h₀.2, one_mul, Matrix.det_fin_two] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero] at hd
    exact_mod_cast hd.symm
  have hp_le : p ≤ D := hps ▸ Nat.le_mul_of_pos_right p hs
  obtain ⟨c', e, g₀, hg₀, hh₀⟩ := MO478669P2.cuspRep_T_decomp h₀
  let u' : ℤ := u + (e.val : ℤ) * (s : ℤ)
  let U : Matrix (Fin 2) (Fin 2) ℤ := !![(p : ℤ), u'; 0, (s : ℤ)]
  have hUdet : U.det = (D : ℤ) := by
    simp only [U, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero]
    exact_mod_cast hps
  have hUpos : 0 < U.det := by rw [hUdet]; exact_mod_cast (by omega : 0 < D)
  have hTU : (ModularGroup.T ^ (e.val : ℕ)).1 * !![(p : ℤ), u; 0, (s : ℤ)] = U := by
    fin_cases e
    · simp [U, u']
    · dsimp only; rw [pow_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [ModularGroup.T, U, u', add_comm]
  have hN_eq : N = g₀.1 * ((MO478669P2.cuspRep c').1 * U) := by
    rw [hN, hh₀, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, hTU]
  have hpsi_eq : ∀ τ : ℍ,
      MO478669P1.mLambda (MO478669P4.actMat M hM (MO478669P2.cuspRep c • τ)) =
        MO478669P1.mLambda (MO478669P2.cuspRep c' • MO478669P4.actMat U hUpos τ) := fun τ => by
    have hc_pos : 0 < (MO478669P2.cuspRep c).1.det := by
      rw [(MO478669P2.cuspRep c).2]; exact zero_lt_one
    have hc'_pos : 0 < (MO478669P2.cuspRep c').1.det := by
      rw [(MO478669P2.cuspRep c').2]; exact zero_lt_one
    have hg₀_pos : 0 < g₀.1.det := by rw [g₀.2]; exact zero_lt_one
    have hcU_pos : 0 < ((MO478669P2.cuspRep c').1 * U).det := by
      rw [Matrix.det_mul]; exact mul_pos hc'_pos hUpos
    have hact : MO478669P4.actMat M hM (MO478669P2.cuspRep c • τ) =
        g₀ • (MO478669P2.cuspRep c' • MO478669P4.actMat U hUpos τ) := by
      rw [← MO478669P4.actMat_sl2 (MO478669P2.cuspRep c) τ, ← MO478669P4.actMat_mul hM hc_pos]
      have hcongr : MO478669P4.actMat N hNpos τ =
          MO478669P4.actMat (g₀.1 * ((MO478669P2.cuspRep c').1 * U))
            (by rw [Matrix.det_mul]; exact mul_pos hg₀_pos hcU_pos) τ := by
        congr 1
      rw [hcongr, MO478669P4.actMat_mul hg₀_pos hcU_pos, MO478669P4.actMat_sl2,
        MO478669P4.actMat_mul hc'_pos hUpos, MO478669P4.actMat_sl2]
    rw [hact, mLambda_gamma2' hg₀]
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hw_im : ∀ τ : ℍ, (MO478669P4.actMat U hUpos τ).im =
      (p : ℝ) / (s : ℝ) * τ.im := fun τ => by
    have hcoe : ((MO478669P4.actMat U hUpos τ : ℍ) : ℂ) =
        ((p : ℂ) * (τ : ℂ) + (u' : ℂ)) / ((s : ℝ) : ℂ) := by
      simp [MO478669P4.actMat, U, Complex.ofReal_natCast]
    change ((MO478669P4.actMat U hUpos τ : ℍ) : ℂ).im = _
    rw [hcoe, Complex.div_ofReal_im]
    simp only [Complex.add_im, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      Complex.intCast_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
    ring
  have hw_infty : Tendsto (MO478669P4.actMat U hUpos) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff, tendsto_atTop]
    intro B
    rw [eventually_comap, eventually_atTop]
    refine ⟨(s : ℝ) * max B 0, fun y hy τ hτ => ?_⟩
    subst hτ
    dsimp only [Function.comp_apply]
    rw [hw_im]
    have h1 : max B 0 ≤ (p : ℝ) / (s : ℝ) * ((s : ℝ) * max B 0) :=
      calc max B 0 = (1 : ℝ) / (s : ℝ) * ((s : ℝ) * max B 0) := by field_simp
        _ ≤ (p : ℝ) / (s : ℝ) * ((s : ℝ) * max B 0) :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpR hsR.le)
            (mul_nonneg hsR.le (le_max_right B 0))
    have h2 : (p : ℝ) / (s : ℝ) * ((s : ℝ) * max B 0) ≤ (p : ℝ) / (s : ℝ) * τ.im :=
      mul_le_mul_of_nonneg_left hy (div_nonneg (by positivity) hsR.le)
    exact (le_max_left B 0).trans (h1.trans h2)
  have hqD0 : Tendsto (fun τ : ℍ => MO478669P1.qHalf τ ^ D) atImInfty (𝓝 0) := by
    simpa [zero_pow (by omega : D ≠ 0)] using MO478669P1.tendsto_qHalf_atImInfty.pow D
  have hcongr_fn : (fun τ : ℍ => MO478669P1.qHalf τ ^ D *
      MO478669P1.mLambda (MO478669P4.actMat M hM (MO478669P2.cuspRep c • τ))) =
      (fun τ : ℍ => MO478669P1.qHalf τ ^ D *
        MO478669P1.mLambda (MO478669P2.cuspRep c' • MO478669P4.actMat U hUpos τ)) :=
    funext fun τ => by rw [hpsi_eq]
  rw [hcongr_fn]
  fin_cases c'
  · have hlim : Tendsto (fun τ : ℍ => MO478669P1.qHalf τ ^ D *
        MO478669P1.mLambda (MO478669P4.actMat U hUpos τ)) atImInfty (𝓝 0) := by
      simpa using hqD0.mul (mLambda_tendsto_zero.comp hw_infty)
    exact MO478669P1B.bdd_of_tendsto (hlim.congr fun τ => by
      have hc0 : MO478669P1.mLambda (MO478669P2.cuspRep 0 • MO478669P4.actMat U hUpos τ) =
          MO478669P1.mLambda (MO478669P4.actMat U hUpos τ) := mLambda_cuspRep' 0 _
      dsimp only; rw [← hc0]; rfl)
  · have hlim : Tendsto (fun τ : ℍ => MO478669P1.qHalf τ ^ D *
        (1 - MO478669P1.mLambda (MO478669P4.actMat U hUpos τ))) atImInfty (𝓝 0) := by
      simpa using hqD0.mul (tendsto_const_nhds.sub (mLambda_tendsto_zero.comp hw_infty))
    exact MO478669P1B.bdd_of_tendsto (hlim.congr fun τ => by
      have hc1 : MO478669P1.mLambda (MO478669P2.cuspRep 1 • MO478669P4.actMat U hUpos τ) =
          1 - MO478669P1.mLambda (MO478669P4.actMat U hUpos τ) := mLambda_cuspRep' 1 _
      dsimp only; rw [← hc1]; rfl)
  · have hrat : IsBoundedAtImInfty (fun τ : ℍ =>
        MO478669P1.qHalf (MO478669P4.actMat U hUpos τ) /
          MO478669P1.mLambda (MO478669P4.actMat U hUpos τ)) := by
      have hinv := (mLambda_asy.inv₀ (by norm_num : (16 : ℂ) ≠ 0)).comp hw_infty
      exact MO478669P1B.bdd_of_tendsto (hinv.congr fun τ => inv_div _ _)
    have hqexp : IsBoundedAtImInfty (fun τ : ℍ =>
        MO478669P1.qHalf τ ^ D *
          (MO478669P1.qHalf (MO478669P4.actMat U hUpos τ))⁻¹) := by
      rw [UpperHalfPlane.isBoundedAtImInfty_iff]
      refine ⟨1, 1, fun τ _ => ?_⟩
      rw [norm_mul, norm_pow, norm_inv, MO478669P1.norm_qHalf, MO478669P1.norm_qHalf,
        hw_im, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
      refine Real.exp_le_one_iff.mpr ?_
      have hps_le : (p : ℝ) / (s : ℝ) ≤ (D : ℝ) := by
        have h1 : (p : ℝ) / (s : ℝ) ≤ (p : ℝ) :=
          div_le_self (by positivity) (by exact_mod_cast hs)
        exact h1.trans (by exact_mod_cast hp_le)
      have hexp_eq : (D : ℝ) * (-π * τ.im) + -(-π * ((p : ℝ) / (s : ℝ) * τ.im)) =
          -(π * ((D : ℝ) - (p : ℝ) / (s : ℝ)) * τ.im) := by ring
      rw [hexp_eq]
      exact neg_nonpos.mpr
        (mul_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hps_le)) τ.2.le)
    have hprod := MO478669P1B.bdd_mul hqexp hrat
    have hfeq : (fun τ : ℍ => MO478669P1.qHalf τ ^ D *
        MO478669P1.mLambda (MO478669P2.cuspRep 2 • MO478669P4.actMat U hUpos τ)) =
        (fun τ : ℍ => (MO478669P1.qHalf τ ^ D *
          (MO478669P1.qHalf (MO478669P4.actMat U hUpos τ))⁻¹) *
          (MO478669P1.qHalf (MO478669P4.actMat U hUpos τ) /
            MO478669P1.mLambda (MO478669P4.actMat U hUpos τ))) := funext fun τ => by
      have hqne : MO478669P1.qHalf (MO478669P4.actMat U hUpos τ) ≠ 0 := Complex.exp_ne_zero _
      have hc2 : MO478669P1.mLambda (MO478669P2.cuspRep 2 • MO478669P4.actMat U hUpos τ) =
          1 / MO478669P1.mLambda (MO478669P4.actMat U hUpos τ) := mLambda_cuspRep' 2 _
      rw [hc2]; field_simp
    change IsBoundedAtImInfty (fun τ : ℍ => MO478669P1.qHalf τ ^ D *
      MO478669P1.mLambda (MO478669P2.cuspRep 2 • MO478669P4.actMat U hUpos τ))
    rwa [hfeq]

lemma hLam0_qHalf (τ : ℍ) :
    MO478669P3B.hLam0 (MO478669P1.qHalf τ) = MO478669P1.mLambda τ := by
  change MO478669P1.qHalf τ *
      (MO478669P1.g2Series (MO478669P1.qHalf τ) ^ 4 *
        (MO478669P1.g3Series (MO478669P1.qHalf τ) ^ 4)⁻¹) =
    MO478669P1.th2 τ ^ 4 / MO478669P1.th3 τ ^ 4
  rw [MO478669P1.th2_pow4_eq_qHalf, MO478669P1.th3_eq_qHalf, div_eq_mul_inv, mul_assoc]

lemma hLam1_qHalf (τ : ℍ) :
    MO478669P3B.hLam1 (MO478669P1.qHalf τ) =
      MO478669P1.mLambda (MO478669P2.cuspRep 1 • τ) := by
  rw [MO478669P3B.hLam1, hLam0_qHalf, mLambda_cuspRep' 1]

lemma hLam2_qHalf (τ : ℍ) :
    MO478669P3B.hLam2 (MO478669P1.qHalf τ) =
      MO478669P1.qHalf τ * MO478669P1.mLambda (MO478669P2.cuspRep 2 • τ) := by
  have hq : MO478669P1.qHalf τ ≠ 0 := Complex.exp_ne_zero _
  have hg2 : MO478669P1.g2Series (MO478669P1.qHalf τ) ^ 4 ≠ 0 := by
    intro h0
    have := pow_ne_zero 4 (MO478669P1.th2_ne_zero τ)
    rw [MO478669P1.th2_pow4_eq_qHalf, h0, mul_zero] at this
    exact this rfl
  have hg3 : MO478669P1.g3Series (MO478669P1.qHalf τ) ^ 4 ≠ 0 := by
    rw [← MO478669P1.th3_eq_qHalf]; exact pow_ne_zero 4 (MO478669P1.th3_ne_zero τ)
  rw [mLambda_cuspRep' 2]
  change MO478669P1.g3Series (MO478669P1.qHalf τ) ^ 4 *
      (MO478669P1.g2Series (MO478669P1.qHalf τ) ^ 4)⁻¹ =
    MO478669P1.qHalf τ * (1 / (MO478669P1.th2 τ ^ 4 / MO478669P1.th3 τ ^ 4))
  rw [MO478669P1.th2_pow4_eq_qHalf, MO478669P1.th3_eq_qHalf]
  field_simp

lemma qHalf_upper_eq {D p s u : ℕ} (hD : 0 < D) (hps : p * s = D)
    (hU : 0 < (!![(p : ℤ), (u : ℤ); 0, (s : ℤ)] : Matrix (Fin 2) (Fin 2) ℤ).det) (τ : ℍ) :
    MO478669P1.qHalf (MO478669P4.actMat !![(p : ℤ), (u : ℤ); 0, (s : ℤ)] hU τ) =
      cexp (2 * ↑π * Complex.I / ((2 * D : ℕ) : ℂ)) ^ (p * u) *
        cexp (↑π * Complex.I * (τ : ℂ) / (D : ℂ)) ^ (p ^ 2) := by
  have hp : p ≠ 0 := fun h => by simp [h] at hps; omega
  have hs : s ≠ 0 := fun h => by simp [h] at hps; omega
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hsC : (s : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  have hDC : (D : ℂ) = (p : ℂ) * (s : ℂ) := by exact_mod_cast hps.symm
  rw [MO478669P1.qHalf, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  have hcoe : ((MO478669P4.actMat !![(p : ℤ), (u : ℤ); 0, (s : ℤ)] hU τ : ℍ) : ℂ) =
      ((p : ℂ) * (τ : ℂ) + (u : ℂ)) / (s : ℂ) := by
    simp [MO478669P4.actMat]
  rw [hcoe]
  push_cast
  rw [hDC]
  field_simp
  ring

lemma analyticAt_poly_eval (A : ℂ[X]) {h : ℂ → ℂ} (hh : AnalyticAt ℂ h 0) :
    AnalyticAt ℂ (fun z => A.eval (h z)) 0 := by
  induction A using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    have h12 : AnalyticAt ℂ (fun z => P.eval (h z) + Q.eval (h z)) 0 := ihP.add ihQ
    simpa only [Polynomial.eval_add] using h12
  | monomial n c =>
    have hm : AnalyticAt ℂ (fun z => c * h z ^ n) 0 := analyticAt_const.mul (hh.pow n)
    simpa only [Polynomial.eval_monomial] using hm

lemma vieta_prod_X_sub_C {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] (x : ι → R) :
    ∏ i : ι, (Polynomial.X - Polynomial.C (x i)) =
      ∑ j ∈ Finset.range (Fintype.card ι + 1),
        Polynomial.monomial j ((-1 : R) ^ (Fintype.card ι - j) *
          ∑ s ∈ (Finset.univ : Finset ι).powersetCard (Fintype.card ι - j),
            ∏ i ∈ s, x i) := by
  classical
  have hstep : ∏ i ∈ (Finset.univ : Finset ι), (-Polynomial.C (x i) + Polynomial.X) =
      ∑ s ∈ (Finset.univ : Finset ι).powerset,
        (∏ i ∈ s, (-Polynomial.C (x i))) *
          (∏ _i ∈ (Finset.univ : Finset ι) \ s, (Polynomial.X : R[X])) :=
    Finset.prod_add _ _ _
  have hlhs : ∏ i : ι, (Polynomial.X - Polynomial.C (x i)) =
      ∏ i ∈ (Finset.univ : Finset ι), (-Polynomial.C (x i) + Polynomial.X) :=
    Finset.prod_congr rfl fun i _ => by ring
  rw [hlhs, hstep, Finset.sum_powerset]
  have hcard : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  rw [hcard, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ Fintype.card ι := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : Fintype.card ι - (Fintype.card ι - j) = j := by omega
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsc : s.card = Fintype.card ι - j := (Finset.mem_powersetCard.mp hs).2
  have h1 : ∏ i ∈ s, (-Polynomial.C (x i)) =
      Polynomial.C ((-1 : R) ^ s.card) * Polynomial.C (∏ i ∈ s, x i) := by
    rw [Finset.prod_neg, ← map_prod, map_pow, map_neg, map_one]
  have h2 : ∏ _i ∈ (Finset.univ : Finset ι) \ s, (Polynomial.X : R[X]) =
      Polynomial.X ^ j := by
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ s),
      Finset.card_univ, hsc, hsub]
  rw [h1, h2, hsc, mul_assoc]

/-- Hauptmodul representation of the elementary symmetric functions of the level-2 modular
branches attached to `canonParamSet D B₀`. -/
lemma exists_hauptmodul_symm {D : ℕ} (hD : 2 ≤ D) {B₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (_hB₀ : B₀ ∈ MO478669P2.primClass (D : ℤ) B₀)
    (hq_mem : ∀ q : {q // q ∈ MO478669P2.canonParamSet D B₀},
      MO478669P2.canonMat q.1 ∈ MO478669P2.primClass (D : ℤ) B₀)
    (hq_det : ∀ q : {q // q ∈ MO478669P2.canonParamSet D B₀},
      (MO478669P2.canonMat q.1).det = (D : ℤ))
    (hq_pos : ∀ q : {q // q ∈ MO478669P2.canonParamSet D B₀},
      0 < (MO478669P2.canonMat q.1).det) :
    ∃ (ak bk : ℕ → ℕ) (Ak : ℕ → ℂ[X]),
      ∀ (k : ℕ) (τ : ℍ),
        MO478669P1.mLambda τ ^ ak k * (1 - MO478669P1.mLambda τ) ^ bk k *
          (∑ s ∈ (Finset.univ : Finset {q // q ∈ MO478669P2.canonParamSet D B₀}).powersetCard k,
            ∏ q ∈ s, MO478669P1.mLambda
              (MO478669P4.actMat (MO478669P2.canonMat q.1) (hq_pos q) τ)) =
          (Ak k).eval (MO478669P1.mLambda τ) := by
  have hDpos : 0 < D := by omega
  let ι := {q // q ∈ MO478669P2.canonParamSet D B₀}
  let ψ : ι → ℍ → ℂ := fun q τ =>
    MO478669P1.mLambda (MO478669P4.actMat (MO478669P2.canonMat q.1) (hq_pos q) τ)
  let ek : ℕ → ℍ → ℂ := fun k τ =>
    ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ q ∈ s, ψ q τ
  -- Step 1: Each elementary symmetric function `ek k` is holomorphic, `Γ(2)`-invariant,
  -- and meromorphic at the three cusps.
  have hek_mdiff : ∀ k : ℕ, MDiff (ek k) := fun k =>
    mdiff_finset_sum _ fun s _ =>
      mdiff_finset_prod _ fun q _ => mLambda_comp_actMat_mdiff _ (hq_pos q)
  have hek_inv : ∀ (k : ℕ) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma 2 →
      ∀ τ : ℍ, ek k (γ • τ) = ek k τ := by
    intro k γ hγ τ
    have hperm_ex : ∀ q : ι, ∃ q' : ι, ∃ h ∈ CongruenceSubgroup.Gamma 2,
        MO478669P2.canonMat q.1 * γ.1 = h.1 * MO478669P2.canonMat q'.1 := fun q => by
      have hm := MO478669P2.primClass_mul_Gamma2_right (hq_mem q) hγ
      obtain ⟨p, hp, h, hh, heq⟩ := MO478669P2.exists_canonParam_of_mem_primClass hDpos hm
      exact ⟨⟨p, hp⟩, h, hh, heq⟩
    choose f hf using hperm_ex
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hfq
      obtain ⟨h₁, hh₁, he₁⟩ := hf q₁
      obtain ⟨h₂, hh₂, he₂⟩ := hf q₂
      rw [hfq] at he₁
      have hcan : ∀ X : Matrix (Fin 2) (Fin 2) ℤ,
          X * γ.1 * (γ⁻¹ : SL(2, ℤ)).1 = X := fun X => by
        rw [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
      have h12 : (h₂ * h₁⁻¹ : SL(2, ℤ)).1 * MO478669P2.canonMat q₁.1 =
          MO478669P2.canonMat q₂.1 := by
        have hmul : (h₂ * h₁⁻¹ : SL(2, ℤ)).1 * MO478669P2.canonMat q₁.1 * γ.1 =
            MO478669P2.canonMat q₂.1 * γ.1 := by
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, Matrix.mul_assoc, he₁,
            ← Matrix.mul_assoc (h₁⁻¹ : SL(2, ℤ)).1, ← Matrix.SpecialLinearGroup.coe_mul,
            inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, he₂]
        simpa only [hcan] using congrArg (fun X => X * (γ⁻¹ : SL(2, ℤ)).1) hmul
      exact Subtype.ext (MO478669P2.canonParam_unique hDpos q₁.2 q₂.2
        (mul_mem hh₂ (inv_mem hh₁)) h12)
    have hψ_f : ∀ q : ι, ψ q (γ • τ) = ψ (f q) τ := fun q => by
      obtain ⟨h, hh, heq⟩ := hf q
      have hγp : 0 < γ.1.det := by rw [γ.2]; exact zero_lt_one
      have hhp : 0 < h.1.det := by rw [h.2]; exact zero_lt_one
      dsimp only [ψ]
      rw [← MO478669P4.actMat_sl2 γ τ, ← MO478669P4.actMat_mul (hq_pos q) hγp]
      have hc : MO478669P4.actMat (MO478669P2.canonMat q.1 * γ.1)
          (by rw [Matrix.det_mul]; exact mul_pos (hq_pos q) hγp) τ =
          MO478669P4.actMat (h.1 * MO478669P2.canonMat (f q).1)
            (by rw [Matrix.det_mul]; exact mul_pos hhp (hq_pos (f q))) τ := by
        congr 1
      rw [hc, MO478669P4.actMat_mul hhp (hq_pos (f q)), MO478669P4.actMat_sl2,
        mLambda_gamma2' hh]
    let e : ι ≃ ι := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    dsimp only [ek]
    refine Finset.sum_bij (fun s _ => s.map e.toEmbedding) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_powersetCard] at hs ⊢
      exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hs.2]⟩
    · intro s₁ _ s₂ _ h12
      exact Finset.map_injective e.toEmbedding h12
    · intro t ht
      rw [Finset.mem_powersetCard] at ht
      refine ⟨t.map e.symm.toEmbedding,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_map, ht.2]⟩, ?_⟩
      ext q; simp
    · intro s _
      rw [Finset.prod_map]
      exact Finset.prod_congr rfl fun q _ => hψ_f q
  have hek_poles : ∀ (k : ℕ) (c : Fin 3), ∃ M : ℕ,
      IsBoundedAtImInfty (fun τ =>
        MO478669P1.qHalf τ ^ M * ek k (MO478669P2.cuspRep c • τ)) := by
    intro k c
    refine ⟨k * D, ?_⟩
    have heq : (fun τ : ℍ => MO478669P1.qHalf τ ^ (k * D) * ek k (MO478669P2.cuspRep c • τ)) =
        (fun τ : ℍ => ∑ s ∈ (Finset.univ : Finset ι).powersetCard k,
          ∏ q ∈ s, (MO478669P1.qHalf τ ^ D * ψ q (MO478669P2.cuspRep c • τ))) :=
      funext fun τ => by
        dsimp only [ek]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsc : s.card = k := (Finset.mem_powersetCard.mp hs).2
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, hsc, mul_comm D k]
    rw [heq]
    exact bdd_finset_sum _ fun s _ =>
      bdd_finset_prod _ fun q _ => upper_actMat_bdd hD _ (hq_det q) (hq_pos q) c
  have hek_hm : ∀ k : ℕ, ∃ (a b : ℕ) (A : ℂ[X]),
      ∀ τ : ℍ, MO478669P1.mLambda τ ^ a * (1 - MO478669P1.mLambda τ) ^ b * ek k τ =
        A.eval (MO478669P1.mLambda τ) :=
    fun k => mLambda_hauptmodul (hek_mdiff k) (hek_inv k) (hek_poles k)
  choose ak bk Ak hAk using hek_hm
  exact ⟨ak, bk, Ak, hAk⟩

/-- Rationality of the Hauptmodul numerators of the elementary symmetric functions of the
level-2 modular branches attached to `canonParamSet D B₀`. -/
lemma exists_rat_symm_poly {D : ℕ} (hD : 2 ≤ D) (B₀ : Matrix (Fin 2) (Fin 2) ℤ)
    (hq_pos : ∀ q : {q // q ∈ MO478669P2.canonParamSet D B₀},
      0 < (MO478669P2.canonMat q.1).det)
    (ak bk : ℕ → ℕ) (Ak : ℕ → ℂ[X])
    (hAk : ∀ (k : ℕ) (τ : ℍ),
      MO478669P1.mLambda τ ^ ak k * (1 - MO478669P1.mLambda τ) ^ bk k *
        (∑ s ∈ (Finset.univ : Finset {q // q ∈ MO478669P2.canonParamSet D B₀}).powersetCard k,
          ∏ q ∈ s, MO478669P1.mLambda
            (MO478669P4.actMat (MO478669P2.canonMat q.1) (hq_pos q) τ)) =
        (Ak k).eval (MO478669P1.mLambda τ)) :
    ∀ k : ℕ, ∃ Q : ℚ[X], Q.map (algebraMap ℚ ℂ) = Ak k := by
  have hDpos : 0 < D := by omega
  let ι := {q // q ∈ MO478669P2.canonParamSet D B₀}
  let ψ : ι → ℍ → ℂ := fun q τ =>
    MO478669P1.mLambda (MO478669P4.actMat (MO478669P2.canonMat q.1) (hq_pos q) τ)
  let ek : ℕ → ℍ → ℂ := fun k τ =>
    ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ q ∈ s, ψ q τ
  obtain ⟨a0, a1, a2, ha0_0, ha0_1, ha0, ha1, ha2⟩ := MO478669P3B.hLam_branches_rat
  let ζ : ℂ := cexp (2 * ↑π * Complex.I / ((2 * D : ℕ) : ℂ))
  have h2D_pos : 0 < 2 * D := by omega
  have hζ : IsPrimitiveRoot ζ (2 * D) := Complex.isPrimitiveRoot_exp (2 * D) h2D_pos.ne'
  let rCoeff : ι → ℕ → ℚ := fun q n =>
    let c := q.1.1; let p := q.1.2.1
    match c with
    | 0 => if D ^ 2 ≤ n ∧ p ^ 2 ∣ n - D ^ 2 then a0 ((n - D ^ 2) / p ^ 2) else 0
    | 1 => if D ^ 2 ≤ n ∧ p ^ 2 ∣ n - D ^ 2 then a1 ((n - D ^ 2) / p ^ 2) else 0
    | 2 => if D ^ 2 - p ^ 2 ≤ n ∧ p ^ 2 ∣ n - (D ^ 2 - p ^ 2)
           then a2 ((n - (D ^ 2 - p ^ 2)) / p ^ 2) else 0
  let Mexp : ι → ℕ → ℕ := fun q n =>
    let c := q.1.1; let p := q.1.2.1
    match c with
    | 0 => (n - D ^ 2) / p ^ 2
    | 1 => (n - D ^ 2) / p ^ 2
    | 2 => (n - (D ^ 2 - p ^ 2)) / p ^ 2 + (2 * D - 1)
  let Pq : ι → ℕ → ℚ[X] := fun q n =>
    Polynomial.C (rCoeff q n) *
      Polynomial.X ^ ((q.1.2.1 * q.1.2.2.2 * Mexp q n) % (2 * D))
  let Hq : ι → ℂ → ℂ := fun q z =>
    let c := q.1.1; let p := q.1.2.1; let u := q.1.2.2.2
    match c with
    | 0 => z ^ (D ^ 2) * MO478669P3B.hLam0 (ζ ^ (p * u) * z ^ (p ^ 2))
    | 1 => z ^ (D ^ 2) * MO478669P3B.hLam1 (ζ ^ (p * u) * z ^ (p ^ 2))
    | 2 => ζ ^ ((p * u * (2 * D - 1)) % (2 * D)) *
             (z ^ (D ^ 2 - p ^ 2) * MO478669P3B.hLam2 (ζ ^ (p * u) * z ^ (p ^ 2)))
  have hHq_ser : ∀ q : ι,
      MO478669P3B.HasSeries0 (Hq q) (fun n => Polynomial.aeval ζ (Pq q n)) := fun q => by
    have hps : q.1.2.1 * q.1.2.2.1 = D := ((MO478669P2.mem_canonParamSet hDpos).mp q.2).1
    exact MO478669P3B.qD_series_of_cusp_upper hD ha0 ha1 ha2
      q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 hps
  let qD : ℍ → ℂ := fun τ => cexp (↑π * Complex.I * (τ : ℂ) / (D : ℂ))
  have hHq_eval : ∀ (q : ι) (τ : ℍ), Hq q (qD τ) = qD τ ^ (D ^ 2) * ψ q τ := fun q τ => by
    rcases q with ⟨⟨c, p, s, u⟩, hq⟩
    have hps : p * s = D := ((MO478669P2.mem_canonParamSet hDpos).mp hq).1
    have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h => by simp [h] at hps; omega
    have hp_le : p ≤ D := hps ▸ Nat.le_mul_of_pos_right p hs_pos
    have hp2_le : p ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left hp_le 2
    let U : Matrix (Fin 2) (Fin 2) ℤ := !![(p : ℤ), (u : ℤ); 0, (s : ℤ)]
    have hUpos : 0 < U.det := by
      simp only [U, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, sub_zero]
      exact_mod_cast (hps.symm ▸ hDpos : 0 < p * s)
    have hcpos : 0 < (MO478669P2.cuspRep c).1.det := by
      rw [(MO478669P2.cuspRep c).2]; exact zero_lt_one
    have hψ_split : ψ ⟨(c, p, s, u), hq⟩ τ =
        MO478669P1.mLambda (MO478669P2.cuspRep c • MO478669P4.actMat U hUpos τ) := by
      dsimp only [ψ, MO478669P2.canonMat]
      rw [MO478669P4.actMat_mul hcpos hUpos, MO478669P4.actMat_sl2]
    have hqU : ζ ^ (p * u) * qD τ ^ (p ^ 2) =
        MO478669P1.qHalf (MO478669P4.actMat U hUpos τ) :=
      (qHalf_upper_eq hDpos hps hUpos τ).symm
    rw [hψ_split]
    fin_cases c
    · have hc0 : MO478669P1.mLambda (MO478669P2.cuspRep 0 • MO478669P4.actMat U hUpos τ) =
          MO478669P1.mLambda (MO478669P4.actMat U hUpos τ) := mLambda_cuspRep' 0 _
      dsimp only [Hq]
      rw [hqU, hLam0_qHalf, ← hc0]; rfl
    · dsimp only [Hq]
      rw [hqU, hLam1_qHalf]; rfl
    · dsimp only [Hq]
      rw [hqU, hLam2_qHalf, ← hqU]
      have hζ1 : ζ ^ ((p * u * (2 * D - 1)) % (2 * D)) * ζ ^ (p * u) = 1 := by
        have hmod : ζ ^ ((p * u * (2 * D - 1)) % (2 * D)) = ζ ^ (p * u * (2 * D - 1)) := by
          conv_rhs => rw [← Nat.div_add_mod (p * u * (2 * D - 1)) (2 * D),
            pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
        have he : p * u * (2 * D - 1) + p * u = 2 * D * (p * u) := by
          have : 2 * D - 1 + 1 = 2 * D := by omega
          calc p * u * (2 * D - 1) + p * u = p * u * (2 * D - 1 + 1) := by ring
            _ = p * u * (2 * D) := by rw [this]
            _ = 2 * D * (p * u) := by ring
        rw [hmod, ← pow_add, he, pow_mul, hζ.pow_eq_one, one_pow]
      have hpow : qD τ ^ (D ^ 2 - p ^ 2) * qD τ ^ (p ^ 2) = qD τ ^ (D ^ 2) := by
        rw [← pow_add, Nat.sub_add_cancel hp2_le]
      calc ζ ^ ((p * u * (2 * D - 1)) % (2 * D)) *
            (qD τ ^ (D ^ 2 - p ^ 2) *
              (ζ ^ (p * u) * qD τ ^ (p ^ 2) *
                MO478669P1.mLambda (MO478669P2.cuspRep 2 • MO478669P4.actMat U hUpos τ)))
          = (ζ ^ ((p * u * (2 * D - 1)) % (2 * D)) * ζ ^ (p * u)) *
              ((qD τ ^ (D ^ 2 - p ^ 2) * qD τ ^ (p ^ 2)) *
                MO478669P1.mLambda (MO478669P2.cuspRep 2 • MO478669P4.actMat U hUpos τ)) := by
              ring
        _ = qD τ ^ (D ^ 2) *
              MO478669P1.mLambda (MO478669P2.cuspRep 2 • MO478669P4.actMat U hUpos τ) := by
              rw [hζ1, hpow, one_mul]
  have hPq_gal : ∀ v : (ZMod (2 * D))ˣ, ∃ σ : Equiv.Perm ι, ∀ (q : ι) (n : ℕ),
      Polynomial.aeval (ζ ^ (v : ZMod (2 * D)).val) (Pq q n) =
        Polynomial.aeval ζ (Pq (σ q) n) := fun v => by
    refine ⟨MO478669P2.galPerm hDpos B₀ v, fun q n => ?_⟩
    have hmod_raw := MO478669P2.galMap_mul_p_mod hDpos (v : ZMod (2 * D)).val q.2
    have hmod : (q.1.2.1 * (MO478669P2.galMap (v : ZMod (2 * D)).val q.1).2.2.2) % (2 * D) =
        ((v : ZMod (2 * D)).val * (q.1.2.1 * q.1.2.2.2)) % (2 * D) := by
      rw [hmod_raw, mul_left_comm]
    exact MO478669P3B.galois_monomial_eq hζ (rCoeff q n) (Mexp q n)
      (q.1.2.1 * q.1.2.2.2)
      (q.1.2.1 * (MO478669P2.galMap (v : ZMod (2 * D)).val q.1).2.2.2)
      (v : ZMod (2 * D)).val hmod
  have hAk_rat : ∀ k : ℕ, ∃ Q : ℚ[X], Q.map (algebraMap ℚ ℂ) = Ak k := fun k => by
    let Ek : ℂ → ℂ := fun z =>
      ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ q ∈ s, Hq q z
    have hst : ∀ (s : Finset ι) (m : ℕ),
        MO478669P3B.symmTuples' s m = MO478669P3.symmTuples s m := fun s m => by
      ext t; simp [MO478669P3B.symmTuples', MO478669P3.symmTuples]
    have hEk_ser :=
      MO478669P3B.HasSeries0.finset_sum ((Finset.univ : Finset ι).powersetCard k) fun s _ =>
        MO478669P3B.HasSeries0.finset_prod s fun q _ => hHq_ser q
    have hEk_rat : MO478669P3B.IsRatSeries0 Ek :=
      MO478669P3B.IsRatSeries0.of_hasSeries0 hEk_ser fun m => by
        obtain ⟨q, hq⟩ := MO478669P3.elem_symm_series_coeff_rat h2D_pos hζ Pq hPq_gal k m
        refine ⟨q, hq.trans (Finset.sum_congr rfl fun s _ => by rw [hst])⟩
    have hh0_rat : MO478669P3B.IsRatSeries0 MO478669P3B.hLam0 :=
      MO478669P3B.IsRatSeries0.of_hasSeries0 ha0 (fun n => ⟨a0 n, rfl⟩)
    have hh0D_rat : MO478669P3B.IsRatSeries0 (fun z => MO478669P3B.hLam0 (z ^ D)) :=
      hh0_rat.comp_pow hDpos
    have h1mh0D_rat : MO478669P3B.IsRatSeries0 (fun z => 1 - MO478669P3B.hLam0 (z ^ D)) :=
      (by simpa using MO478669P3B.IsRatSeries0.const 1 :
        MO478669P3B.IsRatSeries0 (fun _ => (1 : ℂ))).sub hh0D_rat
    let F : ℂ → ℂ := fun z =>
      MO478669P3B.hLam0 (z ^ D) ^ ak k * (1 - MO478669P3B.hLam0 (z ^ D)) ^ bk k * Ek z
    let G : ℂ → ℂ := fun z =>
      z ^ (k * D ^ 2) * (Ak k).eval (MO478669P3B.hLam0 (z ^ D))
    have hF_rat : MO478669P3B.IsRatSeries0 F :=
      ((hh0D_rat.pow (ak k)).mul (h1mh0D_rat.pow (bk k))).mul hEk_rat
    obtain ⟨aF, haF⟩ := hF_rat
    obtain ⟨_, hh0D_ser⟩ := hh0D_rat
    have hF_ana : AnalyticAt ℂ F 0 := haF.analyticAt
    have hg_ana : AnalyticAt ℂ (fun w => (Ak k).eval (MO478669P3B.hLam0 w)) 0 :=
      analyticAt_poly_eval (Ak k) ha0.analyticAt
    have hG_ana : AnalyticAt ℂ G 0 :=
      (analyticAt_id.pow (k * D ^ 2)).mul (analyticAt_poly_eval (Ak k) hh0D_ser.analyticAt)
    have hFG_ray : ∀ y : ℝ, (1 : ℝ) ≤ y →
        F (cexp (-↑π * (y : ℂ) / (D : ℂ))) = G (cexp (-↑π * (y : ℂ) / (D : ℂ))) := by
      intro y hy
      let τ : ℍ := ⟨(y : ℂ) * Complex.I, by simp; linarith⟩
      have hqD_eq : cexp (-↑π * (y : ℂ) / (D : ℂ)) = qD τ := by
        dsimp only [qD, τ]
        congr 1
        have hI2 : Complex.I * ((y : ℂ) * Complex.I) = -(y : ℂ) := by
          rw [mul_left_comm, Complex.I_mul_I]; ring
        rw [mul_assoc, hI2]; ring
      have hqD_pow : qD τ ^ D = MO478669P1.qHalf τ := by
        have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
        dsimp only [qD, MO478669P1.qHalf]
        rw [← Complex.exp_nat_mul]
        congr 1; field_simp
      have hEk_eq : Ek (qD τ) = qD τ ^ (k * D ^ 2) * ek k τ := by
        dsimp only [Ek, ek]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsc : s.card = k := (Finset.mem_powersetCard.mp hs).2
        calc ∏ q ∈ s, Hq q (qD τ)
            = ∏ q ∈ s, (qD τ ^ (D ^ 2) * ψ q τ) := Finset.prod_congr rfl fun q _ => hHq_eval q τ
          _ = qD τ ^ (s.card * D ^ 2) * ∏ q ∈ s, ψ q τ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul, mul_comm (D ^ 2)]
          _ = qD τ ^ (k * D ^ 2) * ∏ q ∈ s, ψ q τ := by rw [hsc]
      rw [hqD_eq]
      dsimp only [F, G]
      rw [hqD_pow, hLam0_qHalf, hEk_eq, ← hAk k τ]
      ring
    have hFG : F =ᶠ[𝓝 (0 : ℂ)] G :=
      MO478669P3B.analytic_eq_of_exp_ray hF_ana hG_ana hDpos hFG_ray
    have hG_rat : MO478669P3B.IsRatSeries0 G := ⟨aF, haF.congr hFG⟩
    have hg_rat : MO478669P3B.IsRatSeries0 (fun w => (Ak k).eval (MO478669P3B.hLam0 w)) :=
      MO478669P3B.rat_of_mul_z_pow_comp_pow hg_ana hDpos (k * D ^ 2) hG_rat
    exact MO478669P3B.rat_coeff_of_eval_series ha0 ha0_0 ha0_1 hg_rat
  exact hAk_rat

/-- Clearing `X`-content from a split polynomial `Λ₀ ∈ ℚ[X][Y]` preserves degree, nonvanishing
leading coefficient on `mLambda(ℍ)`, and splitting over `mLambda(ℍ)`. -/
lemma clear_content_split {ι : Type*} [Fintype ι]
    (ψ : ι → ℍ → ℂ) (aMax bMax : ℕ) (cQ : ℕ → ℚ[X])
    (hcQ_eval : ∀ (j : ℕ), j ≤ Fintype.card ι → ∀ τ : ℍ,
      ((cQ j).map (algebraMap ℚ ℂ)).eval (MO478669P1.mLambda τ) =
        MO478669P1.mLambda τ ^ aMax * (1 - MO478669P1.mLambda τ) ^ bMax *
          ((-1 : ℂ) ^ (Fintype.card ι - j) *
            ∑ s ∈ (Finset.univ : Finset ι).powersetCard (Fintype.card ι - j),
              ∏ q ∈ s, ψ q τ)) :
    ∃ Λ : Polynomial ℚ[X],
      Λ ≠ 0 ∧
      (MO478669P3.bivMapC Λ).IsPrimitive ∧
      (MO478669P3.bivMapC Λ).natDegree = Fintype.card ι ∧
      (∀ τ : ℍ, (MO478669P3.bivMapC Λ).leadingCoeff.eval (MO478669P1.mLambda τ) ≠ 0) ∧
      (∀ τ : ℍ, (MO478669P3.bivMapC Λ).map (Polynomial.evalRingHom (MO478669P1.mLambda τ)) =
        Polynomial.C ((MO478669P3.bivMapC Λ).leadingCoeff.eval (MO478669P1.mLambda τ)) *
          ∏ q : ι, (Polynomial.X - Polynomial.C (ψ q τ))) := by
  let r : ℕ := Fintype.card ι
  let Λ₀ : Polynomial ℚ[X] :=
    ∑ j ∈ Finset.range (r + 1), Polynomial.monomial j (cQ j)
  have hcr_eval : ∀ τ : ℍ,
      ((cQ r).map (algebraMap ℚ ℂ)).eval (MO478669P1.mLambda τ) =
        MO478669P1.mLambda τ ^ aMax * (1 - MO478669P1.mLambda τ) ^ bMax := fun τ => by
    have h0 : ∑ s ∈ (Finset.univ : Finset ι).powersetCard 0, ∏ q ∈ s, ψ q τ = 1 := by
      rw [Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty]
    rw [hcQ_eval r le_rfl τ, Nat.sub_self, pow_zero, h0, mul_one, mul_one]
  have hcr_eval_ne : ∀ τ : ℍ,
      ((cQ r).map (algebraMap ℚ ℂ)).eval (MO478669P1.mLambda τ) ≠ 0 := fun τ => by
    rw [hcr_eval τ]
    exact mul_ne_zero (pow_ne_zero _ (MO478669P1.mLambda_ne_zero τ))
      (pow_ne_zero _ (sub_ne_zero.mpr (MO478669P1.mLambda_ne_one τ).symm))
  have hΛ₀_coeff : ∀ j : ℕ, Λ₀.coeff j = if j ≤ r then cQ j else 0 := fun j => by
    simp only [Λ₀, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hj : j ≤ r
    · rw [if_pos hj, Finset.sum_eq_single j
        (fun i _ hi => if_neg hi)
        (fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) h), if_pos rfl]
    · rw [if_neg hj]
      exact Finset.sum_eq_zero fun i hi =>
        if_neg (by have := Finset.mem_range.mp hi; omega)
  have hcrC_ne : (cQ r).map (algebraMap ℚ ℂ) ≠ 0 := fun h =>
    hcr_eval_ne UpperHalfPlane.I (by rw [h, Polynomial.eval_zero])
  have hcr_ne : cQ r ≠ 0 := fun h => hcrC_ne (by rw [h, Polynomial.map_zero])
  have hΛ₀_ne : Λ₀ ≠ 0 := fun h => hcr_ne (by
    have hc := congrArg (fun P : Polynomial (ℚ[X]) => P.coeff r) h
    rwa [hΛ₀_coeff r, if_pos le_rfl, Polynomial.coeff_zero] at hc)
  have hΛ₀C_coeff : ∀ j : ℕ, (MO478669P3.bivMapC Λ₀).coeff j =
      if j ≤ r then (cQ j).map (algebraMap ℚ ℂ) else 0 := fun j => by
    rw [MO478669P3.bivMapC, Polynomial.coeff_map, Polynomial.coe_mapRingHom, hΛ₀_coeff j]
    split_ifs
    · rfl
    · exact Polynomial.map_zero _
  have hΛ₀C_deg : (MO478669P3.bivMapC Λ₀).natDegree = r :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by
        rw [hΛ₀C_coeff j, if_neg (by omega)])
      (by rw [hΛ₀C_coeff r, if_pos le_rfl]; exact hcrC_ne)
  have hΛ₀C_split : ∀ τ : ℍ,
      (MO478669P3.bivMapC Λ₀).map (Polynomial.evalRingHom (MO478669P1.mLambda τ)) =
        Polynomial.C (MO478669P1.mLambda τ ^ aMax * (1 - MO478669P1.mLambda τ) ^ bMax) *
          ∏ q : ι, (Polynomial.X - Polynomial.C (ψ q τ)) := fun τ => by
    rw [vieta_prod_X_sub_C (fun q : ι => ψ q τ), MO478669P3.bivMapC]
    simp only [Λ₀, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.coe_mapRingHom,
      Polynomial.coe_evalRingHom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [hcQ_eval j hjle τ, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, mul_assoc, Finset.mul_sum]
  obtain ⟨g, Λ, hg_ne, hΛ₀_eq, _, hΛC_prim⟩ :=
    MO478669P3.primPart_and_bivMapC_isPrimitive Λ₀ hΛ₀_ne
  have hΛ_ne : Λ ≠ 0 := fun h => hΛ₀_ne (by rw [hΛ₀_eq, h, mul_zero])
  let gC : ℂ[X] := g.map (algebraMap ℚ ℂ)
  have hgC_ne : gC ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℂ).injective).mpr hg_ne
  have hΛ₀C_eq : MO478669P3.bivMapC Λ₀ = Polynomial.C gC * MO478669P3.bivMapC Λ := by
    simp only [MO478669P3.bivMapC, hΛ₀_eq, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.coe_mapRingHom, gC]
  have hΛC_deg : (MO478669P3.bivMapC Λ).natDegree = r := by
    have hd := hΛ₀C_deg
    rw [hΛ₀C_eq, Polynomial.natDegree_C_mul hgC_ne] at hd
    exact hd
  have hlc_prod : gC * (MO478669P3.bivMapC Λ).leadingCoeff = (cQ r).map (algebraMap ℚ ℂ) := by
    have hc := congrArg (fun P : Polynomial (ℂ[X]) => P.coeff r) hΛ₀C_eq
    rw [hΛ₀C_coeff r, if_pos le_rfl, Polynomial.coeff_C_mul] at hc
    rw [Polynomial.leadingCoeff, hΛC_deg, hc]
  have hgC_eval_ne : ∀ τ : ℍ, gC.eval (MO478669P1.mLambda τ) ≠ 0 := fun τ h0 =>
    hcr_eval_ne τ (by rw [← hlc_prod, Polynomial.eval_mul, h0, zero_mul])
  have hΛC_lc_ne : ∀ τ : ℍ,
      (MO478669P3.bivMapC Λ).leadingCoeff.eval (MO478669P1.mLambda τ) ≠ 0 := fun τ h0 =>
    hcr_eval_ne τ (by rw [← hlc_prod, Polynomial.eval_mul, h0, mul_zero])
  refine ⟨Λ, hΛ_ne, hΛC_prim, hΛC_deg, hΛC_lc_ne, fun τ => ?_⟩
  have hsp := hΛ₀C_split τ
  rw [← hcr_eval τ, ← hlc_prod, Polynomial.eval_mul, map_mul, mul_assoc,
    hΛ₀C_eq, Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_evalRingHom] at hsp
  exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (hgC_eval_ne τ)) hsp

/-- Existence and irreducibility of the level-2 modular polynomial `Λ ∈ ℚ[X, Y]` attached to a
primitive `Γ(2)` double coset `primClass D B₀` (`D ≥ 2`). -/
theorem exists_modular_poly {D : ℕ} (hD : 2 ≤ D) {B₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (hB₀ : B₀ ∈ MO478669P2.primClass (D : ℤ) B₀) :
    ∃ Λ : Polynomial ℚ[X],
      Λ ≠ 0 ∧
      (MO478669P3.bivMapC Λ).IsPrimitive ∧
      Irreducible (MO478669P3.bivMapC Λ) ∧
      ∀ τ₁ τ₂ : ℍ,
        MO478669P3.evalBivC (MO478669P3.bivMapC Λ)
          (MO478669P1.mLambda τ₁) (MO478669P1.mLambda τ₂) = 0 ↔
          ∃ M ∈ MO478669P2.primClass (D : ℤ) B₀,
            ∃ hM : 0 < M.det, MO478669P4.actMat M hM τ₁ = τ₂ := by
  have hDpos : 0 < D := by omega
  have hDZ : (0 : ℤ) < (D : ℤ) := by exact_mod_cast hDpos
  let S₀ := MO478669P2.canonParamSet D B₀
  let ι := {q // q ∈ S₀}
  have : Nonempty ι := (MO478669P2.canonParamSet_nonempty hDpos hB₀).to_subtype
  let r : ℕ := Fintype.card ι
  have hq_mem : ∀ q : ι, MO478669P2.canonMat q.1 ∈ MO478669P2.primClass (D : ℤ) B₀ :=
    fun q => MO478669P2.canonMat_mem_primClass hDpos q.2
  have hq_det : ∀ q : ι, (MO478669P2.canonMat q.1).det = (D : ℤ) := fun q => (hq_mem q).1
  have hq_pos : ∀ q : ι, 0 < (MO478669P2.canonMat q.1).det := fun q => by
    rw [hq_det q]; exact hDZ
  let ψ : ι → ℍ → ℂ := fun q τ =>
    MO478669P1.mLambda (MO478669P4.actMat (MO478669P2.canonMat q.1) (hq_pos q) τ)
  let ek : ℕ → ℍ → ℂ := fun k τ =>
    ∑ s ∈ (Finset.univ : Finset ι).powersetCard k, ∏ q ∈ s, ψ q τ
  obtain ⟨ak, bk, Ak, hAk⟩ := exists_hauptmodul_symm hD hB₀ hq_mem hq_det hq_pos
  choose Qk hQk using exists_rat_symm_poly hD B₀ hq_pos ak bk Ak hAk
  let aMax : ℕ := (Finset.range (r + 1)).sup ak
  let bMax : ℕ := (Finset.range (r + 1)).sup bk
  let denomQ : ℕ → ℚ[X] := fun k =>
    Polynomial.X ^ (aMax - ak k) * (1 - Polynomial.X) ^ (bMax - bk k)
  let cQ : ℕ → ℚ[X] := fun j =>
    (-1 : ℚ[X]) ^ (r - j) * denomQ (r - j) * Qk (r - j)
  have hcQ_eval : ∀ (j : ℕ), j ≤ r → ∀ τ : ℍ,
      ((cQ j).map (algebraMap ℚ ℂ)).eval (MO478669P1.mLambda τ) =
        MO478669P1.mLambda τ ^ aMax * (1 - MO478669P1.mLambda τ) ^ bMax *
          ((-1 : ℂ) ^ (r - j) * ek (r - j) τ) := by
    intro j hj τ
    have hmem : r - j ∈ Finset.range (r + 1) := Finset.mem_range.mpr (by omega)
    have ha_le : ak (r - j) ≤ aMax := Finset.le_sup hmem
    have hb_le : bk (r - j) ≤ bMax := Finset.le_sup hmem
    simp only [cQ, denomQ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg,
      Polynomial.map_one, Polynomial.map_sub, Polynomial.map_X, hQk,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one,
      Polynomial.eval_sub, Polynomial.eval_X]
    calc (-1 : ℂ) ^ (r - j) *
          (MO478669P1.mLambda τ ^ (aMax - ak (r - j)) *
            (1 - MO478669P1.mLambda τ) ^ (bMax - bk (r - j))) *
          (Ak (r - j)).eval (MO478669P1.mLambda τ)
        = (-1 : ℂ) ^ (r - j) *
          ((MO478669P1.mLambda τ ^ (aMax - ak (r - j)) * MO478669P1.mLambda τ ^ ak (r - j)) *
            ((1 - MO478669P1.mLambda τ) ^ (bMax - bk (r - j)) *
              (1 - MO478669P1.mLambda τ) ^ bk (r - j))) * ek (r - j) τ := by
            rw [← hAk (r - j) τ]; ring
      _ = MO478669P1.mLambda τ ^ aMax * (1 - MO478669P1.mLambda τ) ^ bMax *
            ((-1 : ℂ) ^ (r - j) * ek (r - j) τ) := by
            rw [← pow_add, ← pow_add, Nat.sub_add_cancel ha_le, Nat.sub_add_cancel hb_le]; ring
  obtain ⟨Λ, hΛ_ne, hΛC_prim, hΛC_deg, hΛC_lc_ne, hΛC_split⟩ :=
    clear_content_split ψ aMax bMax cQ hcQ_eval
  have hΛC_irr : Irreducible (MO478669P3.bivMapC Λ) :=
    MO478669P3B.irreducible_modular_biv (ι := ι) mLambda_mdiff mLambda_eq_iff' hDZ
      (fun q => MO478669P2.canonMat q.1) hq_det
      (fun {q₁ q₂} hne γ hγ heq =>
        hne (Subtype.ext (MO478669P2.canonParam_unique hDpos q₁.2 q₂.2 hγ heq)))
      (fun q₁ q₂ => by
        have h1 : MO478669P2.canonMat q₁.1 ∈
            MO478669P2.primClass (D : ℤ) (MO478669P2.canonMat q₁.1) :=
          ⟨hq_det q₁, (hq_mem q₁).2.1, fun _ _ => rfl⟩
        have h2 : MO478669P2.canonMat q₂.1 ∈
            MO478669P2.primClass (D : ℤ) (MO478669P2.canonMat q₁.1) :=
          ⟨hq_det q₂, (hq_mem q₂).2.1, fun i j =>
            ((hq_mem q₂).2.2 i j).trans ((hq_mem q₁).2.2 i j).symm⟩
        exact (MO478669P2.mem_primClass_iff_doubleCoset hDZ h1 _).mp h2)
      MO478669P4.actMat (fun _ _ _ => rfl) (fun _ hN τ => MO478669P4.actMat_denom_ne_zero hN τ)
      (fun h1 h2 _ τ => MO478669P4.actMat_mul h1 h2 τ)
      (fun γ _ τ => MO478669P4.actMat_sl2 γ τ)
      hΛC_prim hΛC_deg hΛC_lc_ne hΛC_split
  refine ⟨Λ, hΛ_ne, hΛC_prim, hΛC_irr, fun τ₁ τ₂ => ?_⟩
  have hev : MO478669P3.evalBivC (MO478669P3.bivMapC Λ)
      (MO478669P1.mLambda τ₁) (MO478669P1.mLambda τ₂) =
      ((MO478669P3.bivMapC Λ).leadingCoeff.eval (MO478669P1.mLambda τ₁)) *
        ∏ q : ι, (MO478669P1.mLambda τ₂ - ψ q τ₁) := by
    change ((MO478669P3.bivMapC Λ).map
      (Polynomial.evalRingHom (MO478669P1.mLambda τ₁))).eval (MO478669P1.mLambda τ₂) = _
    rw [hΛC_split τ₁, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [hev, mul_eq_zero, or_iff_right (hΛC_lc_ne τ₁), Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨q, _, hsub⟩
    have hm : ψ q τ₁ = MO478669P1.mLambda τ₂ := (sub_eq_zero.mp hsub).symm
    obtain ⟨γ, hγ, hγτ⟩ := (mLambda_eq_iff' _ _).mp hm
    have hγp : 0 < γ.1.det := by rw [γ.2]; exact zero_lt_one
    refine ⟨γ.1 * MO478669P2.canonMat q.1,
      MO478669P2.primClass_mul_Gamma2_left (hq_mem q) hγ,
      by rw [Matrix.det_mul]; exact mul_pos hγp (hq_pos q), ?_⟩
    rw [MO478669P4.actMat_mul hγp (hq_pos q), MO478669P4.actMat_sl2, hγτ]
  · rintro ⟨M, hM, hMp, hMτ⟩
    obtain ⟨p, hp, γ, hγ, hMeq⟩ := MO478669P2.exists_canonParam_of_mem_primClass hDpos hM
    let q : ι := ⟨p, hp⟩
    refine ⟨q, Finset.mem_univ q, sub_eq_zero.mpr ?_⟩
    rw [← hMτ]
    have hγp : 0 < γ.1.det := by rw [γ.2]; exact zero_lt_one
    have hc : MO478669P4.actMat M hMp τ₁ =
        MO478669P4.actMat (γ.1 * MO478669P2.canonMat q.1)
          (by rw [Matrix.det_mul]; exact mul_pos hγp (hq_pos q)) τ₁ := by
      congr 1
    rw [hc, MO478669P4.actMat_mul hγp (hq_pos q), MO478669P4.actMat_sl2, mLambda_gamma2' hγ]

lemma conjSL2_mul (a b : SL(2, ℤ)) :
    MO478669P4.conjSL2 (a * b) = MO478669P4.conjSL2 a * MO478669P4.conjSL2 b := by
  ext i j
  change (MO478669P4.conjSL2 (a * b)).1 i j =
    ((MO478669P4.conjSL2 a).1 * (MO478669P4.conjSL2 b).1) i j
  fin_cases i <;> fin_cases j <;>
    simp [MO478669P4.conjSL2, Matrix.mul_apply] <;> ring

lemma s3Rep_entry_abs_le_one (i : Fin 6) (r c : Fin 2) :
    |(MO478669P2.s3Rep i).1 r c| ≤ 1 := by
  rw [MO478669P2.s3Rep_matrix i]
  fin_cases i <;> fin_cases r <;> fin_cases c <;> simp

lemma conjSL2_s3Rep_inv_entry_abs_le_one (i : Fin 6) (r c : Fin 2) :
    |((MO478669P4.conjSL2 (MO478669P2.s3Rep i))⁻¹ : SL(2, ℤ)).1 r c| ≤ 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  fin_cases r <;> fin_cases c <;>
    simp [MO478669P4.conjSL2, s3Rep_entry_abs_le_one]

end MO478669Main

theorem OMA.solution : type_of% @OMA.S_mo_478669.main := by
  classical
  intro A _ hhyp
  obtain ⟨D, B₀, hD2, hnsq, hnsq4, hB₀, hB₀_sym, hB₀_10, haxis⟩ :=
    MO478669P4.hyp_to_primMat A hhyp
  have hDpos : (0 : ℤ) < (D : ℤ) := by exact_mod_cast (by omega : 0 < D)
  have hB₀_pos : 0 < B₀.det := by rw [hB₀.1]; exact hDpos
  obtain ⟨Λ, hΛ_ne, hΛC_prim, hΛC_irr, hΛ_iff⟩ :=
    MO478669Main.exists_modular_poly hD2 hB₀
  have hproj_eq : OMA.S_mo_478669.geodesicProjection A =
      MO478669P1.mLambda '' {τ : UpperHalfPlane |
        MO478669P4.actMat B₀ hB₀_pos τ = MO478669P4.negConj τ} := by
    change MO478669P1.mLambda '' MO478669P4.geodesicAxis' A = _
    rw [haxis hB₀_pos]
  have hS_inf : (OMA.S_mo_478669.geodesicProjection A).Infinite := by
    rw [hproj_eq]
    exact MO478669P4.image_axis_infinite hB₀_pos hB₀_sym hB₀_10
      MO478669Main.mLambda_mdiff.continuous MO478669Main.mLambda_isolated
  have hS_van : ∀ w ∈ OMA.S_mo_478669.geodesicProjection A,
      MO478669P3.evalBivC (MO478669P3.bivMapC Λ) w (starRingEnd ℂ w) = 0 := by
    rw [hproj_eq]
    rintro _ ⟨τ, hτ, rfl⟩
    rw [← MO478669P1.mLambda_negConj]
    exact (hΛ_iff τ (MO478669P4.negConj τ)).mpr ⟨B₀, hB₀, hB₀_pos, hτ⟩
  obtain ⟨hcurve, hclos⟩ :=
    MO478669P3.realAlgClosureQ_eq_of_irred_biv hΛ_ne hΛC_prim hΛC_irr hS_inf hS_van
  refine ⟨hcurve, ?_⟩
  obtain ⟨X, Y, hXY, hY0, hX3, hXodd⟩ := MO478669P4.pell_solution_exists hD2 hnsq4
  let bnd : ℤ := 20 * (D : ℤ) ^ 2
  let box : Finset ℤ := Finset.Icc (-bnd) bnd
  let raw : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
    (box ×ˢ (box ×ˢ box)).image fun t => !![t.1, t.2.1; t.2.2, t.1]
  let Sred : Finset (Matrix (Fin 2) (Fin 2) ℤ) :=
    raw.filter fun M => M ∈ MO478669P2.primClass (D : ℤ) B₀ ∧ M 0 0 = M 1 1
  let F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
    Sred.attach.image fun M =>
      MO478669P4.pellMat D X Y hXY M.1 (Finset.mem_filter.mp M.2).2.1.1
        (Finset.mem_filter.mp M.2).2.2
  refine ⟨F, ?_, ?_⟩
  · intro B hB
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨MO478669P4.pellMat_mem_Gamma2 D X Y hXY hXodd M.1 _ _,
      MO478669P4.pellMat_isHyperbolic D X Y hXY hX3 M.1 _ _⟩
  · rw [show OMA.S_mo_478669.realAlgClosureQ (OMA.S_mo_478669.geodesicProjection A) =
        {z : ℂ | MO478669P3.evalBivC (MO478669P3.bivMapC Λ) z (starRingEnd ℂ z) = 0}
        from hclos]
    ext z
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or, Set.mem_iUnion]
    constructor
    · rintro ⟨hz, hz0, hz1⟩
      change MO478669P3.evalBivC (MO478669P3.bivMapC Λ) z (starRingEnd ℂ z) = 0 at hz
      obtain ⟨τ, rfl⟩ := MO478669P1.mLambda_surjective hz0 hz1
      rw [← MO478669P1.mLambda_negConj] at hz
      obtain ⟨M, hM, hMpos, hMτ⟩ := (hΛ_iff τ (MO478669P4.negConj τ)).mp hz
      have hp : M 0 0 = M 1 1 := ((MO478669P4.actMat_eq_negConj_iff hMpos τ).mp hMτ).1
      obtain ⟨τ₀, hτ₀⟩ := MO478669P4.exists_point_on_sym_axis hD2 hnsq hM.1 hMpos hp
      obtain ⟨h, hh_fd⟩ := ModularGroup.exists_smul_mem_fd τ₀
      obtain ⟨i, g, hg, h_eq⟩ := MO478669P2.s3Rep_decomp h
      let N : Matrix (Fin 2) (Fin 2) ℤ :=
        (MO478669P4.conjSL2 h).1 * M * (h⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1
      have hNdet : N.det = (D : ℤ) := by
        simp only [N, Matrix.det_mul, (MO478669P4.conjSL2 h).2,
          (h⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).2, hM.1, one_mul, mul_one]
      have hNpos : 0 < N.det := by rw [hNdet]; exact hDpos
      have hN_axis : MO478669P4.actMat N hNpos (h • τ₀) = MO478669P4.negConj (h • τ₀) :=
        (MO478669P4.twisted_conj_actMat hMpos h τ₀).mpr hτ₀
      have hN_bnd : ∀ r c : Fin 2, |N r c| ≤ 5 * (D : ℤ) ^ 2 :=
        MO478669P4.sym_fd_entry_bound hD2 hnsq hNdet hNpos hh_fd hN_axis
      let M' : Matrix (Fin 2) (Fin 2) ℤ :=
        (MO478669P4.conjSL2 g).1 * M * (g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1
      have hM'_prim : M' ∈ MO478669P2.primClass (D : ℤ) B₀ :=
        MO478669P2.primClass_mul_Gamma2_right
          (MO478669P2.primClass_mul_Gamma2_left hM (MO478669P4.conjSL2_mem_Gamma2 hg))
          (inv_mem hg)
      have hM'pos : 0 < M'.det := by rw [hM'_prim.1]; exact hDpos
      have hM'_axis : MO478669P4.actMat M' hM'pos (g • τ) = MO478669P4.negConj (g • τ) :=
        (MO478669P4.twisted_conj_actMat hMpos g τ).mpr hMτ
      have hp' : M' 0 0 = M' 1 1 :=
        ((MO478669P4.actMat_eq_negConj_iff hM'pos (g • τ)).mp hM'_axis).1
      have hM'_eq_N :
          ((MO478669P4.conjSL2 (MO478669P2.s3Rep i))⁻¹ :
            Matrix.SpecialLinearGroup (Fin 2) ℤ).1 * N * (MO478669P2.s3Rep i).1 = M' := by
        dsimp only [N, M']
        rw [h_eq, MO478669Main.conjSL2_mul, mul_inv_rev,
          Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
        calc ((MO478669P4.conjSL2 (MO478669P2.s3Rep i))⁻¹ :
                Matrix.SpecialLinearGroup (Fin 2) ℤ).1 *
              ((MO478669P4.conjSL2 (MO478669P2.s3Rep i)).1 * (MO478669P4.conjSL2 g).1 * M *
                ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 *
                  ((MO478669P2.s3Rep i)⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1)) *
              (MO478669P2.s3Rep i).1
            = (((MO478669P4.conjSL2 (MO478669P2.s3Rep i))⁻¹ *
                MO478669P4.conjSL2 (MO478669P2.s3Rep i) :
                Matrix.SpecialLinearGroup (Fin 2) ℤ).1) *
              ((MO478669P4.conjSL2 g).1 * M * (g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1) *
              (((MO478669P2.s3Rep i)⁻¹ * MO478669P2.s3Rep i :
                Matrix.SpecialLinearGroup (Fin 2) ℤ).1) := by
              simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc]
          _ = (MO478669P4.conjSL2 g).1 * M * (g⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 := by
              simp
      have hM'_bnd : ∀ r c : Fin 2, |M' r c| ≤ bnd := fun r c => by
        rw [← hM'_eq_N]
        have hb := MO478669P4.mul_pm1_entry_bound (by positivity : (0 : ℤ) ≤ 5 * (D : ℤ) ^ 2)
          (MO478669Main.conjSL2_s3Rep_inv_entry_abs_le_one i) hN_bnd
          (MO478669Main.s3Rep_entry_abs_le_one i) r c
        dsimp only [bnd]; linarith
      have hmem_box : ∀ r c : Fin 2, M' r c ∈ box := fun r c =>
        Finset.mem_Icc.mpr (abs_le.mp (hM'_bnd r c))
      have hM'_raw : M' ∈ raw := by
        refine Finset.mem_image.mpr ⟨(M' 0 0, (M' 0 1, M' 1 0)),
          Finset.mem_product.mpr ⟨hmem_box 0 0,
            Finset.mem_product.mpr ⟨hmem_box 0 1, hmem_box 1 0⟩⟩, ?_⟩
        ext r c; fin_cases r <;> fin_cases c <;> simp [hp']
      have hM'_Sred : M' ∈ Sred := Finset.mem_filter.mpr ⟨hM'_raw, hM'_prim, hp'⟩
      let B : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
        MO478669P4.pellMat D X Y hXY M' hM'_prim.1 hp'
      have hBF : B ∈ F := Finset.mem_image.mpr ⟨⟨M', hM'_Sred⟩, Finset.mem_attach _ _, rfl⟩
      refine ⟨B, hBF, g • τ, ?_, MO478669Main.mLambda_gamma2' hg τ⟩
      have hBax := MO478669P4.pellMat_axis D X Y hXY hY0 M' hM'_prim.1 hp' hM'pos
      change g • τ ∈ MO478669P4.geodesicAxis' B
      rw [hBax]; exact hM'_axis
    · rintro ⟨B, hB, τ, hτ, rfl⟩
      obtain ⟨⟨M, hMS⟩, _, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨_, hM_prim, hp⟩ := Finset.mem_filter.mp hMS
      have hMpos : 0 < M.det := by rw [hM_prim.1]; exact hDpos
      have hBax := MO478669P4.pellMat_axis D X Y hXY hY0 M hM_prim.1 hp hMpos
      change τ ∈ MO478669P4.geodesicAxis' _ at hτ
      rw [hBax] at hτ
      refine ⟨?_, MO478669P1.mLambda_ne_zero τ, MO478669P1.mLambda_ne_one τ⟩
      change MO478669P3.evalBivC (MO478669P3.bivMapC Λ)
        (MO478669P1.mLambda τ) (starRingEnd ℂ (MO478669P1.mLambda τ)) = 0
      rw [← MO478669P1.mLambda_negConj]
      exact (hΛ_iff τ (MO478669P4.negConj τ)).mpr ⟨M, hM_prim, hMpos, hτ⟩
