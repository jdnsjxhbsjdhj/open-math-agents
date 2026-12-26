import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp

-- Credit: @bigdegenenergy

/-!
Proves `OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1`:
existence of the weight-1 level-3 hexagonal theta / Eisenstein series `E_{1, χ_{-3}}` on `Γ₁(3)`
with constant term `1` and all higher `q`-expansion coefficients divisible by `3`.

We construct `E₁(τ) = ∑_{(x, y) ∈ ℤ²} q^{x² + x y + y²}` directly from Mathlib's `jacobiTheta`:
  `E₁(τ) = 2 θ(2τ) θ(6τ) - θ(2τ) θ(3τ/2) - θ(τ/2) θ(6τ) + θ(τ/2) θ(3τ/2)`.
From `jacobiTheta_S_smul`, we immediately deduce the exact Fricke involution
  `E₁(-1 / (3τ)) = (-I * √3 * τ) * E₁(τ)`.
Combining this with periodicity `E₁(τ + 1) = E₁(τ)` gives weight-1 invariance under both
`T = !![1, 1; 0, 1]` and `U₃ = !![1, 0; 3, 1]`, which we prove generate `Γ₁(3)` via centered
Euclidean descent. Boundedness at all cusps follows from coset decomposition `Γ₀(3) \ SL(2, ℤ)`
and `norm_jacobiTheta_sub_one_le`. Finally, grouping the lattice sum by `x² + x y + y² = n` gives
the exact `q`-expansion coefficients, and the fixed-point-free order-3 rotation `(x, y) ↦ (-x-y, x)`
proves `3 ∣ c_n` for all `n ≥ 1`.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup Filter
open scoped Classical MatrixGroups ModularForm Real Manifold

/-- The weight-1 hexagonal theta series `E_{1, χ_{-3}}(τ)` written in terms of `jacobiTheta`. -/
noncomputable def E1Fun (τ : ℍ) : ℂ :=
  2 * jacobiTheta (2 * (τ : ℂ)) * jacobiTheta (6 * (τ : ℂ))
    - jacobiTheta (2 * (τ : ℂ)) * jacobiTheta ((3 / 2 : ℂ) * (τ : ℂ))
    - jacobiTheta ((1 / 2 : ℂ) * (τ : ℂ)) * jacobiTheta (6 * (τ : ℂ))
    + jacobiTheta ((1 / 2 : ℂ) * (τ : ℂ)) * jacobiTheta ((3 / 2 : ℂ) * (τ : ℂ))

private lemma im_ofReal_mul {c : ℝ} (hc : 0 < c) (τ : ℍ) :
    0 < ((c : ℂ) * (τ : ℂ)).im := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_pos hc τ.2

private lemma im_affine {c : ℝ} (hc : 0 < c) (b : ℝ) (τ : ℍ) :
    0 < ((c : ℂ) * (τ : ℂ) + (b : ℂ)).im := by
  rw [Complex.add_im, Complex.ofReal_im, add_zero]
  exact im_ofReal_mul hc τ

private lemma mdifferentiable_jacobiTheta_mul {c : ℝ} (hc : 0 < c) :
    MDiff (fun τ : ℍ => jacobiTheta ((c : ℂ) * (τ : ℂ))) := by
  intro τ
  have h1 : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta ((c : ℂ) * z)) (τ : ℂ) :=
    (differentiableAt_jacobiTheta (im_ofReal_mul hc τ)).comp (τ : ℂ)
      ((differentiableAt_const _).mul differentiableAt_id)
  exact h1.mdifferentiableAt.comp τ τ.mdifferentiable_coe

private lemma mdifferentiable_E1Fun : MDiff E1Fun := by
  have h2 : MDiff (fun τ : ℍ => jacobiTheta (2 * (τ : ℂ))) := by
    simpa using mdifferentiable_jacobiTheta_mul (c := 2) (by norm_num)
  have h6 : MDiff (fun τ : ℍ => jacobiTheta (6 * (τ : ℂ))) := by
    simpa using mdifferentiable_jacobiTheta_mul (c := 6) (by norm_num)
  have h32 : MDiff (fun τ : ℍ => jacobiTheta ((3 / 2 : ℂ) * (τ : ℂ))) := by
    simpa using mdifferentiable_jacobiTheta_mul (c := 3 / 2) (by norm_num)
  have h12 : MDiff (fun τ : ℍ => jacobiTheta ((1 / 2 : ℂ) * (τ : ℂ))) := by
    simpa using mdifferentiable_jacobiTheta_mul (c := 1 / 2) (by norm_num)
  exact ((((mdifferentiable_const.mul h2).mul h6).sub (h2.mul h32)).sub (h12.mul h6)).add
    (h12.mul h32)

private lemma jacobiTheta_neg_inv {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta (-z⁻¹) = (-Complex.I * z) ^ (1 / 2 : ℂ) * jacobiTheta z := by
  have h := jacobiTheta_S_smul ⟨z, hz⟩
  rw [UpperHalfPlane.modular_S_smul] at h
  simpa [inv_neg] using h

private lemma ofReal_mul_cpow {a : ℝ} (ha : 0 < a) {u : ℂ} (hu : u ≠ 0) (s : ℂ) :
    ((a : ℂ) * u) ^ s = (a : ℂ) ^ s * u ^ s := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha' hu), Complex.log_ofReal_mul ha hu,
    Complex.ofReal_log ha.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero ha', ← Complex.cpow_def_of_ne_zero hu]

private lemma cpow_half_mul_cpow_half {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (τ : ℍ) :
    (-Complex.I * ((a : ℂ) * (τ : ℂ))) ^ (1 / 2 : ℂ) *
        (-Complex.I * ((b : ℂ) * (τ : ℂ))) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (a * b) : ℝ) : ℂ) * (-Complex.I * (τ : ℂ)) := by
  set u : ℂ := -Complex.I * (τ : ℂ)
  have hu : u ≠ 0 := by
    intro h0
    have hre : u.re = τ.im := by simp [u]
    rw [h0, Complex.zero_re] at hre
    exact ne_of_lt τ.2 hre
  have h1 : -Complex.I * ((a : ℂ) * (τ : ℂ)) = (a : ℂ) * u := by simp [u]; ring
  have h2 : -Complex.I * ((b : ℂ) * (τ : ℂ)) = (b : ℂ) * u := by simp [u]; ring
  rw [h1, h2, ofReal_mul_cpow ha hu, ofReal_mul_cpow hb hu]
  have hu2 : u ^ (1 / 2 : ℂ) * u ^ (1 / 2 : ℂ) = u := by
    rw [← Complex.cpow_add _ _ hu]
    norm_num
  have hab : (a : ℂ) ^ (1 / 2 : ℂ) * (b : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt (a * b) : ℝ) : ℂ) := by
    rw [← Complex.mul_cpow_ofReal_nonneg ha.le hb.le, ← Complex.ofReal_mul,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (mul_pos ha hb).le, ← Real.sqrt_eq_rpow]
  calc (a : ℂ) ^ (1 / 2 : ℂ) * u ^ (1 / 2 : ℂ) * ((b : ℂ) ^ (1 / 2 : ℂ) * u ^ (1 / 2 : ℂ))
      = ((a : ℂ) ^ (1 / 2 : ℂ) * (b : ℂ) ^ (1 / 2 : ℂ)) * (u ^ (1 / 2 : ℂ) * u ^ (1 / 2 : ℂ)) := by
        ring
    _ = ((Real.sqrt (a * b) : ℝ) : ℂ) * u := by rw [hab, hu2]

private noncomputable def fricke3 (τ : ℍ) : ℍ :=
  ModularGroup.S • ⟨3 * (τ : ℂ), by simpa using im_ofReal_mul (c := 3) (by norm_num) τ⟩

private lemma coe_fricke3 (τ : ℍ) : (fricke3 τ : ℂ) = -((3 : ℂ) * (τ : ℂ))⁻¹ := by
  rw [fricke3, UpperHalfPlane.modular_S_smul]
  simp [inv_neg]

private lemma E1Fun_fricke (τ : ℍ) :
    E1Fun (fricke3 τ) = (-Complex.I * (Real.sqrt 3 : ℂ) * (τ : ℂ)) * E1Fun τ := by
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have harg1 : 2 * (fricke3 τ : ℂ) = -(((3 / 2 : ℝ) : ℂ) * (τ : ℂ))⁻¹ := by
    rw [coe_fricke3]; push_cast; field_simp [hτ0]
  have harg2 : 6 * (fricke3 τ : ℂ) = -(((1 / 2 : ℝ) : ℂ) * (τ : ℂ))⁻¹ := by
    rw [coe_fricke3]; push_cast; field_simp [hτ0]; ring
  have harg3 : (1 / 2 : ℂ) * (fricke3 τ : ℂ) = -(((6 : ℝ) : ℂ) * (τ : ℂ))⁻¹ := by
    rw [coe_fricke3]; push_cast; field_simp [hτ0]; ring
  have harg4 : (3 / 2 : ℂ) * (fricke3 τ : ℂ) = -(((2 : ℝ) : ℂ) * (τ : ℂ))⁻¹ := by
    rw [coe_fricke3]; push_cast; field_simp [hτ0]
  have ht1 : jacobiTheta (2 * (fricke3 τ : ℂ)) =
      (-Complex.I * (((3 / 2 : ℝ) : ℂ) * (τ : ℂ))) ^ (1 / 2 : ℂ) *
        jacobiTheta ((3 / 2 : ℂ) * (τ : ℂ)) := by
    rw [harg1, jacobiTheta_neg_inv (im_ofReal_mul (c := 3 / 2) (by norm_num) τ)]
    push_cast; rfl
  have ht2 : jacobiTheta (6 * (fricke3 τ : ℂ)) =
      (-Complex.I * (((1 / 2 : ℝ) : ℂ) * (τ : ℂ))) ^ (1 / 2 : ℂ) *
        jacobiTheta ((1 / 2 : ℂ) * (τ : ℂ)) := by
    rw [harg2, jacobiTheta_neg_inv (im_ofReal_mul (c := 1 / 2) (by norm_num) τ)]
    push_cast; rfl
  have ht3 : jacobiTheta ((1 / 2 : ℂ) * (fricke3 τ : ℂ)) =
      (-Complex.I * (((6 : ℝ) : ℂ) * (τ : ℂ))) ^ (1 / 2 : ℂ) *
        jacobiTheta (6 * (τ : ℂ)) := by
    rw [harg3, jacobiTheta_neg_inv (im_ofReal_mul (c := 6) (by norm_num) τ)]
    push_cast; rfl
  have ht4 : jacobiTheta ((3 / 2 : ℂ) * (fricke3 τ : ℂ)) =
      (-Complex.I * (((2 : ℝ) : ℂ) * (τ : ℂ))) ^ (1 / 2 : ℂ) *
        jacobiTheta (2 * (τ : ℂ)) := by
    rw [harg4, jacobiTheta_neg_inv (im_ofReal_mul (c := 2) (by norm_num) τ)]
    push_cast; rfl
  have hp1 := cpow_half_mul_cpow_half (a := 3 / 2) (b := 1 / 2) (by norm_num) (by norm_num) τ
  have hp2 := cpow_half_mul_cpow_half (a := 3 / 2) (b := 2) (by norm_num) (by norm_num) τ
  have hp3 := cpow_half_mul_cpow_half (a := 6) (b := 1 / 2) (by norm_num) (by norm_num) τ
  have hp4 := cpow_half_mul_cpow_half (a := 6) (b := 2) (by norm_num) (by norm_num) τ
  have hs1 : Real.sqrt ((3 / 2 : ℝ) * (1 / 2)) = Real.sqrt 3 / 2 := by
    rw [show (3 / 2 : ℝ) * (1 / 2) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt ((3 / 2 : ℝ) * 2) = Real.sqrt 3 := by norm_num
  have hs3 : Real.sqrt ((6 : ℝ) * (1 / 2)) = Real.sqrt 3 := by norm_num
  have hs4 : Real.sqrt ((6 : ℝ) * 2) = 2 * Real.sqrt 3 := by
    rw [show (6 : ℝ) * 2 = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [hs1] at hp1
  rw [hs2] at hp2
  rw [hs3] at hp3
  rw [hs4] at hp4
  push_cast at hp1 hp2 hp3 hp4 ht1 ht2 ht3 ht4
  simp only [E1Fun, ht1, ht2, ht3, ht4]
  set T2 := jacobiTheta (2 * (τ : ℂ))
  set T6 := jacobiTheta (6 * (τ : ℂ))
  set T32 := jacobiTheta ((3 / 2 : ℂ) * (τ : ℂ))
  set T12 := jacobiTheta ((1 / 2 : ℂ) * (τ : ℂ))
  linear_combination
    2 * T32 * T12 * hp1 - T32 * T2 * hp2 - T6 * T12 * hp3 + T6 * T2 * hp4

/-- The quadratic form `x² + x y + y²` as a natural number. -/
def hexQ (x y : ℤ) : ℕ := (x ^ 2 + x * y + y ^ 2).toNat

private lemma hexQ_nonneg (x y : ℤ) : 0 ≤ x ^ 2 + x * y + y ^ 2 := by
  nlinarith [sq_nonneg (2 * x + y), sq_nonneg y]

private lemma hexQ_cast (x y : ℤ) : ((hexQ x y : ℕ) : ℤ) = x ^ 2 + x * y + y ^ 2 :=
  Int.toNat_of_nonneg (hexQ_nonneg x y)

private lemma summable_norm_theta_term {z : ℂ} (hz : 0 < z.im) :
    Summable (fun n : ℤ => ‖cexp (π * Complex.I * (n : ℂ) ^ 2 * z)‖) := by
  have h1 : Summable (fun n : ℤ => ‖jacobiTheta₂_term n 0 z‖) := by
    have hlt : rexp (-π * z.im) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hz)
    have hsum_nat : Summable (fun n : ℕ => rexp (-π * z.im) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le hlt
    have hsum_int : Summable (fun n : ℤ => rexp (-π * z.im) ^ n.natAbs) := by
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨by simpa using hsum_nat, by simpa using hsum_nat⟩
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_int
    simpa [jacobiTheta₂_term] using norm_exp_mul_sq_le hz n
  simpa [jacobiTheta₂_term] using h1

private def intEvenOddEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun s := match s with | Sum.inl n => 2 * n | Sum.inr n => 2 * n + 1
  invFun m := if m % 2 = 0 then Sum.inl (m / 2) else Sum.inr ((m - 1) / 2)
  left_inv s := by cases s <;> simp
  right_inv m := by
    by_cases h : m % 2 = 0
    · simp only [if_pos h]; omega
    · simp only [if_neg h]; omega

private lemma hasSum_jacobiTheta_odd {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℤ => cexp (π * Complex.I * ((2 * (n : ℂ) + 1) ^ 2 / 2) * z))
      (jacobiTheta (z / 2) - jacobiTheta (2 * z)) := by
  have hz2 : 0 < (z / 2).im := by
    rw [show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    linarith
  have hsum_all : Summable (fun m : ℤ => cexp (π * Complex.I * (m : ℂ) ^ 2 * (z / 2))) :=
    (summable_norm_theta_term hz2).of_norm
  have hsum_sum : Summable (fun s : ℤ ⊕ ℤ =>
      cexp (π * Complex.I * (intEvenOddEquiv s : ℂ) ^ 2 * (z / 2))) :=
    (intEvenOddEquiv.summable_iff).mpr hsum_all
  have hsum_inl : Summable (fun n : ℤ => cexp (π * Complex.I * (2 * (n : ℂ)) ^ 2 * (z / 2))) := by
    simpa [Function.comp_def, intEvenOddEquiv] using hsum_sum.comp_injective Sum.inl_injective
  have hsum_inr :
      Summable (fun n : ℤ => cexp (π * Complex.I * (2 * (n : ℂ) + 1) ^ 2 * (z / 2))) := by
    simpa [Function.comp_def, intEvenOddEquiv] using hsum_sum.comp_injective Sum.inr_injective
  have hsplit : jacobiTheta (z / 2) =
      (∑' n : ℤ, cexp (π * Complex.I * (2 * (n : ℂ)) ^ 2 * (z / 2))) +
        (∑' n : ℤ, cexp (π * Complex.I * (2 * (n : ℂ) + 1) ^ 2 * (z / 2))) := by
    rw [jacobiTheta, ← intEvenOddEquiv.tsum_eq]
    have hts : HasSum
        (Sum.elim (fun n : ℤ => cexp (π * Complex.I * (2 * (n : ℂ)) ^ 2 * (z / 2)))
          (fun n : ℤ => cexp (π * Complex.I * (2 * (n : ℂ) + 1) ^ 2 * (z / 2))))
        ((∑' n : ℤ, cexp (π * Complex.I * (2 * (n : ℂ)) ^ 2 * (z / 2))) +
          (∑' n : ℤ, cexp (π * Complex.I * (2 * (n : ℂ) + 1) ^ 2 * (z / 2)))) :=
      HasSum.sum (f := Sum.elim _ _) hsum_inl.hasSum hsum_inr.hasSum
    have heq : Sum.elim (fun n : ℤ => cexp (π * Complex.I * (2 * (n : ℂ)) ^ 2 * (z / 2)))
        (fun n : ℤ => cexp (π * Complex.I * (2 * (n : ℂ) + 1) ^ 2 * (z / 2))) =
        (fun s : ℤ ⊕ ℤ => cexp (π * Complex.I * (intEvenOddEquiv s : ℂ) ^ 2 * (z / 2))) := by
      ext s
      cases s <;> simp [intEvenOddEquiv]
    rw [heq] at hts
    exact hts.tsum_eq
  have heven :
      (∑' n : ℤ, cexp (π * Complex.I * (2 * (n : ℂ)) ^ 2 * (z / 2))) = jacobiTheta (2 * z) := by
    rw [jacobiTheta]
    refine tsum_congr fun n => ?_
    congr 1
    ring
  rw [heven] at hsplit
  have hsub : (∑' n : ℤ, cexp (π * Complex.I * (2 * (n : ℂ) + 1) ^ 2 * (z / 2))) =
      jacobiTheta (z / 2) - jacobiTheta (2 * z) := by
    linear_combination -hsplit
  rw [← hsub]
  refine hsum_inr.hasSum.congr_fun fun n => ?_
  congr 1
  ring

private lemma summable_norm_odd_term {z : ℂ} (hz : 0 < z.im) :
    Summable (fun n : ℤ => ‖cexp (π * Complex.I * ((2 * (n : ℂ) + 1) ^ 2 / 2) * z)‖) := by
  have hz2 : 0 < (z / 2).im := by
    rw [show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    linarith
  have hinj : Function.Injective (fun n : ℤ => 2 * n + 1) := by
    intro a b h
    dsimp only at h
    omega
  have h1 := (summable_norm_theta_term hz2).comp_injective hinj
  refine h1.congr fun n => ?_
  simp only [Function.comp_apply]
  congr 2
  push_cast
  ring

private def hexProdEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun s := match s with
    | Sum.inl (u, v) => (u - v, 2 * v)
    | Sum.inr (u, v) => (u - v, 2 * v + 1)
  invFun p :=
    if p.2 % 2 = 0 then Sum.inl (p.1 + p.2 / 2, p.2 / 2)
    else Sum.inr (p.1 + (p.2 - 1) / 2, (p.2 - 1) / 2)
  left_inv s := by
    cases s with
    | inl p => rcases p with ⟨u, v⟩; simp
    | inr p => rcases p with ⟨u, v⟩; simp
  right_inv p := by
    rcases p with ⟨x, y⟩
    by_cases h : y % 2 = 0
    · simp only [if_pos h, Prod.mk.injEq]; omega
    · simp only [if_neg h, Prod.mk.injEq]; omega

private lemma hasSum_E1Fun_lattice (τ : ℍ) :
    HasSum (fun p : ℤ × ℤ => (Function.Periodic.qParam (1 : ℝ) τ) ^ (hexQ p.1 p.2)) (E1Fun τ) := by
  have h2im : 0 < (2 * (τ : ℂ)).im := by simpa using im_ofReal_mul (c := 2) (by norm_num) τ
  have h6im : 0 < (6 * (τ : ℂ)).im := by simpa using im_ofReal_mul (c := 6) (by norm_num) τ
  have h3im : 0 < (3 * (τ : ℂ)).im := by simpa using im_ofReal_mul (c := 3) (by norm_num) τ
  have hq_pow : ∀ (x y : ℤ),
      (Function.Periodic.qParam (1 : ℝ) τ) ^ (hexQ x y) =
        cexp (2 * π * Complex.I * ((x : ℂ) ^ 2 + (x : ℂ) * (y : ℂ) + (y : ℂ) ^ 2) * (τ : ℂ)) := by
    intro x y
    rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    have hc : ((hexQ x y : ℕ) : ℂ) = (x : ℂ) ^ 2 + (x : ℂ) * (y : ℂ) + (y : ℂ) ^ 2 := by
      exact_mod_cast hexQ_cast x y
    rw [hc]
    simp only [Complex.ofReal_one, div_one]
    ring
  have hfact : E1Fun τ =
      jacobiTheta (2 * (τ : ℂ)) * jacobiTheta (6 * (τ : ℂ)) +
        (jacobiTheta ((τ : ℂ) / 2) - jacobiTheta (2 * (τ : ℂ))) *
          (jacobiTheta ((3 * (τ : ℂ)) / 2) - jacobiTheta (6 * (τ : ℂ))) := by
    simp only [E1Fun]
    have h12 : (1 / 2 : ℂ) * (τ : ℂ) = (τ : ℂ) / 2 := by ring
    have h32 : (3 / 2 : ℂ) * (τ : ℂ) = (3 * (τ : ℂ)) / 2 := by ring
    rw [h12, h32]
    ring
  have heven_mul :
      jacobiTheta (2 * (τ : ℂ)) * jacobiTheta (6 * (τ : ℂ)) =
        ∑' p : ℤ × ℤ,
          cexp (π * Complex.I * (p.1 : ℂ) ^ 2 * (2 * (τ : ℂ))) *
            cexp (π * Complex.I * (p.2 : ℂ) ^ 2 * (6 * (τ : ℂ))) := by
    simpa [jacobiTheta] using
      tsum_mul_tsum_of_summable_norm (summable_norm_theta_term h2im) (summable_norm_theta_term h6im)
  have heven_summ :
      Summable (fun p : ℤ × ℤ =>
        cexp (π * Complex.I * (p.1 : ℂ) ^ 2 * (2 * (τ : ℂ))) *
          cexp (π * Complex.I * (p.2 : ℂ) ^ 2 * (6 * (τ : ℂ)))) :=
    ((summable_norm_theta_term h2im).mul_of_nonneg (summable_norm_theta_term h6im)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded (fun p => by rw [norm_mul])
  have hodd1 := hasSum_jacobiTheta_odd (z := (τ : ℂ)) τ.2
  have hodd3 := hasSum_jacobiTheta_odd (z := 3 * (τ : ℂ)) h3im
  have hodd_mul :
      (jacobiTheta ((τ : ℂ) / 2) - jacobiTheta (2 * (τ : ℂ))) *
        (jacobiTheta ((3 * (τ : ℂ)) / 2) - jacobiTheta (6 * (τ : ℂ))) =
        ∑' p : ℤ × ℤ,
          cexp (π * Complex.I * ((2 * (p.1 : ℂ) + 1) ^ 2 / 2) * (τ : ℂ)) *
            cexp (π * Complex.I * ((2 * (p.2 : ℂ) + 1) ^ 2 / 2) * (3 * (τ : ℂ))) := by
    rw [← hodd1.tsum_eq, show (6 : ℂ) * (τ : ℂ) = 2 * (3 * (τ : ℂ)) by ring, ← hodd3.tsum_eq]
    exact tsum_mul_tsum_of_summable_norm (summable_norm_odd_term τ.2) (summable_norm_odd_term h3im)
  have hodd_summ :
      Summable (fun p : ℤ × ℤ =>
        cexp (π * Complex.I * ((2 * (p.1 : ℂ) + 1) ^ 2 / 2) * (τ : ℂ)) *
          cexp (π * Complex.I * ((2 * (p.2 : ℂ) + 1) ^ 2 / 2) * (3 * (τ : ℂ)))) :=
    ((summable_norm_odd_term τ.2).mul_of_nonneg (summable_norm_odd_term h3im)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded (fun p => by rw [norm_mul])
  have hcomb : HasSum
      (Sum.elim
        (fun p : ℤ × ℤ => cexp (π * Complex.I * (p.1 : ℂ) ^ 2 * (2 * (τ : ℂ))) *
          cexp (π * Complex.I * (p.2 : ℂ) ^ 2 * (6 * (τ : ℂ))))
        (fun p : ℤ × ℤ => cexp (π * Complex.I * ((2 * (p.1 : ℂ) + 1) ^ 2 / 2) * (τ : ℂ)) *
          cexp (π * Complex.I * ((2 * (p.2 : ℂ) + 1) ^ 2 / 2) * (3 * (τ : ℂ)))))
      (E1Fun τ) := by
    rw [hfact, heven_mul, hodd_mul]
    exact HasSum.sum (f := Sum.elim _ _) heven_summ.hasSum hodd_summ.hasSum
  rw [← hexProdEquiv.hasSum_iff]
  refine hcomb.congr_fun fun s => ?_
  cases s with
  | inl p =>
    rcases p with ⟨u, v⟩
    simp only [Function.comp_apply, Sum.elim_inl, hexProdEquiv, Equiv.coe_fn_mk, hq_pow,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  | inr p =>
    rcases p with ⟨u, v⟩
    simp only [Function.comp_apply, Sum.elim_inr, hexProdEquiv, Equiv.coe_fn_mk, hq_pow,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Finite set of lattice vectors `(x, y) ∈ ℤ²` with `x² + x y + y² = n`. -/
noncomputable def hexFinset (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter
    (fun p => p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (n : ℤ))

private lemma mem_hexFinset_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ hexFinset n ↔ hexQ p.1 p.2 = n := by
  rcases p with ⟨x, y⟩
  simp only [hexFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩
    have := hexQ_cast x y
    omega
  · intro h
    have hq : x ^ 2 + x * y + y ^ 2 = (n : ℤ) := by
      rw [← hexQ_cast x y, h]
    have hx2 : 3 * x ^ 2 ≤ 4 * (n : ℤ) := by nlinarith [sq_nonneg (x + 2 * y)]
    have hy2 : 3 * y ^ 2 ≤ 4 * (n : ℤ) := by nlinarith [sq_nonneg (2 * x + y)]
    have hx_lo : -(2 * (n : ℤ)) ≤ x := by nlinarith
    have hx_hi : x ≤ 2 * (n : ℤ) := by nlinarith
    have hy_lo : -(2 * (n : ℤ)) ≤ y := by nlinarith
    have hy_hi : y ≤ 2 * (n : ℤ) := by nlinarith
    exact ⟨⟨⟨hx_lo, hx_hi⟩, ⟨hy_lo, hy_hi⟩⟩, hq⟩

private lemma hasSum_E1Fun_qExpansion (τ : ℍ) :
    HasSum (fun n : ℕ => ((hexFinset n).card : ℂ) • (Function.Periodic.qParam (1 : ℝ) τ) ^ n)
      (E1Fun τ) := by
  have hlat := hasSum_E1Fun_lattice τ
  let e : (Σ n : ℕ, {p : ℤ × ℤ // p ∈ hexFinset n}) ≃ ℤ × ℤ := {
    toFun := fun s => s.2.1
    invFun := fun p => ⟨hexQ p.1 p.2, ⟨p, mem_hexFinset_iff.mpr rfl⟩⟩
    left_inv := by
      rintro ⟨n, ⟨p, hp⟩⟩
      have hn : hexQ p.1 p.2 = n := mem_hexFinset_iff.mp hp
      subst hn
      rfl
    right_inv := fun _ => rfl
  }
  have hsig : HasSum (fun s : Σ n : ℕ, {p : ℤ × ℤ // p ∈ hexFinset n} =>
      (Function.Periodic.qParam (1 : ℝ) τ) ^ s.1) (E1Fun τ) := by
    have h1 := (e.hasSum_iff).mpr hlat
    refine h1.congr_fun fun s => ?_
    rcases s with ⟨n, ⟨p, hp⟩⟩
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk, mem_hexFinset_iff.mp hp]
  have hfib : ∀ n : ℕ, HasSum (fun _ : {p : ℤ × ℤ // p ∈ hexFinset n} =>
      (Function.Periodic.qParam (1 : ℝ) τ) ^ n)
      (((hexFinset n).card : ℂ) • (Function.Periodic.qParam (1 : ℝ) τ) ^ n) := by
    intro n
    have := hasSum_fintype (fun _ : {p : ℤ × ℤ // p ∈ hexFinset n} =>
      (Function.Periodic.qParam (1 : ℝ) τ) ^ n)
    simpa [Finset.sum_const, nsmul_eq_mul, smul_eq_mul] using this
  exact hsig.sigma hfib

lemma hexFinset_zero_card : (hexFinset 0).card = 1 := by
  have h : hexFinset 0 = {(0, 0)} := by
    ext ⟨x, y⟩
    simp only [mem_hexFinset_iff, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hq
      have h0 : x ^ 2 + x * y + y ^ 2 = 0 := by
        rw [← hexQ_cast x y, hq]; rfl
      have hy : y = 0 := by nlinarith [sq_nonneg (2 * x + y)]
      have hx : x = 0 := by nlinarith
      exact ⟨hx, hy⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [h, Finset.card_singleton]

private def hexRot (p : ℤ × ℤ) : ℤ × ℤ := (-p.1 - p.2, p.1)

private lemma hexRot_cube (p : ℤ × ℤ) : hexRot (hexRot (hexRot p)) = p := by
  rcases p with ⟨x, y⟩
  simp only [hexRot, Prod.mk.injEq]
  omega

private lemma hexRot_injective : Function.Injective hexRot := by
  intro p q h
  have := congrArg (fun r => hexRot (hexRot r)) h
  simpa [hexRot_cube] using this

private lemma hexRot_preserves_Q (p : ℤ × ℤ) :
    (hexRot p).1 ^ 2 + (hexRot p).1 * (hexRot p).2 + (hexRot p).2 ^ 2 =
      p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
  rcases p with ⟨x, y⟩
  simp only [hexRot]
  ring

private lemma hexRot_ne_self {p : ℤ × ℤ} (hp : p ≠ (0, 0)) : hexRot p ≠ p := by
  rcases p with ⟨x, y⟩
  intro h
  simp only [hexRot, Prod.mk.injEq] at h
  exact hp (Prod.ext (by omega) (by omega))

private lemma hexRot_sq_ne_self {p : ℤ × ℤ} (hp : p ≠ (0, 0)) : hexRot (hexRot p) ≠ p := by
  rcases p with ⟨x, y⟩
  intro h
  simp only [hexRot, Prod.mk.injEq] at h
  exact hp (Prod.ext (by omega) (by omega))

private lemma three_dvd_card_of_rot_closed :
    ∀ (k : ℕ) (s : Finset (ℤ × ℤ)), s.card = k →
      (∀ p ∈ s, p ≠ (0, 0)) →
      (∀ p ∈ s, hexRot p ∈ s) →
      3 ∣ s.card := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s hcard hne hcl
    rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · let t : Finset (ℤ × ℤ) := {p, hexRot p, hexRot (hexRot p)}
      have hp0 : p ≠ (0, 0) := hne p hp
      have h12 : p ≠ hexRot p := (hexRot_ne_self hp0).symm
      have h13 : p ≠ hexRot (hexRot p) := (hexRot_sq_ne_self hp0).symm
      have h23 : hexRot p ≠ hexRot (hexRot p) := fun h => h12 (hexRot_injective h)
      have ht_card : t.card = 3 := by
        simp [t, Finset.card_insert_of_notMem, h12, h13, h23]
      have ht_sub : t ⊆ s := by
        intro q hq
        simp only [t, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact hp
        · exact hcl p hp
        · exact hcl (hexRot p) (hcl p hp)
      have hcl' : ∀ q ∈ s \ t, hexRot q ∈ s \ t := by
        intro q hq
        rw [Finset.mem_sdiff] at hq ⊢
        refine ⟨hcl q hq.1, fun hmem => hq.2 ?_⟩
        simp only [t, Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
        rcases hmem with h1 | h2 | h3
        · right; right
          exact hexRot_injective (by simpa [hexRot_cube] using h1)
        · left
          exact hexRot_injective h2
        · right; left
          exact hexRot_injective h3
      have hne' : ∀ q ∈ s \ t, q ≠ (0, 0) := fun q hq => hne q (Finset.mem_sdiff.mp hq).1
      have hsdiff_card : (s \ t).card + 3 = s.card := by
        rw [← ht_card, Finset.card_sdiff_add_card_eq_card ht_sub]
      have hlt : (s \ t).card < k := by omega
      have hdvd := ih (s \ t).card hlt (s \ t) rfl hne' hcl'
      rw [← hsdiff_card]
      exact dvd_add hdvd (dvd_refl 3)

lemma three_dvd_hexFinset_card {n : ℕ} (hn : 1 ≤ n) : 3 ∣ (hexFinset n).card := by
  refine three_dvd_card_of_rot_closed (hexFinset n).card (hexFinset n) rfl ?_ ?_
  · intro p hp h0
    subst h0
    have hq := mem_hexFinset_iff.mp hp
    simp [hexQ] at hq
    omega
  · intro p hp
    rw [mem_hexFinset_iff] at hp ⊢
    simp only [hexQ, hexRot_preserves_Q]
    exact hp

private lemma denom_SL2Z (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) τ = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
  show (((γ 1 0 : ℤ) : ℝ) : ℂ) * (τ : ℂ) + (((γ 1 1 : ℤ) : ℝ) : ℂ) = _
  simp

private lemma E1Fun_T (τ : ℍ) : E1Fun (ModularGroup.T • τ) = E1Fun τ := by
  have h1 := hasSum_E1Fun_qExpansion (ModularGroup.T • τ)
  have h2 := hasSum_E1Fun_qExpansion τ
  have hq : Function.Periodic.qParam (1 : ℝ) ((ModularGroup.T • τ : ℍ) : ℂ) =
      Function.Periodic.qParam (1 : ℝ) (τ : ℂ) := by
    rw [Function.Periodic.qParam, Function.Periodic.qParam, UpperHalfPlane.modular_T_smul]
    simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one, div_one]
    rw [mul_add, Complex.exp_add, mul_one, Complex.exp_two_pi_mul_I, one_mul]
  simp only [hq] at h1
  exact h1.unique h2

private lemma E1Fun_slash_T : E1Fun ∣[(1 : ℤ)] ModularGroup.T = E1Fun := by
  ext τ
  rw [ModularForm.SL_slash_apply, denom_SL2Z]
  have hT10 : ModularGroup.T 1 0 = 0 := by simp [ModularGroup.T]
  have hT11 : ModularGroup.T 1 1 = 1 := by simp [ModularGroup.T]
  rw [E1Fun_T, hT10, hT11]
  simp

private def U3 : SL(2, ℤ) := ⟨!![1, 0; 3, 1], by decide⟩

private lemma E1Fun_slash_U3 : E1Fun ∣[(1 : ℤ)] U3 = E1Fun := by
  ext τ
  rw [ModularForm.SL_slash_apply, denom_SL2Z]
  have hU10 : U3 1 0 = 3 := by simp [U3]
  have hU11 : U3 1 1 = 1 := by simp [U3]
  rw [hU10, hU11]
  have hden0 : (3 : ℂ) * (τ : ℂ) + 1 ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero U3 τ
    rw [denom_SL2Z, hU10, hU11] at this
    simpa using this
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  set w : ℍ := ModularGroup.T⁻¹ • fricke3 τ
  have hw_coe : (w : ℂ) = -((3 : ℂ) * (τ : ℂ))⁻¹ - 1 := by
    have hw_eq : w = ModularGroup.T ^ (-1 : ℤ) • fricke3 τ := by
      simp only [w, zpow_neg_one]
    rw [hw_eq, UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd, coe_fricke3]
    push_cast
    ring
  have hU_eq : U3 • τ = fricke3 w := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, coe_fricke3, hw_coe]
    have hU00 : U3 0 0 = 1 := by simp [U3]
    have hU01 : U3 0 1 = 0 := by simp [U3]
    simp only [hU00, hU01, hU10, hU11, eq_intCast, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    push_cast
    have hneg0 : (-1 - (τ : ℂ) * 3) ≠ 0 := by
      intro h; apply hden0; linear_combination -h
    have h13 : (1 + (τ : ℂ) * 3) ≠ 0 := by
      intro h; apply hden0; linear_combination h
    have h13_inv : (1 + (τ : ℂ) * 3) * (1 + (τ : ℂ) * 3)⁻¹ = 1 := mul_inv_cancel₀ h13
    simp only [inv_eq_one_div]
    field_simp [hτ0, hden0, hneg0, h13]
    linear_combination -(τ : ℂ) * h13_inv
  have hEw : E1Fun w = E1Fun (fricke3 τ) := by
    have := E1Fun_T w
    simpa [w] using this.symm
  rw [hU_eq, E1Fun_fricke w, hEw, E1Fun_fricke τ, hw_coe]
  have hsq : (-Complex.I * (Real.sqrt 3 : ℂ) * (-((3 : ℂ) * (τ : ℂ))⁻¹ - 1)) *
      (-Complex.I * (Real.sqrt 3 : ℂ) * (τ : ℂ)) = 3 * (τ : ℂ) + 1 := by
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_cast
    calc (-Complex.I * (Real.sqrt 3 : ℂ) * (-((3 : ℂ) * (τ : ℂ))⁻¹ - 1)) *
          (-Complex.I * (Real.sqrt 3 : ℂ) * (τ : ℂ))
        = (Complex.I * Complex.I) * ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) *
            ((-((3 : ℂ) * (τ : ℂ))⁻¹ - 1) * (τ : ℂ)) := by ring
      _ = (-1) * 3 * ((-((3 : ℂ) * (τ : ℂ))⁻¹ - 1) * (τ : ℂ)) := by rw [hI2, h3]
      _ = 3 * (τ : ℂ) + 1 := by field_simp [hτ0]; ring
  simp only [Int.cast_ofNat, Int.cast_one, zpow_neg_one]
  rw [← mul_assoc, hsq]
  field_simp [hden0]

private lemma T_mem_gamma1_three : ModularGroup.T ∈ Gamma1 3 := by
  rw [Gamma1_mem]
  simp [ModularGroup.T]

private lemma U3_mem_gamma1_three : U3 ∈ Gamma1 3 := by
  rw [Gamma1_mem]
  refine ⟨by simp [U3], by simp [U3], ?_⟩
  change ((3 : ℤ) : ZMod 3) = 0
  decide

private lemma U3_inv_eq : U3⁻¹ = ⟨!![1, 0; -3, 1], by decide⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma T_inv_eq : ModularGroup.T⁻¹ = ⟨!![1, -1; 0, 1], by decide⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma S_inv_eq : ModularGroup.S⁻¹ = ⟨!![0, 1; -1, 0], by decide⟩ := by
  apply inv_eq_of_mul_eq_one_right
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma U3_zpow_entries (m : ℤ) :
    (U3 ^ m : SL(2, ℤ)) 0 0 = 1 ∧ (U3 ^ m : SL(2, ℤ)) 0 1 = 0 ∧
      (U3 ^ m : SL(2, ℤ)) 1 0 = 3 * m ∧ (U3 ^ m : SL(2, ℤ)) 1 1 = 1 := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
    have hU : U3 0 0 = 1 ∧ U3 0 1 = 0 ∧ U3 1 0 = 3 ∧ U3 1 1 = 1 := by simp [U3]
    rw [hU.1, hU.2.1, hU.2.2.1, hU.2.2.2]
    refine ⟨by omega, by omega, by omega, by omega⟩
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
    have hUinv : (U3⁻¹ : SL(2, ℤ)) 0 0 = 1 ∧ (U3⁻¹ : SL(2, ℤ)) 0 1 = 0 ∧
        (U3⁻¹ : SL(2, ℤ)) 1 0 = -3 ∧ (U3⁻¹ : SL(2, ℤ)) 1 1 = 1 := by
      rw [U3_inv_eq]; simp
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ih.1, ih.2.1, ih.2.2.1, ih.2.2.2, hUinv.1, hUinv.2.1, hUinv.2.2.1, hUinv.2.2.2]
    refine ⟨by omega, by omega, by omega, by omega⟩

private lemma T_zpow_entries (k : ℤ) :
    (ModularGroup.T ^ k : SL(2, ℤ)) 0 0 = 1 ∧ (ModularGroup.T ^ k : SL(2, ℤ)) 0 1 = k ∧
      (ModularGroup.T ^ k : SL(2, ℤ)) 1 0 = 0 ∧ (ModularGroup.T ^ k : SL(2, ℤ)) 1 1 = 1 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add, zpow_one]
    have hT : ModularGroup.T 0 0 = 1 ∧ ModularGroup.T 0 1 = 1 ∧
        ModularGroup.T 1 0 = 0 ∧ ModularGroup.T 1 1 = 1 := by simp [ModularGroup.T]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ih.1, ih.2.1, ih.2.2.1, ih.2.2.2, hT.1, hT.2.1, hT.2.2.1, hT.2.2.2]
    refine ⟨by omega, by omega, by omega, by omega⟩
  | pred n ih =>
    rw [sub_eq_add_neg, zpow_add, zpow_neg_one]
    have hTinv : (ModularGroup.T⁻¹ : SL(2, ℤ)) 0 0 = 1 ∧ (ModularGroup.T⁻¹ : SL(2, ℤ)) 0 1 = -1 ∧
        (ModularGroup.T⁻¹ : SL(2, ℤ)) 1 0 = 0 ∧ (ModularGroup.T⁻¹ : SL(2, ℤ)) 1 1 = 1 := by
      rw [T_inv_eq]; simp
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
      ih.1, ih.2.1, ih.2.2.1, ih.2.2.2, hTinv.1, hTinv.2.1, hTinv.2.2.1, hTinv.2.2.2]
    refine ⟨by omega, by omega, by omega, by omega⟩

private lemma exists_centered_mul_ne_zero (a d : ℤ) (hd : d ≠ 0) :
    ∃ k : ℤ, 2 * (a + k * d).natAbs ≤ d.natAbs := by
  have hpos : ∀ (x y : ℤ), 0 < y → ∃ k : ℤ, 2 * (x + k * y).natAbs ≤ y.natAbs := by
    intro x y hy
    let q := x / y
    let r := x % y
    have hdiv : x = y * q + r := by
      have : r = x - y * q := Int.emod_def x y
      linarith
    have hr0 : 0 ≤ r := Int.emod_nonneg x hy.ne'
    have hry : r < y := Int.emod_lt_of_pos x hy
    by_cases h2 : 2 * r ≤ y
    · refine ⟨-q, ?_⟩
      have heq : x + (-q) * y = r := by linarith
      rw [heq]; omega
    · refine ⟨-(q + 1), ?_⟩
      have heq : x + (-(q + 1)) * y = r - y := by linarith
      rw [heq]; omega
  rcases lt_or_gt_of_ne hd with hneg | hgt
  · obtain ⟨k, hk⟩ := hpos a (-d) (by omega)
    refine ⟨-k, ?_⟩
    have heq : a + (-k) * d = a + k * (-d) := by ring
    rw [heq]
    simpa [Int.natAbs_neg] using hk
  · exact hpos a d hgt

private lemma gamma1_three_mem_closure :
    ∀ (n : ℕ) (γ : SL(2, ℤ)), γ ∈ Gamma1 3 → (γ 1 0).natAbs = n →
      γ ∈ Subgroup.closure ({ModularGroup.T, U3} : Set SL(2, ℤ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro γ hγ hn
    have hT_mem : ModularGroup.T ∈ Subgroup.closure ({ModularGroup.T, U3} : Set SL(2, ℤ)) :=
      Subgroup.subset_closure (by simp)
    have hU_mem : U3 ∈ Subgroup.closure ({ModularGroup.T, U3} : Set SL(2, ℤ)) :=
      Subgroup.subset_closure (by simp)
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hc0 : γ 1 0 = 0 := Int.natAbs_eq_zero.mp hn
      have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
        have := γ.prop
        rwa [Matrix.det_fin_two] at this
      rw [hc0, mul_zero, sub_zero] at hdet
      have hd1 : (γ 1 1 : ZMod 3) = 1 := ((Gamma1_mem 3 γ).mp hγ).2.1
      have hd_cases : γ 1 1 = 1 ∨ γ 1 1 = -1 := by
        have hdvd : γ 1 1 ∣ 1 := ⟨γ 0 0, by linarith⟩
        exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
      have hd_eq : γ 1 1 = 1 := by
        rcases hd_cases with h1 | hm1
        · exact h1
        · rw [hm1] at hd1
          exfalso
          exact (by decide : ((-1 : ℤ) : ZMod 3) ≠ 1) hd1
      have ha_eq : γ 0 0 = 1 := by nlinarith
      have hγ_eq : γ = ModularGroup.T ^ (γ 0 1) := by
        ext i j
        have hTe := T_zpow_entries (γ 0 1)
        fin_cases i <;> fin_cases j <;> simp [ha_eq, hc0, hd_eq, hTe.1, hTe.2.1, hTe.2.2.1, hTe.2.2.2]
      rw [hγ_eq]
      exact Subgroup.zpow_mem _ hT_mem _
    · have hc_ne : γ 1 0 ≠ 0 := by omega
      obtain ⟨k, hk⟩ := exists_centered_mul_ne_zero (γ 0 0) (γ 1 0) hc_ne
      let γ₁ : SL(2, ℤ) := ModularGroup.T ^ k * γ
      have hγ₁_mem : γ₁ ∈ Gamma1 3 :=
        (Gamma1 3).mul_mem ((Gamma1 3).zpow_mem T_mem_gamma1_three k) hγ
      have hTe := T_zpow_entries k
      have hγ₁_00 : γ₁ 0 0 = γ 0 0 + k * γ 1 0 := by
        simp [γ₁, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          hTe.1, hTe.2.1]
      have hγ₁_10 : γ₁ 1 0 = γ 1 0 := by
        simp [γ₁]
      have ha₁_ne : γ₁ 0 0 ≠ 0 := by
        intro h0
        have ha1 : (γ₁ 0 0 : ZMod 3) = 1 := ((Gamma1_mem 3 γ₁).mp hγ₁_mem).1
        rw [h0, Int.cast_zero] at ha1
        exact zero_ne_one ha1
      obtain ⟨m, hm⟩ := exists_centered_mul_ne_zero (γ₁ 1 0) (3 * γ₁ 0 0) (by omega)
      let γ₂ : SL(2, ℤ) := U3 ^ m * γ₁
      have hγ₂_mem : γ₂ ∈ Gamma1 3 :=
        (Gamma1 3).mul_mem ((Gamma1 3).zpow_mem U3_mem_gamma1_three m) hγ₁_mem
      have hUe := U3_zpow_entries m
      have hγ₂_10 : γ₂ 1 0 = γ₁ 1 0 + m * (3 * γ₁ 0 0) := by
        simp only [γ₂, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          hUe.2.2.1, hUe.2.2.2]
        ring
      have hdec : (γ₂ 1 0).natAbs < n := by
        rw [hγ₂_10]
        have h3a : (3 * γ₁ 0 0).natAbs = 3 * (γ₁ 0 0).natAbs := by
          rw [Int.natAbs_mul]
          rfl
        rw [h3a] at hm
        rw [← hγ₁_00] at hk
        omega
      have hγ₂_cl := ih (γ₂ 1 0).natAbs hdec γ₂ hγ₂_mem rfl
      have hγ_eq : γ = (ModularGroup.T ^ k)⁻¹ * ((U3 ^ m)⁻¹ * γ₂) := by
        simp [γ₂, γ₁]
      rw [hγ_eq]
      exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.zpow_mem _ hT_mem _))
        (Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.zpow_mem _ hU_mem _)) hγ₂_cl)

private lemma E1Fun_slash_gamma1_three (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 3) :
    E1Fun ∣[(1 : ℤ)] γ = E1Fun := by
  let H : Subgroup SL(2, ℤ) := {
    carrier := {g : SL(2, ℤ) | E1Fun ∣[(1 : ℤ)] g = E1Fun}
    one_mem' := by simp
    mul_mem' := fun {a b} ha hb => by
      change E1Fun ∣[(1 : ℤ)] (a * b) = E1Fun
      rw [SlashAction.slash_mul, ha, hb]
    inv_mem' := fun {a} ha => by
      change E1Fun ∣[(1 : ℤ)] a⁻¹ = E1Fun
      have h := congrArg (fun f : ℍ → ℂ => f ∣[(1 : ℤ)] a⁻¹) ha
      simpa [← SlashAction.slash_mul] using h.symm
  }
  have hsub : Subgroup.closure ({ModularGroup.T, U3} : Set SL(2, ℤ)) ≤ H := by
    rw [Subgroup.closure_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · exact E1Fun_slash_T
    · exact E1Fun_slash_U3
  exact hsub (gamma1_three_mem_closure (γ 1 0).natAbs γ hγ rfl)

private lemma E1Fun_slash_neg_one : E1Fun ∣[(1 : ℤ)] (-1 : SL(2, ℤ)) = (-1 : ℂ) • E1Fun := by
  ext τ
  rw [ModularForm.SL_slash_apply, Pi.smul_apply, smul_eq_mul]
  have hsmul : (-1 : SL(2, ℤ)) • τ = τ := by
    apply UpperHalfPlane.ext
    simp
  have hden : UpperHalfPlane.denom (-1 : SL(2, ℤ)) τ = -1 := by
    simp [UpperHalfPlane.denom]
  rw [hsmul, hden]
  norm_num

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · left; rfl
  · right; left; rfl
  · right; right; rfl

private lemma E1Fun_slash_gamma0_three (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 3) :
    E1Fun ∣[(1 : ℤ)] γ = E1Fun ∨ E1Fun ∣[(1 : ℤ)] γ = (-1 : ℂ) • E1Fun := by
  have hc : (γ 1 0 : ZMod 3) = 0 := Gamma0_mem.mp hγ
  have hdet : (γ.1.det : ZMod 3) = 1 := by simp [γ.prop]
  rw [Matrix.det_fin_two] at hdet
  simp only [Int.cast_sub, Int.cast_mul, hc, mul_zero, sub_zero] at hdet
  have hd_ne : (γ 1 1 : ZMod 3) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdet; exact zero_ne_one hdet
  have hd_cases : (γ 1 1 : ZMod 3) = 1 ∨ (γ 1 1 : ZMod 3) = -1 := by
    rcases zmod3_cases (γ 1 1 : ZMod 3) with h0 | h1 | h2
    · exact absurd h0 hd_ne
    · exact Or.inl h1
    · exact Or.inr (by rw [h2]; decide)
  rcases hd_cases with hd1 | hd2
  · left
    have ha1 : (γ 0 0 : ZMod 3) = 1 := by simpa [hd1] using hdet
    exact E1Fun_slash_gamma1_three γ ((Gamma1_mem 3 γ).mpr ⟨ha1, hd1, hc⟩)
  · right
    have ha2 : (γ 0 0 : ZMod 3) = -1 := by
      have := congrArg Neg.neg hdet
      simpa [hd2] using this
    have hmem_neg : -γ ∈ Gamma1 3 := by
      rw [Gamma1_mem]
      refine ⟨?_, ?_, ?_⟩
      · change ((-(γ 0 0) : ℤ) : ZMod 3) = 1; simp [ha2]
      · change ((-(γ 1 1) : ℤ) : ZMod 3) = 1; simp [hd2]
      · change ((-(γ 1 0) : ℤ) : ZMod 3) = 0; simp [hc]
    have hdecomp : γ = (-γ) * (-1 : SL(2, ℤ)) := by simp
    conv_lhs => rw [hdecomp]
    rw [SlashAction.slash_mul, E1Fun_slash_gamma1_three (-γ) hmem_neg, E1Fun_slash_neg_one]

private lemma isBoundedAtImInfty_jacobiTheta_affine {c : ℝ} (hc : 0 < c) (b : ℝ) :
    IsBoundedAtImInfty (fun τ : ℍ => jacobiTheta ((c : ℂ) * (τ : ℂ) + (b : ℂ))) := by
  rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff]
  refine ⟨1 + 2 / (1 - rexp (-π)) * rexp (-π), ?_⟩
  rw [UpperHalfPlane.atImInfty, Filter.eventually_comap, Filter.eventually_atTop]
  refine ⟨1 / c, fun y hy τ hτ => ?_⟩
  have hτ_ge : 1 / c ≤ τ.im := hτ.symm ▸ hy
  set z : ℂ := (c : ℂ) * (τ : ℂ) + (b : ℂ)
  have hzim : z.im = c * τ.im := by
    simp [z, Complex.add_im, Complex.mul_im]
  have hz1 : 1 ≤ z.im := by
    rw [hzim]
    exact (div_le_iff₀' hc).mp hτ_ge
  have hzpos : 0 < z.im := by linarith
  have hbd := norm_jacobiTheta_sub_one_le hzpos
  have hexp_le : rexp (-π * z.im) ≤ rexp (-π) := by
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_pos]
  have hpi_lt : rexp (-π) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  have h1sub_pos : 0 < 1 - rexp (-π) := by linarith
  have h1sub_le : 1 - rexp (-π) ≤ 1 - rexp (-π * z.im) := by linarith
  have hdiv_le : 2 / (1 - rexp (-π * z.im)) * rexp (-π * z.im) ≤
      2 / (1 - rexp (-π)) * rexp (-π) := by
    gcongr
  have htri : ‖jacobiTheta z‖ ≤ 1 + ‖jacobiTheta z - 1‖ := by
    calc ‖jacobiTheta z‖ = ‖(1 : ℂ) + (jacobiTheta z - 1)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖jacobiTheta z - 1‖ := norm_add_le _ _
      _ = 1 + ‖jacobiTheta z - 1‖ := by simp
  simp only [Pi.one_apply, norm_one, mul_one]
  linarith

private lemma isBoundedAtImInfty_E1Fun_affine {c : ℝ} (hc : 0 < c) (b : ℝ) :
    IsBoundedAtImInfty (fun τ : ℍ =>
      E1Fun ⟨(c : ℂ) * (τ : ℂ) + (b : ℂ), im_affine hc b τ⟩) := by
  have h2 := isBoundedAtImInfty_jacobiTheta_affine (c := 2 * c) (by positivity) (2 * b)
  have h6 := isBoundedAtImInfty_jacobiTheta_affine (c := 6 * c) (by positivity) (6 * b)
  have h32 := isBoundedAtImInfty_jacobiTheta_affine (c := 3 / 2 * c) (by positivity) (3 / 2 * b)
  have h12 := isBoundedAtImInfty_jacobiTheta_affine (c := 1 / 2 * c) (by positivity) (1 / 2 * b)
  let S := UpperHalfPlane.boundedAtImInftySubalgebra ℂ
  have hcomb : IsBoundedAtImInfty
      ((((2 : ℂ) • (fun τ : ℍ => jacobiTheta (((2 * c : ℝ) : ℂ) * (τ : ℂ) + ((2 * b : ℝ) : ℂ)))) *
          (fun τ : ℍ => jacobiTheta (((6 * c : ℝ) : ℂ) * (τ : ℂ) + ((6 * b : ℝ) : ℂ))) -
        (fun τ : ℍ => jacobiTheta (((2 * c : ℝ) : ℂ) * (τ : ℂ) + ((2 * b : ℝ) : ℂ))) *
          (fun τ : ℍ => jacobiTheta (((3 / 2 * c : ℝ) : ℂ) * (τ : ℂ) + ((3 / 2 * b : ℝ) : ℂ)))) -
        (fun τ : ℍ => jacobiTheta (((1 / 2 * c : ℝ) : ℂ) * (τ : ℂ) + ((1 / 2 * b : ℝ) : ℂ))) *
          (fun τ : ℍ => jacobiTheta (((6 * c : ℝ) : ℂ) * (τ : ℂ) + ((6 * b : ℝ) : ℂ))) +
        (fun τ : ℍ => jacobiTheta (((1 / 2 * c : ℝ) : ℂ) * (τ : ℂ) + ((1 / 2 * b : ℝ) : ℂ))) *
          (fun τ : ℍ => jacobiTheta (((3 / 2 * c : ℝ) : ℂ) * (τ : ℂ) + ((3 / 2 * b : ℝ) : ℂ)))) :=
    S.add_mem
      (S.sub_mem (S.sub_mem (S.mul_mem (S.smul_mem h2 (2 : ℂ)) h6) (S.mul_mem h2 h32))
        (S.mul_mem h12 h6))
      (S.mul_mem h12 h32)
  have heq : (fun τ : ℍ => E1Fun ⟨(c : ℂ) * (τ : ℂ) + (b : ℂ), im_affine hc b τ⟩) =
      ((((2 : ℂ) • (fun τ : ℍ => jacobiTheta (((2 * c : ℝ) : ℂ) * (τ : ℂ) + ((2 * b : ℝ) : ℂ)))) *
          (fun τ : ℍ => jacobiTheta (((6 * c : ℝ) : ℂ) * (τ : ℂ) + ((6 * b : ℝ) : ℂ))) -
        (fun τ : ℍ => jacobiTheta (((2 * c : ℝ) : ℂ) * (τ : ℂ) + ((2 * b : ℝ) : ℂ))) *
          (fun τ : ℍ => jacobiTheta (((3 / 2 * c : ℝ) : ℂ) * (τ : ℂ) + ((3 / 2 * b : ℝ) : ℂ)))) -
        (fun τ : ℍ => jacobiTheta (((1 / 2 * c : ℝ) : ℂ) * (τ : ℂ) + ((1 / 2 * b : ℝ) : ℂ))) *
          (fun τ : ℍ => jacobiTheta (((6 * c : ℝ) : ℂ) * (τ : ℂ) + ((6 * b : ℝ) : ℂ))) +
        (fun τ : ℍ => jacobiTheta (((1 / 2 * c : ℝ) : ℂ) * (τ : ℂ) + ((1 / 2 * b : ℝ) : ℂ))) *
          (fun τ : ℍ => jacobiTheta (((3 / 2 * c : ℝ) : ℂ) * (τ : ℂ) + ((3 / 2 * b : ℝ) : ℂ)))) := by
    ext τ
    simp only [E1Fun, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring_nf
  rwa [heq]

private lemma isBoundedAtImInfty_E1Fun : IsBoundedAtImInfty E1Fun := by
  have h := isBoundedAtImInfty_E1Fun_affine (c := 1) (by norm_num) 0
  have heq : (fun τ : ℍ => E1Fun ⟨((1 : ℝ) : ℂ) * (τ : ℂ) + ((0 : ℝ) : ℂ),
      im_affine (c := 1) (by norm_num) 0 τ⟩) = E1Fun := by
    ext τ
    congr 1
    apply UpperHalfPlane.ext
    simp
  rwa [heq] at h

private lemma isBoundedAtImInfty_E1Fun_slash_S_T (k : ℤ) :
    IsBoundedAtImInfty (E1Fun ∣[(1 : ℤ)] (ModularGroup.S * ModularGroup.T ^ k)) := by
  have heq : (E1Fun ∣[(1 : ℤ)] (ModularGroup.S * ModularGroup.T ^ k)) =
      (-Complex.I / (Real.sqrt 3 : ℂ)) •
        (fun τ : ℍ => E1Fun ⟨((1 / 3 : ℝ) : ℂ) * (τ : ℂ) + (((k : ℝ) / 3 : ℝ) : ℂ),
          im_affine (c := 1 / 3) (by norm_num) ((k : ℝ) / 3) τ⟩) := by
    ext τ
    rw [SlashAction.slash_mul, ModularForm.SL_slash_apply, ModularForm.SL_slash_apply,
      Pi.smul_apply, smul_eq_mul]
    set τ' : ℍ := ModularGroup.T ^ k • τ
    have hτ' : (τ' : ℂ) = (τ : ℂ) + (k : ℂ) := by
      change ((ModularGroup.T ^ k • τ : ℍ) : ℂ) = (τ : ℂ) + (k : ℂ)
      rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
      push_cast
      ring
    have hdenT : UpperHalfPlane.denom ((ModularGroup.T ^ k : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = 1 := by
      rw [denom_SL2Z]
      have hTe := T_zpow_entries k
      rw [hTe.2.2.1, hTe.2.2.2]
      simp
    have hdenS : UpperHalfPlane.denom ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) τ' = (τ' : ℂ) := by
      rw [denom_SL2Z]
      have hS10 : ModularGroup.S 1 0 = 1 := by simp [ModularGroup.S]
      have hS11 : ModularGroup.S 1 1 = 0 := by simp [ModularGroup.S]
      rw [hS10, hS11]
      simp
    let w : ℍ := ⟨((1 / 3 : ℝ) : ℂ) * (τ : ℂ) + (((k : ℝ) / 3 : ℝ) : ℂ),
      im_affine (c := 1 / 3) (by norm_num) ((k : ℝ) / 3) τ⟩
    have hSw : ModularGroup.S • τ' = fricke3 w := by
      apply UpperHalfPlane.ext
      rw [UpperHalfPlane.modular_S_smul, coe_fricke3]
      have h3w : (3 : ℂ) * (w : ℂ) = (τ' : ℂ) := by
        simp only [w, hτ']
        push_cast
        ring
      rw [h3w]
      simp [inv_neg]
    rw [hSw, E1Fun_fricke w, hdenT, hdenS]
    have hτ'0 : (τ' : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ'
    have h30 : (Real.sqrt 3 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hw3 : (w : ℂ) = (τ' : ℂ) / 3 := by
      simp only [w, hτ']
      push_cast
      ring
    rw [hw3, zpow_neg_one, zpow_neg_one, inv_one, mul_one]
    have hsq3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_cast
    have hcoeff : (-Complex.I * (Real.sqrt 3 : ℂ) * ((τ' : ℂ) / 3)) * (τ' : ℂ)⁻¹ =
        -Complex.I / (Real.sqrt 3 : ℂ) := by
      field_simp [hτ'0, h30]
      rw [show (Real.sqrt 3 : ℂ) ^ 2 = 3 by rw [sq, hsq3]]
    calc (-Complex.I * (Real.sqrt 3 : ℂ) * ((τ' : ℂ) / 3)) * E1Fun w * (τ' : ℂ)⁻¹
        = ((-Complex.I * (Real.sqrt 3 : ℂ) * ((τ' : ℂ) / 3)) * (τ' : ℂ)⁻¹) * E1Fun w := by ring
      _ = (-Complex.I / (Real.sqrt 3 : ℂ)) * E1Fun w := by rw [hcoeff]
  rw [heq]
  exact (isBoundedAtImInfty_E1Fun_affine (c := 1 / 3) (by norm_num) ((k : ℝ) / 3)).const_smul_left _

private lemma E1Fun_bdd_at_SL2Z (g : SL(2, ℤ)) : IsBoundedAtImInfty (E1Fun ∣[(1 : ℤ)] g) := by
  by_cases hc : (g 1 0 : ZMod 3) = 0
  · rcases E1Fun_slash_gamma0_three g hc with h1 | h2
    · rw [h1]; exact isBoundedAtImInfty_E1Fun
    · rw [h2]; exact isBoundedAtImInfty_E1Fun.const_smul_left _
  · have htk : ∃ k : ℤ, ((g 1 1 - k * g 1 0 : ℤ) : ZMod 3) = 0 := by
      have hcases : (g 1 0 : ZMod 3) = 1 ∨ (g 1 0 : ZMod 3) = 2 := by
        rcases zmod3_cases (g 1 0 : ZMod 3) with h0 | h1 | h2
        · exact absurd h0 hc
        · exact Or.inl h1
        · exact Or.inr h2
      rcases hcases with h1 | h2 <;> rcases zmod3_cases (g 1 1 : ZMod 3) with d0 | d1 | d2
      · exact ⟨0, by simp [d0]⟩
      · exact ⟨1, by simp [h1, d1]⟩
      · exact ⟨2, by simp [h1, d2]⟩
      · exact ⟨0, by simp [d0]⟩
      · exact ⟨2, by simp [h2, d1]; decide⟩
      · exact ⟨1, by simp [h2, d2]⟩
    obtain ⟨k, hk⟩ := htk
    let γ : SL(2, ℤ) := g * (ModularGroup.T ^ k)⁻¹ * ModularGroup.S⁻¹
    have hγ_mem : γ ∈ Gamma0 3 := by
      rw [Gamma0_mem]
      have hTe := T_zpow_entries (-k)
      have hTinv : (ModularGroup.T ^ k)⁻¹ = ModularGroup.T ^ (-k) := by rw [zpow_neg]
      have hSinv : (ModularGroup.S⁻¹ : SL(2, ℤ)) 0 0 = 0 ∧ (ModularGroup.S⁻¹ : SL(2, ℤ)) 1 0 = -1 := by
        rw [S_inv_eq]; simp
      have h10 : γ 1 0 = -(g 1 1 - k * g 1 0) := by
        simp only [γ, hTinv, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
          hTe.1, hTe.2.1, hTe.2.2.1, hTe.2.2.2, hSinv.1, hSinv.2]
        ring
      rw [h10, Int.cast_neg, hk, neg_zero]
    have hg_eq : g = γ * (ModularGroup.S * ModularGroup.T ^ k) := by
      simp [γ, mul_assoc]
    rw [hg_eq, SlashAction.slash_mul]
    rcases E1Fun_slash_gamma0_three γ hγ_mem with h1 | h2
    · rw [h1]
      exact isBoundedAtImInfty_E1Fun_slash_S_T k
    · rw [h2, ModularForm.SL_smul_slash]
      exact (isBoundedAtImInfty_E1Fun_slash_S_T k).const_smul_left _

/-- The weight-1 hexagonal theta series packaged as a `ModularForm` on `Γ₁(3)`. -/
noncomputable def E1ModularForm : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1 where
  toFun := E1Fun
  slash_action_eq' g hg := by
    obtain ⟨γ, hγ, rfl⟩ := hg
    exact E1Fun_slash_gamma1_three γ hγ
  holo' := mdifferentiable_E1Fun
  bdd_at_cusps' {c} hc := by
    have hcSL : IsCusp c 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    exact (OnePoint.isBoundedAt_iff_forall_SL2Z hcSL).mpr fun γ _ => E1Fun_bdd_at_SL2Z γ

lemma qExpansion_E1ModularForm_coeff (n : ℕ) :
    (qExpansion 1 E1ModularForm).coeff n = ((hexFinset n).card : ℂ) := by
  have h13 : (1 : ℝ) ∈ ((Gamma1 3).map (mapGL ℝ)).strictPeriods := by
    rw [← strictWidthInfty_Gamma1 3]
    exact Subgroup.strictWidthInfty_mem_strictPeriods _
  exact (ModularFormClass.qExpansion_coeff_unique (f := E1ModularForm)
    zero_lt_one h13 hasSum_E1Fun_qExpansion n).symm

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  refine ⟨OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1.E1ModularForm,
    ?_, ?_⟩
  · rw [OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1.qExpansion_E1ModularForm_coeff,
      OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1.hexFinset_zero_card]
    simp
  · intro n hn
    rw [OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1.qExpansion_E1ModularForm_coeff]
    obtain ⟨m, hm⟩ :=
      OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H1.three_dvd_hexFinset_card hn
    refine ⟨(m : ℤ), ?_⟩
    rw [hm]
    push_cast
    ring
