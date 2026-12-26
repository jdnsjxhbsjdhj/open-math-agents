import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Constructs the weight-1 modular form `E₁(χ_{-3})` on `Γ₁(3)` with quadratic nebentypus `χ_{-3}`
on `Γ₀(3)` and `q`-expansion `∑_{(a,b) ∈ ℤ²} q^{a² + ab + b²} ≡ 1 (mod 3)`, proving
`OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2`.

We realize `E₁(χ_{-3})` explicitly via Jacobi's theta function as
`E₁(τ) = θ(2τ) θ(6τ) + (θ(τ/2) - θ(2τ)) (θ(3τ/2) - θ(6τ))`,
prove the Fricke transformation `E₁(-1/(3τ)) = -i √3 τ E₁(τ)` from `jacobiTheta_S_smul`,
prove the lattice expansion `E₁(τ) = ∑' (a, b) : ℤ × ℤ, q^(a² + ab + b²)` (giving 1-periodicity
and divisibility by `3` of all positive-index coefficients via the fixed-point-free order-3
automorphism `(a, b) ↦ (b, -a - b)`), prove the `Γ₀(3)` transformation with character `χ_{-3}`
using the generators `T`, `V = W₃ T⁻¹ W₃`, and `-I`, and verify boundedness at both cusp orbits.
-/

namespace OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2

open Complex Real UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup Filter Topology
open scoped Classical ModularForm MatrixGroups Manifold

private noncomputable def thetaA (z : ℂ) : ℂ := jacobiTheta (2 * z)

private noncomputable def thetaB (z : ℂ) : ℂ := jacobiTheta (z / 2) - jacobiTheta (2 * z)

private noncomputable def E1Fun (z : ℂ) : ℂ :=
  thetaA z * thetaA (3 * z) + thetaB z * thetaB (3 * z)

private lemma im_mul_pos_real {c : ℝ} (hc : 0 < c) {z : ℂ} (hz : 0 < z.im) :
    0 < ((c : ℂ) * z).im := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_pos hc hz

private lemma cpow_half_ofReal_mul {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w ≠ 0) :
    ((c : ℂ) * w) ^ (1 / 2 : ℂ) = (Real.sqrt c : ℂ) * w ^ (1 / 2 : ℂ) := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hc0 hw), Complex.log_ofReal_mul hc hw,
    add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero hw,
    Complex.ofReal_log hc.le, ← Complex.cpow_def_of_ne_zero hc0]
  congr 1
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow hc.le, Real.sqrt_eq_rpow]

private lemma jacobiTheta_inv_neg {z : ℂ} (hz : 0 < z.im) :
    jacobiTheta (-1 / z) = (-Complex.I * z) ^ (1 / 2 : ℂ) * jacobiTheta z := by
  have h := jacobiTheta_S_smul ⟨z, hz⟩
  rw [UpperHalfPlane.modular_S_smul] at h
  simpa [inv_neg, neg_div, one_div] using h

private lemma E1Fun_fricke (τ : ℍ) :
    E1Fun (-1 / (3 * (τ : ℂ))) = (-Complex.I * (Real.sqrt 3 : ℂ) * (τ : ℂ)) * E1Fun (τ : ℂ) := by
  have hτ : 0 < (τ : ℂ).im := τ.2
  have hτ0 : (τ : ℂ) ≠ 0 := ne_of_apply_ne Complex.im (by simpa using hτ.ne')
  set w : ℂ := -Complex.I * (τ : ℂ) with hw_def
  have hw0 : w ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hτ0
  have hw_sq : w ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ) = w := by
    rw [← Complex.cpow_add _ _ hw0]
    norm_num
  have h1 : jacobiTheta (2 * (-1 / (3 * (τ : ℂ)))) =
      (Real.sqrt (3 / 2) : ℂ) * w ^ (1 / 2 : ℂ) * jacobiTheta (3 * (τ : ℂ) / 2) := by
    have hz : 0 < (((3 / 2 : ℝ) : ℂ) * (τ : ℂ)).im := im_mul_pos_real (by norm_num) hτ
    have heq1 : 2 * (-1 / (3 * (τ : ℂ))) = -1 / (((3 / 2 : ℝ) : ℂ) * (τ : ℂ)) := by
      push_cast; field_simp [hτ0]
    have heq2 : -Complex.I * (((3 / 2 : ℝ) : ℂ) * (τ : ℂ)) = ((3 / 2 : ℝ) : ℂ) * w := by
      rw [hw_def]; ring
    have heq3 : ((3 / 2 : ℝ) : ℂ) * (τ : ℂ) = 3 * (τ : ℂ) / 2 := by push_cast; ring
    rw [heq1, jacobiTheta_inv_neg hz, heq2, cpow_half_ofReal_mul (by norm_num) hw0, heq3]
  have h2 : jacobiTheta (2 * (3 * (-1 / (3 * (τ : ℂ))))) =
      (Real.sqrt (1 / 2) : ℂ) * w ^ (1 / 2 : ℂ) * jacobiTheta ((τ : ℂ) / 2) := by
    have hz : 0 < (((1 / 2 : ℝ) : ℂ) * (τ : ℂ)).im := im_mul_pos_real (by norm_num) hτ
    have heq1 : 2 * (3 * (-1 / (3 * (τ : ℂ)))) = -1 / (((1 / 2 : ℝ) : ℂ) * (τ : ℂ)) := by
      push_cast; field_simp [hτ0]
    have heq2 : -Complex.I * (((1 / 2 : ℝ) : ℂ) * (τ : ℂ)) = ((1 / 2 : ℝ) : ℂ) * w := by
      rw [hw_def]; ring
    have heq3 : ((1 / 2 : ℝ) : ℂ) * (τ : ℂ) = (τ : ℂ) / 2 := by push_cast; ring
    rw [heq1, jacobiTheta_inv_neg hz, heq2, cpow_half_ofReal_mul (by norm_num) hw0, heq3]
  have h3 : jacobiTheta (-1 / (3 * (τ : ℂ)) / 2) =
      (Real.sqrt 6 : ℂ) * w ^ (1 / 2 : ℂ) * jacobiTheta (2 * (3 * (τ : ℂ))) := by
    have hz : 0 < (((6 : ℝ) : ℂ) * (τ : ℂ)).im := im_mul_pos_real (by norm_num) hτ
    have heq1 : -1 / (3 * (τ : ℂ)) / 2 = -1 / (((6 : ℝ) : ℂ) * (τ : ℂ)) := by
      push_cast; field_simp [hτ0]; ring
    have heq2 : -Complex.I * (((6 : ℝ) : ℂ) * (τ : ℂ)) = ((6 : ℝ) : ℂ) * w := by
      rw [hw_def]; ring
    have heq3 : ((6 : ℝ) : ℂ) * (τ : ℂ) = 2 * (3 * (τ : ℂ)) := by push_cast; ring
    rw [heq1, jacobiTheta_inv_neg hz, heq2, cpow_half_ofReal_mul (by norm_num) hw0, heq3]
  have h4 : jacobiTheta (3 * (-1 / (3 * (τ : ℂ))) / 2) =
      (Real.sqrt 2 : ℂ) * w ^ (1 / 2 : ℂ) * jacobiTheta (2 * (τ : ℂ)) := by
    have hz : 0 < (((2 : ℝ) : ℂ) * (τ : ℂ)).im := im_mul_pos_real (by norm_num) hτ
    have heq1 : 3 * (-1 / (3 * (τ : ℂ))) / 2 = -1 / (((2 : ℝ) : ℂ) * (τ : ℂ)) := by
      push_cast; field_simp [hτ0]
    have heq2 : -Complex.I * (((2 : ℝ) : ℂ) * (τ : ℂ)) = ((2 : ℝ) : ℂ) * w := by
      rw [hw_def]; ring
    have heq3 : ((2 : ℝ) : ℂ) * (τ : ℂ) = 2 * (τ : ℂ) := by push_cast; rfl
    rw [heq1, jacobiTheta_inv_neg hz, heq2, cpow_half_ofReal_mul (by norm_num) hw0, heq3]
  have hsqrt6 : Real.sqrt 6 = 2 * Real.sqrt (3 / 2) := by
    have : (6 : ℝ) = 2 ^ 2 * (3 / 2) := by norm_num
    rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsqrt2 : Real.sqrt 2 = 2 * Real.sqrt (1 / 2) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Real.sqrt_nonneg 2, Real.sqrt_nonneg (1 / 2)]
  have hsqrt3 : Real.sqrt (3 / 2) * Real.sqrt (1 / 2) = Real.sqrt 3 / 2 := by
    rw [← Real.sqrt_mul (by norm_num)]
    have : (3 / 2 : ℝ) * (1 / 2) = 3 / 2 ^ 2 := by norm_num
    rw [this, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hA1 : thetaA (-1 / (3 * (τ : ℂ))) =
      (Real.sqrt (3 / 2) : ℂ) * w ^ (1 / 2 : ℂ) * (thetaA (3 * (τ : ℂ)) + thetaB (3 * (τ : ℂ))) := by
    simp only [thetaA, thetaB, add_sub_cancel]
    exact h1
  have hA2 : thetaA (3 * (-1 / (3 * (τ : ℂ)))) =
      (Real.sqrt (1 / 2) : ℂ) * w ^ (1 / 2 : ℂ) * (thetaA (τ : ℂ) + thetaB (τ : ℂ)) := by
    simp only [thetaA, thetaB, add_sub_cancel]
    exact h2
  have hB1 : thetaB (-1 / (3 * (τ : ℂ))) =
      (Real.sqrt (3 / 2) : ℂ) * w ^ (1 / 2 : ℂ) * (thetaA (3 * (τ : ℂ)) - thetaB (3 * (τ : ℂ))) := by
    simp only [thetaB, thetaA]
    rw [h3, h1, hsqrt6]
    push_cast
    ring
  have hB2 : thetaB (3 * (-1 / (3 * (τ : ℂ)))) =
      (Real.sqrt (1 / 2) : ℂ) * w ^ (1 / 2 : ℂ) * (thetaA (τ : ℂ) - thetaB (τ : ℂ)) := by
    simp only [thetaB, thetaA]
    rw [h4, h2, hsqrt2]
    push_cast
    ring
  have hsqrt3_c : (Real.sqrt (3 / 2) : ℂ) * (Real.sqrt (1 / 2) : ℂ) = (Real.sqrt 3 : ℂ) / 2 := by
    exact_mod_cast hsqrt3
  unfold E1Fun
  rw [hA1, hA2, hB1, hB2]
  calc ((Real.sqrt (3 / 2) : ℂ) * w ^ (1 / 2 : ℂ) * (thetaA (3 * (τ : ℂ)) + thetaB (3 * (τ : ℂ)))) *
        ((Real.sqrt (1 / 2) : ℂ) * w ^ (1 / 2 : ℂ) * (thetaA (τ : ℂ) + thetaB (τ : ℂ))) +
      ((Real.sqrt (3 / 2) : ℂ) * w ^ (1 / 2 : ℂ) * (thetaA (3 * (τ : ℂ)) - thetaB (3 * (τ : ℂ)))) *
        ((Real.sqrt (1 / 2) : ℂ) * w ^ (1 / 2 : ℂ) * (thetaA (τ : ℂ) - thetaB (τ : ℂ)))
      = 2 * ((Real.sqrt (3 / 2) : ℂ) * (Real.sqrt (1 / 2) : ℂ)) *
          (w ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ)) *
          (thetaA (τ : ℂ) * thetaA (3 * (τ : ℂ)) + thetaB (τ : ℂ) * thetaB (3 * (τ : ℂ))) := by
        ring
    _ = 2 * ((Real.sqrt 3 : ℂ) / 2) * w *
          (thetaA (τ : ℂ) * thetaA (3 * (τ : ℂ)) + thetaB (τ : ℂ) * thetaB (3 * (τ : ℂ))) := by
        rw [hsqrt3_c, hw_sq]
    _ = (-Complex.I * (Real.sqrt 3 : ℂ) * (τ : ℂ)) *
          (thetaA (τ : ℂ) * thetaA (3 * (τ : ℂ)) + thetaB (τ : ℂ) * thetaB (3 * (τ : ℂ))) := by
        rw [hw_def]; ring

private lemma hasSum_jacobiTheta_int {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun n : ℤ => Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z)) (jacobiTheta z) := by
  have h := hasSum_jacobiTheta₂_term 0 hz
  simpa [jacobiTheta₂_term, jacobiTheta_eq_jacobiTheta₂] using h

private lemma summable_norm_jacobiTheta_int {z : ℂ} (hz : 0 < z.im) :
    Summable (fun n : ℤ => ‖Complex.exp (Real.pi * Complex.I * (n : ℂ) ^ 2 * z)‖) := by
  let y : ℝ := Real.exp (-Real.pi * z.im)
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  have hy1 : y < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hz)
  have hgeom : Summable (fun n : ℕ => y ^ n) := summable_geometric_of_lt_one hy0 hy1
  have hint : Summable (fun n : ℤ => y ^ n.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hgeom, by simpa using hgeom⟩
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_exp_mul_sq_le hz) hint

private lemma hasSum_thetaA {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun m : ℤ => Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) ^ 2 * z)) (thetaA z) := by
  have hz2 : 0 < (2 * z).im := by
    simpa [Complex.mul_im] using mul_pos (two_pos : (0 : ℝ) < 2) hz
  have h := hasSum_jacobiTheta_int hz2
  refine h.congr_fun fun m => ?_
  congr 1; ring

private lemma summable_norm_thetaA {z : ℂ} (hz : 0 < z.im) :
    Summable (fun m : ℤ => ‖Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) ^ 2 * z)‖) := by
  have hz2 : 0 < (2 * z).im := by
    simpa [Complex.mul_im] using mul_pos (two_pos : (0 : ℝ) < 2) hz
  have h := summable_norm_jacobiTheta_int hz2
  refine h.congr fun m => ?_
  congr 2; ring

private def intEquivSum : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | Sum.inl k => 2 * k
    | Sum.inr k => 2 * k + 1
  invFun n := if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr ((n - 1) / 2)
  left_inv := by
    rintro (k | k)
    · simp
    · simp
  right_inv n := by
    dsimp only
    split_ifs with h <;> dsimp only <;> omega

private lemma hasSum_thetaB {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun k : ℤ => Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * (z / 2)))
      (thetaB z) := by
  have hzh : 0 < (z / 2).im := by
    rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, mul_comm]
    exact im_mul_pos_real (by norm_num) hz
  have hall := hasSum_jacobiTheta_int hzh
  have hsum : HasSum (fun s : ℤ ⊕ ℤ =>
      Complex.exp (Real.pi * Complex.I * ((intEquivSum s : ℤ) : ℂ) ^ 2 * (z / 2)))
      (jacobiTheta (z / 2)) :=
    intEquivSum.hasSum_iff.mpr hall
  have heven : HasSum (fun k : ℤ =>
      Complex.exp (Real.pi * Complex.I * ((intEquivSum (Sum.inl k) : ℤ) : ℂ) ^ 2 * (z / 2)))
      (thetaA z) := by
    refine (hasSum_thetaA hz).congr_fun fun k => ?_
    simp only [intEquivSum, Equiv.coe_fn_mk, Int.cast_mul, Int.cast_ofNat]
    congr 1; ring
  have hodd_summable : Summable (fun k : ℤ =>
      Complex.exp (Real.pi * Complex.I * ((intEquivSum (Sum.inr k) : ℤ) : ℂ) ^ 2 * (z / 2))) :=
    hsum.summable.comp_injective Sum.inr_injective
  have hcomb : HasSum (fun s : ℤ ⊕ ℤ =>
      Complex.exp (Real.pi * Complex.I * ((intEquivSum s : ℤ) : ℂ) ^ 2 * (z / 2)))
      (thetaA z + ∑' k : ℤ,
        Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * (z / 2))) :=
    heven.sum hodd_summable.hasSum
  have heq : thetaA z + ∑' k : ℤ,
      Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * (z / 2)) =
      jacobiTheta (z / 2) := hcomb.unique hsum
  have hval : ∑' k : ℤ,
      Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * (z / 2)) = thetaB z := by
    unfold thetaA at heq
    unfold thetaB
    linear_combination heq
  rw [← hval]
  exact hodd_summable.hasSum

private lemma summable_norm_thetaB {z : ℂ} (hz : 0 < z.im) :
    Summable (fun k : ℤ =>
      ‖Complex.exp (Real.pi * Complex.I * ((2 * k + 1 : ℤ) : ℂ) ^ 2 * (z / 2))‖) := by
  have hzh : 0 < (z / 2).im := by
    rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, mul_comm]
    exact im_mul_pos_real (by norm_num) hz
  have hinj : Function.Injective (fun k : ℤ => 2 * k + 1) := by
    intro a b hab
    dsimp only at hab
    omega
  exact (summable_norm_jacobiTheta_int hzh).comp_injective hinj

private def latticeEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (m, k) => (m - k, 2 * k)
    | Sum.inr (m, k) => (m - k, 2 * k + 1)
  invFun p :=
    if p.2 % 2 = 0 then Sum.inl (p.1 + p.2 / 2, p.2 / 2)
    else Sum.inr (p.1 + (p.2 - 1) / 2, (p.2 - 1) / 2)
  left_inv := by
    rintro (⟨m, k⟩ | ⟨m, k⟩)
    · simp
    · simp
  right_inv := by
    rintro ⟨a, b⟩
    dsimp only
    split_ifs with h
    · ext <;> dsimp <;> omega
    · ext <;> dsimp <;> omega

private lemma latticeEquiv_inl (p : ℤ × ℤ) :
    latticeEquiv (Sum.inl p) = (p.1 - p.2, 2 * p.2) := rfl

private lemma latticeEquiv_inr (p : ℤ × ℤ) :
    latticeEquiv (Sum.inr p) = (p.1 - p.2, 2 * p.2 + 1) := rfl

private noncomputable def hexTerm (z : ℂ) (p : ℤ × ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℂ) * z)

private lemma hexTerm_inl (z : ℂ) (p : ℤ × ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) ^ 2 * z) *
      Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) ^ 2 * (3 * z)) =
    hexTerm z (latticeEquiv (Sum.inl p)) := by
  rw [← Complex.exp_add, latticeEquiv_inl, hexTerm]
  congr 1
  push_cast
  ring

private lemma hexTerm_inr (z : ℂ) (p : ℤ × ℤ) :
    Complex.exp (Real.pi * Complex.I * ((2 * p.1 + 1 : ℤ) : ℂ) ^ 2 * (z / 2)) *
      Complex.exp (Real.pi * Complex.I * ((2 * p.2 + 1 : ℤ) : ℂ) ^ 2 * (3 * z / 2)) =
    hexTerm z (latticeEquiv (Sum.inr p)) := by
  rw [← Complex.exp_add, latticeEquiv_inr, hexTerm]
  congr 1
  push_cast
  ring

private lemma hasSum_E1Fun_lattice {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun p : ℤ × ℤ =>
      Complex.exp (2 * Real.pi * Complex.I * ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℂ) * z))
      (E1Fun z) := by
  change HasSum (hexTerm z) (E1Fun z)
  have hz3 : 0 < (3 * z).im := by
    simpa [Complex.mul_im] using mul_pos (by norm_num : (0 : ℝ) < 3) hz
  have hAA_norm : Summable (fun p : ℤ × ℤ =>
      ‖Complex.exp (2 * Real.pi * Complex.I * (p.1 : ℂ) ^ 2 * z) *
        Complex.exp (2 * Real.pi * Complex.I * (p.2 : ℂ) ^ 2 * (3 * z))‖) := by
    simpa only [norm_mul] using
      (summable_norm_thetaA hz).mul_of_nonneg (summable_norm_thetaA hz3)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hAA : HasSum ((hexTerm z ∘ latticeEquiv) ∘ Sum.inl)
      (thetaA z * thetaA (3 * z)) :=
    ((hasSum_thetaA hz).mul (hasSum_thetaA hz3) hAA_norm.of_norm).congr_fun
      (fun p => (hexTerm_inl z p).symm)
  have hBB_norm : Summable (fun p : ℤ × ℤ =>
      ‖Complex.exp (Real.pi * Complex.I * ((2 * p.1 + 1 : ℤ) : ℂ) ^ 2 * (z / 2)) *
        Complex.exp (Real.pi * Complex.I * ((2 * p.2 + 1 : ℤ) : ℂ) ^ 2 * (3 * z / 2))‖) := by
    simpa only [norm_mul] using
      (summable_norm_thetaB hz).mul_of_nonneg (summable_norm_thetaB hz3)
        (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hBB : HasSum ((hexTerm z ∘ latticeEquiv) ∘ Sum.inr)
      (thetaB z * thetaB (3 * z)) :=
    ((hasSum_thetaB hz).mul (hasSum_thetaB hz3) hBB_norm.of_norm).congr_fun
      (fun p => (hexTerm_inr z p).symm)
  have hsum : HasSum (hexTerm z ∘ latticeEquiv) (E1Fun z) :=
    HasSum.sum (f := hexTerm z ∘ latticeEquiv) hAA hBB
  exact latticeEquiv.hasSum_iff.mp hsum

private lemma E1Fun_add_one {z : ℂ} (hz : 0 < z.im) : E1Fun (z + 1) = E1Fun z := by
  have hz1 : 0 < (z + 1).im := by simpa using hz
  have h1 := hasSum_E1Fun_lattice hz1
  have h2 := hasSum_E1Fun_lattice hz
  have hcongr : ∀ p : ℤ × ℤ,
      Complex.exp (2 * Real.pi * Complex.I * ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℂ) * (z + 1)) =
      Complex.exp (2 * Real.pi * Complex.I * ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℂ) * z) := by
    intro p
    set m : ℤ := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2
    rw [mul_add, mul_one, Complex.exp_add]
    have hexp1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨m, by ring⟩
    rw [hexp1, mul_one]
  exact h1.unique (h2.congr_fun fun p => hcongr p)

private lemma quadForm_nonneg (a b : ℤ) : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
  have h : 4 * (a ^ 2 + a * b + b ^ 2) = (2 * a + b) ^ 2 + 3 * b ^ 2 := by ring
  nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]

private lemma quadForm_eq_zero_iff (a b : ℤ) :
    a ^ 2 + a * b + b ^ 2 = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h4 : (2 * a + b) ^ 2 + 3 * b ^ 2 = 0 := by linarith [show 4 * (a ^ 2 + a * b + b ^ 2) = (2 * a + b) ^ 2 + 3 * b ^ 2 by ring]
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    subst hb
    have ha : a = 0 := by nlinarith [sq_nonneg a]
    exact ⟨ha, rfl⟩
  · rintro ⟨rfl, rfl⟩; norm_num

private noncomputable def hexFinset (n : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1) ×ˢ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)).filter
    (fun p => p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (n : ℤ))

private lemma mem_hexFinset_iff {n : ℕ} {p : ℤ × ℤ} :
    p ∈ hexFinset n ↔ p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = (n : ℤ) := by
  simp only [hexFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h
  have h1 : 3 * p.2 ^ 2 ≤ 4 * (n : ℤ) := by
    have : (2 * p.1 + p.2) ^ 2 + 3 * p.2 ^ 2 = 4 * (n : ℤ) := by linarith
    nlinarith [sq_nonneg (2 * p.1 + p.2)]
  have h2 : 3 * p.1 ^ 2 ≤ 4 * (n : ℤ) := by
    have : (2 * p.2 + p.1) ^ 2 + 3 * p.1 ^ 2 = 4 * (n : ℤ) := by linarith
    nlinarith [sq_nonneg (2 * p.2 + p.1)]
  have hn0 : (0 : ℤ) ≤ (n : ℤ) := Int.natCast_nonneg n
  have ha_sq : p.1 ^ 2 ≤ ((n : ℤ) + 1) ^ 2 := by nlinarith
  have hb_sq : p.2 ^ 2 ≤ ((n : ℤ) + 1) ^ 2 := by nlinarith
  constructor <;> constructor <;> nlinarith

private lemma hexFinset_zero_card : (hexFinset 0).card = 1 := by
  have heq : hexFinset 0 = {(0, 0)} := by
    ext p
    simp only [mem_hexFinset_iff, Finset.mem_singleton, Nat.cast_zero, quadForm_eq_zero_iff,
      Prod.ext_iff]
  rw [heq, Finset.card_singleton]

private lemma card_dvd_three_of_order3 {α : Type*} [DecidableEq α] (f : α → α)
    (hf3 : ∀ x, f (f (f x)) = x) (hfix : ∀ x, f x ≠ x) :
    ∀ (s : Finset α), (∀ x ∈ s, f x ∈ s) → 3 ∣ s.card := by
  intro s
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h k ih =>
    intro hinv
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp at hn; subst hn; simp
    · have hfx : f x ∈ s := hinv x hx
      have hffx : f (f x) ∈ s := hinv (f x) hfx
      have hne1 : f x ≠ x := hfix x
      have hne2 : f (f x) ≠ f x := hfix (f x)
      have hne3 : f (f x) ≠ x := by
        intro heq
        have := congrArg f heq
        rw [hf3 x] at this
        exact hne1 this.symm
      let orb : Finset α := {x, f x, f (f x)}
      have horb_sub : orb ⊆ s := by
        intro y hy
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> assumption
      have horb_card : orb.card = 3 := by
        dsimp only [orb]
        rw [Finset.card_insert_of_notMem (by simp [hne1.symm, hne3.symm]),
          Finset.card_insert_of_notMem (by simp [hne2.symm]), Finset.card_singleton]
      let s' : Finset α := s \ orb
      have hs'_inv : ∀ y ∈ s', f y ∈ s' := by
        intro y hy
        rw [Finset.mem_sdiff] at hy ⊢
        refine ⟨hinv y hy.1, fun hfy => hy.2 ?_⟩
        simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hfy ⊢
        rcases hfy with h1 | h2 | h3
        · have := congrArg (fun z => f (f z)) h1
          rw [hf3 y] at this
          exact Or.inr (Or.inr this)
        · have := congrArg (fun z => f (f z)) h2
          rw [hf3 y, hf3 x] at this
          exact Or.inl this
        · have := congrArg (fun z => f (f z)) h3
          rw [hf3 y, hf3 (f x)] at this
          exact Or.inr (Or.inl this)
      have hcard_add : s'.card + orb.card = s.card := Finset.card_sdiff_add_card_eq_card horb_sub
      have hs'_lt : s'.card < k := by omega
      have h3_s' : 3 ∣ s'.card := ih s'.card hs'_lt s' rfl hs'_inv
      omega

private lemma three_dvd_hexFinset_card {n : ℕ} (hn : 1 ≤ n) : 3 ∣ (hexFinset n).card := by
  let rot : ℤ × ℤ → ℤ × ℤ := fun p => (p.2, -p.1 - p.2)
  have hrot3 : ∀ p : ℤ × ℤ, rot (rot (rot p)) = p := by
    intro ⟨a, b⟩; ext <;> dsimp [rot] <;> ring
  have hrot_mem : ∀ p ∈ hexFinset n, rot p ∈ hexFinset n := by
    intro ⟨a, b⟩ hp
    rw [mem_hexFinset_iff] at hp ⊢
    dsimp [rot]
    linarith [show b ^ 2 + b * (-a - b) + (-a - b) ^ 2 = a ^ 2 + a * b + b ^ 2 by ring]
  have hne0 : ∀ p ∈ hexFinset n, p ≠ (0, 0) := by
    intro ⟨a, b⟩ hp h0
    rw [mem_hexFinset_iff] at hp
    simp only [Prod.mk.injEq] at h0
    rcases h0 with ⟨rfl, rfl⟩
    norm_num at hp
    omega
  -- restrict rot to the subtype or define a fixed-point-free extension on ℤ × ℤ
  let rot' : ℤ × ℤ → ℤ × ℤ := fun p =>
    if p = (0, 0) then (0, 0) else rot p
  -- Use subtype `{p // p ∈ hexFinset n}` via `Finset.attach`
  let rotSub : {p : ℤ × ℤ // p ∈ hexFinset n} → {p : ℤ × ℤ // p ∈ hexFinset n} :=
    fun p => ⟨rot p.1, hrot_mem p.1 p.2⟩
  have hsub3 : ∀ p, rotSub (rotSub (rotSub p)) = p := fun p => Subtype.ext (hrot3 p.1)
  have hsub_fix : ∀ p, rotSub p ≠ p := by
    intro ⟨⟨a, b⟩, hp⟩ heq
    have h1 := congrArg (fun x => x.1.1) heq
    have h2 := congrArg (fun x => x.1.2) heq
    dsimp [rotSub, rot] at h1 h2
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    exact hne0 (a, b) hp (Prod.ext ha hb)
  have hcard := card_dvd_three_of_order3 rotSub hsub3 hsub_fix (hexFinset n).attach
    (fun x _ => Finset.mem_attach _ _)
  simpa using hcard

private lemma hasSum_E1Fun_qParam (τ : ℍ) :
    HasSum (fun n : ℕ => ((hexFinset n).card : ℂ) • (Function.Periodic.qParam (1 : ℝ) τ) ^ n)
      (E1Fun (τ : ℂ)) := by
  have hlatt := hasSum_E1Fun_lattice τ.2
  let Q : ℤ × ℤ → ℕ := fun p => (p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2).toNat
  have hfib := hlatt.tsum_fiberwise Q
  refine hfib.congr_fun fun n => ?_
  have hset : Q ⁻¹' {n} = (hexFinset n : Set (ℤ × ℤ)) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, mem_hexFinset_iff, Q]
    constructor
    · intro h
      have hnn := quadForm_nonneg p.1 p.2
      omega
    · intro h
      rw [h]
      exact Int.toNat_natCast n
  have hterm : ∀ p : Q ⁻¹' {n},
      Complex.exp (2 * Real.pi * Complex.I * ((p.1.1 ^ 2 + p.1.1 * p.1.2 + p.1.2 ^ 2 : ℤ) : ℂ) * (τ : ℂ)) =
        (Function.Periodic.qParam (1 : ℝ) τ) ^ n := by
    rintro ⟨p, hp⟩
    rw [hset, Finset.mem_coe, mem_hexFinset_iff] at hp
    rw [hp, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    simp only [Complex.ofReal_one, div_one, Int.cast_natCast]
    ring
  rw [tsum_congr hterm]
  have heq_tsum : (∑' _ : Q ⁻¹' {n}, (Function.Periodic.qParam (1 : ℝ) τ) ^ n) =
      ∑' _ : (hexFinset n : Set (ℤ × ℤ)), (Function.Periodic.qParam (1 : ℝ) τ) ^ n :=
    (Equiv.setCongr hset).tsum_eq (fun _ => (Function.Periodic.qParam (1 : ℝ) τ) ^ n)
  rw [heq_tsum, tsum_fintype (L := .unconditional _), Finset.sum_const, Finset.card_univ]
  simp only [Finset.coe_sort_coe, Fintype.card_coe, nsmul_eq_mul, smul_eq_mul]

private def matV : SL(2, ℤ) :=
  ⟨!![1, 0; 3, 1], by decide⟩

private lemma matV_mem_Gamma0 : matV ∈ Gamma0 3 := by
  rw [Gamma0_mem]
  decide

private lemma denom_SL_int (γ : SL(2, ℤ)) (τ : ℍ) :
    UpperHalfPlane.denom (mapGL ℝ γ) τ = (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private lemma E1Fun_slash_T (τ : ℍ) :
    ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ ModularGroup.T) τ = E1Fun τ := by
  change ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] ModularGroup.T) τ = E1Fun τ
  rw [ModularForm.SL_slash_def]
  dsimp only
  have hden : UpperHalfPlane.denom (mapGL ℝ ModularGroup.T) τ = 1 := by
    rw [denom_SL_int]; simp [ModularGroup.T]
  have hsmul : (ModularGroup.T • τ : ℍ) = (1 : ℝ) +ᵥ τ := UpperHalfPlane.modular_T_smul τ
  change E1Fun (ModularGroup.T • τ : ℍ) * UpperHalfPlane.denom (mapGL ℝ ModularGroup.T) τ ^ (-(1 : ℤ)) = E1Fun τ
  rw [hden, one_zpow, mul_one, hsmul, UpperHalfPlane.coe_vadd, Complex.ofReal_one, add_comm]
  exact E1Fun_add_one τ.2

private lemma E1Fun_slash_neg_one (τ : ℍ) :
    ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ (-1 : SL(2, ℤ))) τ = -E1Fun τ := by
  change ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] (-1 : SL(2, ℤ))) τ = -E1Fun τ
  rw [ModularForm.SL_slash_def]
  dsimp only
  have hden : UpperHalfPlane.denom (mapGL ℝ (-1 : SL(2, ℤ))) τ = -1 := by
    rw [denom_SL_int]; simp
  have hsmul : ((-1 : SL(2, ℤ)) • τ : ℍ) = τ := by
    ext
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  change E1Fun ((-1 : SL(2, ℤ)) • τ : ℍ) * UpperHalfPlane.denom (mapGL ℝ (-1 : SL(2, ℤ))) τ ^ (-(1 : ℤ)) = -E1Fun τ
  rw [hden, hsmul]
  norm_num

private lemma E1Fun_slash_V (τ : ℍ) :
    ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ matV) τ = E1Fun τ := by
  change ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] matV) τ = E1Fun τ
  rw [ModularForm.SL_slash_def]
  dsimp only
  have hden : UpperHalfPlane.denom (mapGL ℝ matV) τ = 3 * (τ : ℂ) + 1 := by
    rw [denom_SL_int]; simp [matV]
  have hden0 : 3 * (τ : ℂ) + 1 ≠ 0 := by
    rw [← hden]
    exact UpperHalfPlane.denom_ne_zero (mapGL ℝ matV) τ
  have hτ0 : (τ : ℂ) ≠ 0 := ne_of_apply_ne Complex.im (by simpa using τ.2.ne')
  have hsmul_coe : ((matV • τ : ℍ) : ℂ) = (τ : ℂ) / (3 * (τ : ℂ) + 1) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [matV]
  change E1Fun (matV • τ : ℍ) * UpperHalfPlane.denom (mapGL ℝ matV) τ ^ (-(1 : ℤ)) = E1Fun τ
  rw [hsmul_coe, hden]
  have him_w : 0 < (-1 / (3 * (τ : ℂ))).im := by
    have h3τ : 0 < (3 * (τ : ℂ)).im := im_mul_pos_real (by norm_num) τ.2
    have hns : 0 < Complex.normSq (3 * (τ : ℂ)) :=
      Complex.normSq_pos.mpr (ne_of_apply_ne Complex.im (by simpa using h3τ.ne'))
    rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
    exact div_pos h3τ hns
  let τ' : ℍ := ⟨-1 / (3 * (τ : ℂ)) - 1, by simpa using him_w⟩
  have hV_eq : (τ : ℂ) / (3 * (τ : ℂ) + 1) = -1 / (3 * (τ' : ℂ)) := by
    change (τ : ℂ) / (3 * (τ : ℂ) + 1) = -1 / (3 * (-1 / (3 * (τ : ℂ)) - 1))
    have hneg0 : -1 - 3 * (τ : ℂ) ≠ 0 := by
      intro h; apply hden0; linear_combination -h
    have h3 : 3 * (-1 / (3 * (τ : ℂ)) - 1) = (-1 - 3 * (τ : ℂ)) / (τ : ℂ) := by
      field_simp [hτ0]
    rw [h3, div_div_eq_mul_div, div_eq_div_iff hden0 hneg0]
    ring
  rw [hV_eq, E1Fun_fricke τ']
  have hper : E1Fun (τ' : ℂ) = E1Fun (-1 / (3 * (τ : ℂ))) := by
    have hadd := E1Fun_add_one τ'.2
    have heq : (τ' : ℂ) + 1 = -1 / (3 * (τ : ℂ)) := by
      change -1 / (3 * (τ : ℂ)) - 1 + 1 = -1 / (3 * (τ : ℂ))
      ring
    rw [heq] at hadd
    exact hadd.symm
  rw [hper, E1Fun_fricke τ]
  have hsqrt3_sq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hcoeff : (-Complex.I * (Real.sqrt 3 : ℂ) * (τ' : ℂ)) *
      (-Complex.I * (Real.sqrt 3 : ℂ) * (τ : ℂ)) = 3 * (τ : ℂ) + 1 := by
    calc (-Complex.I * (Real.sqrt 3 : ℂ) * (τ' : ℂ)) * (-Complex.I * (Real.sqrt 3 : ℂ) * (τ : ℂ))
        = (Complex.I * Complex.I) * ((Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ)) * ((τ' : ℂ) * (τ : ℂ)) := by ring
      _ = (-1) * 3 * ((-1 / (3 * (τ : ℂ)) - 1) * (τ : ℂ)) := by
          rw [Complex.I_mul_I, hsqrt3_sq]
      _ = 3 * (τ : ℂ) + 1 := by field_simp [hτ0]; ring
  calc (-Complex.I * (Real.sqrt 3 : ℂ) * (τ' : ℂ)) *
        ((-Complex.I * (Real.sqrt 3 : ℂ) * (τ : ℂ)) * E1Fun (τ : ℂ)) * (3 * (τ : ℂ) + 1) ^ (-(1 : ℤ))
      = ((-Complex.I * (Real.sqrt 3 : ℂ) * (τ' : ℂ)) *
          (-Complex.I * (Real.sqrt 3 : ℂ) * (τ : ℂ))) *
          (3 * (τ : ℂ) + 1)⁻¹ * E1Fun (τ : ℂ) := by rw [zpow_neg_one]; ring
    _ = (3 * (τ : ℂ) + 1) * (3 * (τ : ℂ) + 1)⁻¹ * E1Fun (τ : ℂ) := by rw [hcoeff]
    _ = E1Fun (τ : ℂ) := by rw [mul_inv_cancel₀ hden0, one_mul]

private lemma chi3_mul_Gamma0 {A B : SL(2, ℤ)} (hA : A ∈ Gamma0 3) (hB : B ∈ Gamma0 3) :
    (if ((A * B) 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) =
      (if (A 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) *
        (if (B 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) := by
  have hA10 : (3 : ℤ) ∣ A 1 0 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hA; exact_mod_cast hA
  have hB10 : (3 : ℤ) ∣ B 1 0 := by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hB; exact_mod_cast hB
  have hdetA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have := A.2; rw [Matrix.det_fin_two] at this; exact this
  have hdetB : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    have := B.2; rw [Matrix.det_fin_two] at this; exact this
  have hAB : (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
    simpa [Matrix.SpecialLinearGroup.coe_mul] using (Matrix.two_mul_expl A.1 B.1).2.2.2
  obtain ⟨cA, hcA⟩ := hA10
  obtain ⟨cB, hcB⟩ := hB10
  have hA11 : A 1 1 % 3 = 1 ∨ A 1 1 % 3 = 2 := by
    have hnd : ¬ ((3 : ℤ) ∣ A 1 1) := by
      rintro ⟨k, hk⟩
      have h31 : (3 : ℤ) ∣ 1 := ⟨A 0 0 * k - A 0 1 * cA, by rw [hk, hcA] at hdetA; linarith⟩
      omega
    omega
  have hB11 : B 1 1 % 3 = 1 ∨ B 1 1 % 3 = 2 := by
    have hnd : ¬ ((3 : ℤ) ∣ B 1 1) := by
      rintro ⟨k, hk⟩
      have h31 : (3 : ℤ) ∣ 1 := ⟨B 0 0 * k - B 0 1 * cB, by rw [hk, hcB] at hdetB; linarith⟩
      omega
    omega
  rw [hAB, hcA]
  obtain ⟨qA, hqA⟩ : ∃ qA : ℤ, A 1 1 = 3 * qA + A 1 1 % 3 := ⟨A 1 1 / 3, by omega⟩
  obtain ⟨qB, hqB⟩ : ∃ qB : ℤ, B 1 1 = 3 * qB + B 1 1 % 3 := ⟨B 1 1 / 3, by omega⟩
  rcases hA11 with h1 | h1 <;> rcases hB11 with h2 | h2
  · have hmod : (3 * cA * B 0 1 + A 1 1 * B 1 1) % 3 = 1 := by
      rw [hqA, hqB, h1, h2]
      have : 3 * cA * B 0 1 + (3 * qA + 1) * (3 * qB + 1) =
          3 * (cA * B 0 1 + 3 * qA * qB + qA + qB) + 1 := by ring
      omega
    simp [h1, h2, hmod]
  · have hmod : (3 * cA * B 0 1 + A 1 1 * B 1 1) % 3 = 2 := by
      rw [hqA, hqB, h1, h2]
      have : 3 * cA * B 0 1 + (3 * qA + 1) * (3 * qB + 2) =
          3 * (cA * B 0 1 + 3 * qA * qB + 2 * qA + qB) + 2 := by ring
      omega
    simp [h1, h2, hmod]
  · have hmod : (3 * cA * B 0 1 + A 1 1 * B 1 1) % 3 = 2 := by
      rw [hqA, hqB, h1, h2]
      have : 3 * cA * B 0 1 + (3 * qA + 2) * (3 * qB + 1) =
          3 * (cA * B 0 1 + 3 * qA * qB + qA + 2 * qB) + 2 := by ring
      omega
    simp [h1, h2, hmod]
  · have hmod : (3 * cA * B 0 1 + A 1 1 * B 1 1) % 3 = 1 := by
      rw [hqA, hqB, h1, h2]
      have : 3 * cA * B 0 1 + (3 * qA + 2) * (3 * qB + 2) =
          3 * (cA * B 0 1 + 3 * qA * qB + 2 * qA + 2 * qB + 1) + 1 := by ring
      omega
    simp [h1, h2, hmod]

private lemma exists_balanced_rem (a d : ℤ) (hd : d ≠ 0) :
    ∃ k : ℤ, 2 * |a + k * d| ≤ |d| := by
  have hd_pos : 0 < |d| := abs_pos.mpr hd
  let r : ℤ := a % |d|
  have hr0 : 0 ≤ r := Int.emod_nonneg a (ne_of_gt hd_pos)
  have hrl : r < |d| := Int.emod_lt_of_pos a hd_pos
  have hdiv : a = |d| * (a / |d|) + r := (Int.mul_ediv_add_emod a |d|).symm
  rcases le_or_gt (2 * r) |d| with hle | hgt
  · rcases le_or_gt 0 d with hd0 | hd0
    · refine ⟨-(a / |d|), ?_⟩
      rw [abs_of_nonneg hd0] at hdiv hle ⊢
      have heq : a + -(a / d) * d = r := by linarith
      rw [heq, abs_of_nonneg hr0]; exact hle
    · refine ⟨a / |d|, ?_⟩
      rw [abs_of_neg hd0] at hdiv hle ⊢
      have heq : a + (a / (-d)) * d = r := by linarith
      rw [heq, abs_of_nonneg hr0]; exact hle
  · rcases le_or_gt 0 d with hd0 | hd0
    · refine ⟨-(a / |d|) - 1, ?_⟩
      rw [abs_of_nonneg hd0] at hdiv hgt hrl ⊢
      have heq : a + (-(a / d) - 1) * d = r - d := by linarith
      rw [heq, abs_of_neg (by linarith)]; linarith
    · refine ⟨a / |d| + 1, ?_⟩
      rw [abs_of_neg hd0] at hdiv hgt hrl ⊢
      have heq : a + (a / (-d) + 1) * d = r + d := by linarith
      rw [heq, abs_of_neg (by linarith)]; linarith

private lemma matV_zpow_apply (k : ℤ) :
    (matV ^ k : SL(2, ℤ)).1 = !![1, 0; 3 * k, 1] := by
  have hnat : ∀ n : ℕ, (matV ^ n : SL(2, ℤ)).1 = !![1, 0; 3 * (n : ℤ), 1] := by
    intro n
    induction n with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
      ext i j; fin_cases i <;> fin_cases j <;> simp [matV, Matrix.mul_apply] <;> ring
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    have hinv : (matV ^ (n + 1) : SL(2, ℤ))⁻¹.1 = !![1, 0; -(3 * ((n + 1 : ℕ) : ℤ)), 1] := by
      have hmul : (matV ^ (n + 1) : SL(2, ℤ)).1 * !![1, 0; -(3 * ((n + 1 : ℕ) : ℤ)), 1] = 1 := by
        rw [hnat (n + 1)]
        ext i j; fin_cases i <;> fin_cases j <;> (simp [Matrix.mul_apply]; try ring)
      have hEq : (matV ^ (n + 1) : SL(2, ℤ)) * ⟨!![1, 0; -(3 * ((n + 1 : ℕ) : ℤ)), 1], by
          rw [Matrix.det_fin_two]
          simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
          norm_num⟩ = 1 := by
        ext i j; exact congr_fun₂ hmul i j
      have hInvEq := inv_eq_of_mul_eq_one_right hEq
      rw [hInvEq]
    rw [hinv]
    ext i j
    fin_cases i <;> fin_cases j <;> (simp [Int.negSucc_eq]; try ring)

private lemma E1Fun_slash_Gamma0 (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 3) :
    ∀ τ : ℍ, ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ γ) τ =
      (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * E1Fun τ := by
  let P : SL(2, ℤ) → Prop := fun A =>
    A ∈ Gamma0 3 ∧
      ∀ τ : ℍ, ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ A) τ =
        (if (A 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) * E1Fun τ
  have hP_one : P 1 := by
    refine ⟨(Gamma0 3).one_mem, fun τ => ?_⟩
    simp [SlashAction.slash_one]
  have hP_mul : ∀ {A B : SL(2, ℤ)}, P A → P B → P (A * B) := by
    rintro A B ⟨hA0, hA⟩ ⟨hB0, hB⟩
    refine ⟨(Gamma0 3).mul_mem hA0 hB0, fun τ => ?_⟩
    rw [map_mul, SlashAction.slash_mul]
    have hAfun : ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ A) =
        (if (A 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) • (fun z : ℍ => E1Fun z) := by
      ext z; exact hA z
    rw [hAfun, ModularForm.smul_slash]
    have hσ : (UpperHalfPlane.σ (mapGL ℝ B)) (if (A 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) =
        (if (A 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) := by
      simp [UpperHalfPlane.σ, Matrix.SpecialLinearGroup.det_mapGL]
    rw [Pi.smul_apply, smul_eq_mul, hσ, hB τ, ← mul_assoc, chi3_mul_Gamma0 hA0 hB0]
  have hP_inv : ∀ {A : SL(2, ℤ)}, P A → P A⁻¹ := by
    rintro A ⟨hA0, hA⟩
    refine ⟨(Gamma0 3).inv_mem hA0, fun τ => ?_⟩
    set c : ℂ := if (A 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1 with hc_def
    have hc_sq : c * c = 1 := by rw [hc_def]; split_ifs <;> norm_num
    have hAfun : ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ A) = c • (fun z : ℍ => E1Fun z) := by
      ext z; exact hA z
    have h1 : (((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ A) ∣[(1 : ℤ)] mapGL ℝ A⁻¹) =
        (fun z : ℍ => E1Fun z) := by
      rw [← SlashAction.slash_mul, ← map_mul, mul_inv_cancel, map_one, SlashAction.slash_one]
    rw [hAfun, ModularForm.smul_slash] at h1
    have hval := congr_fun h1 τ
    simp only [Pi.smul_apply, smul_eq_mul] at hval
    have hσ : (UpperHalfPlane.σ (mapGL ℝ A⁻¹)) c = c := by
      simp [UpperHalfPlane.σ, Matrix.SpecialLinearGroup.det_mapGL]
    rw [hσ] at hval
    have hinv_chi : (if (A⁻¹ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) = c := by
      have hm := chi3_mul_Gamma0 hA0 ((Gamma0 3).inv_mem hA0)
      rw [mul_inv_cancel] at hm
      simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, Int.one_emod] at hm
      change (1 : ℂ) = c * (if (A⁻¹ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) at hm
      calc (if (A⁻¹ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1)
          = (c * c) * (if (A⁻¹ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) := by rw [hc_sq, one_mul]
        _ = c * (c * (if (A⁻¹ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1)) := by ring
        _ = c * 1 := by rw [← hm]
        _ = c := mul_one c
    rw [hinv_chi]
    calc ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ A⁻¹) τ
        = (c * c) * ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ A⁻¹) τ := by rw [hc_sq, one_mul]
      _ = c * (c * ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ A⁻¹) τ) := by ring
      _ = c * E1Fun τ := by rw [hval]
  have hP_zpow : ∀ {A : SL(2, ℤ)}, P A → ∀ k : ℤ, P (A ^ k) := by
    intro A hA k
    have hnat : ∀ n : ℕ, P (A ^ n) := by
      intro n
      induction n with
      | zero => simpa using hP_one
      | succ n ih => rw [pow_succ]; exact hP_mul ih hA
    cases k with
    | ofNat n => simpa using hnat n
    | negSucc n => rw [zpow_negSucc]; exact hP_inv (hnat (n + 1))
  have hP_T : P ModularGroup.T := by
    refine ⟨by rw [Gamma0_mem]; decide, fun τ => ?_⟩
    have h11 : (ModularGroup.T 1 1 : ℤ) = 1 := by decide
    simp [h11, E1Fun_slash_T]
  have hP_V : P matV := by
    refine ⟨matV_mem_Gamma0, fun τ => ?_⟩
    have h11 : (matV 1 1 : ℤ) = 1 := by decide
    simp [h11, E1Fun_slash_V]
  have hP_neg1 : P (-1 : SL(2, ℤ)) := by
    refine ⟨by rw [Gamma0_mem]; decide, fun τ => ?_⟩
    have h11 : ((-1 : SL(2, ℤ)) 1 1 : ℤ) = -1 := by decide
    simp [h11, E1Fun_slash_neg_one]
  suffices hAll : ∀ A : SL(2, ℤ), A ∈ Gamma0 3 → P A from (hAll γ hγ).2
  intro A
  induction hn : (A 1 0).natAbs using Nat.strong_induction_on generalizing A with
  | h m ih =>
    intro hA0
    by_cases hc0 : A 1 0 = 0
    · have hdet : A 0 0 * A 1 1 = 1 := by
        have := A.2; rw [Matrix.det_fin_two, hc0, mul_zero, sub_zero] at this; exact this
      have hcases : (A 0 0 = 1 ∧ A 1 1 = 1) ∨ (A 0 0 = -1 ∧ A 1 1 = -1) := by
        have h1 : A 0 0 = 1 ∨ A 0 0 = -1 := Int.eq_one_or_neg_one_of_mul_eq_one hdet
        rcases h1 with h | h
        · exact Or.inl ⟨h, by nlinarith⟩
        · exact Or.inr ⟨h, by nlinarith⟩
      rcases hcases with ⟨ha1, hd1⟩ | ⟨ha1, hd1⟩
      · have hA_eq : A = ModularGroup.T ^ (A 0 1) := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [ModularGroup.coe_T_zpow, ha1, hd1, hc0]
        rw [hA_eq]
        exact hP_zpow hP_T (A 0 1)
      · have hA_eq : A = (-1 : SL(2, ℤ)) * ModularGroup.T ^ (-(A 0 1)) := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [ModularGroup.coe_T_zpow, ha1, hd1, hc0]
        rw [hA_eq]
        exact hP_mul hP_neg1 (hP_zpow hP_T (-(A 0 1)))
    · have h3c : (3 : ℤ) ∣ A 1 0 := by
        rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hA0; exact_mod_cast hA0
      obtain ⟨c', hc'⟩ := h3c
      have hc'_ne : c' ≠ 0 := by intro h0; apply hc0; rw [hc', h0, mul_zero]
      obtain ⟨k, hk⟩ := exists_balanced_rem (A 0 0) (A 1 0) hc0
      let A₁ : SL(2, ℤ) := ModularGroup.T ^ k * A
      have hA₁_00 : A₁ 0 0 = A 0 0 + k * A 1 0 := by
        change (ModularGroup.T ^ k * A).1 0 0 = _
        rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
        simp [Matrix.mul_apply]
      have hA₁_10 : A₁ 1 0 = A 1 0 := by
        change (ModularGroup.T ^ k * A).1 1 0 = _
        rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
        simp [Matrix.mul_apply]
      have hA₁_00_ne : A₁ 0 0 ≠ 0 := by
        intro h0
        have hdet : A₁ 0 0 * A₁ 1 1 - A₁ 0 1 * A₁ 1 0 = 1 := by
          have := A₁.2; rw [Matrix.det_fin_two] at this; exact this
        rw [h0, zero_mul, zero_sub, hA₁_10, hc'] at hdet
        have h31 : (3 : ℤ) ∣ 1 := ⟨-A₁ 0 1 * c', by linarith⟩
        omega
      obtain ⟨l, hl⟩ := exists_balanced_rem c' (A₁ 0 0) hA₁_00_ne
      let A₂ : SL(2, ℤ) := matV ^ l * A₁
      have hA₂_10 : A₂ 1 0 = 3 * (c' + l * A₁ 0 0) := by
        change (matV ^ l * A₁).1 1 0 = _
        rw [Matrix.SpecialLinearGroup.coe_mul, matV_zpow_apply]
        simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_one, hA₁_10, hc']
        ring
      have hA₂_mem : A₂ ∈ Gamma0 3 :=
        (Gamma0 3).mul_mem (by rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]; rw [matV_zpow_apply]; simp)
          ((Gamma0 3).mul_mem (by rw [Gamma0_mem, ModularGroup.coe_T_zpow]; simp) hA0)
      have hlt_abs : |A₂ 1 0| < |A 1 0| := by
        rw [hA₂_10, hc', abs_mul, abs_mul]
        have h3abs : |(3 : ℤ)| = 3 := by norm_num
        rw [h3abs]
        have h1 : 2 * |A₁ 0 0| ≤ 3 * |c'| := by
          rw [hA₁_00]
          have : |A 1 0| = 3 * |c'| := by rw [hc', abs_mul, h3abs]
          linarith
        have h2 : 2 * |c' + l * A₁ 0 0| ≤ |A₁ 0 0| := hl
        have hc'_pos : 0 < |c'| := abs_pos.mpr hc'_ne
        linarith
      have hlt_nat : (A₂ 1 0).natAbs < m := by
        rw [← hn]
        exact Int.ofNat_lt.mp (by simpa [Int.natCast_natAbs] using hlt_abs)
      have hPA₂ : P A₂ := ih (A₂ 1 0).natAbs hlt_nat A₂ rfl hA₂_mem
      have hA_rec : A = ModularGroup.T ^ (-k) * (matV ^ (-l) * A₂) := by
        simp only [A₂, A₁, ← mul_assoc, ← zpow_add]
        simp
      rw [hA_rec]
      exact hP_mul (hP_zpow hP_T (-k)) (hP_mul (hP_zpow hP_V (-l)) hPA₂)

private lemma isBoundedAtImInfty_jacobiTheta_mul (c : ℝ) (hc : 0 < c) :
    IsBoundedAtImInfty (fun τ : ℍ => jacobiTheta ((c : ℂ) * (τ : ℂ))) := by
  have hbig := isBigO_at_im_infty_jacobiTheta_sub_one
  have h1 : (fun τ : ℍ => jacobiTheta ((c : ℂ) * (τ : ℂ)) - 1) =O[atImInfty] (fun _ : ℍ => (1 : ℝ)) := by
    have hcomp := hbig.comp_tendsto (show Tendsto (fun τ : ℍ => (c : ℂ) * (τ : ℂ)) atImInfty (comap Complex.im atTop) by
      rw [tendsto_comap_iff]
      have him : (fun τ : ℍ => ((c : ℂ) * (τ : ℂ)).im) = fun τ : ℍ => c * τ.im := by
        ext τ; simp [Complex.mul_im]
      rw [Function.comp_def, him]
      exact (tendsto_id.const_mul_atTop hc).comp tendsto_comap)
    refine hcomp.trans ?_
    rw [Asymptotics.isBigO_iff]
    refine ⟨1, ?_⟩
    filter_upwards with τ
    have him : 0 < ((c : ℂ) * (τ : ℂ)).im := im_mul_pos_real hc τ.2
    have hle : Real.exp (-Real.pi * ((c : ℂ) * (τ : ℂ)).im) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, him])
    simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hle
  have h2 : (fun τ : ℍ => jacobiTheta ((c : ℂ) * (τ : ℂ))) =
      (fun τ : ℍ => jacobiTheta ((c : ℂ) * (τ : ℂ)) - 1) + (fun _ : ℍ => (1 : ℂ)) := by
    ext τ; simp
  rw [IsBoundedAtImInfty, BoundedAtFilter, h2]
  exact h1.add (Asymptotics.isBigO_iff.mpr ⟨1, Filter.Eventually.of_forall fun _ => by simp⟩)

private lemma isBoundedAtImInfty_E1Fun_scale (c : ℝ) (hc : 0 < c) :
    IsBoundedAtImInfty (fun τ : ℍ => E1Fun ((c : ℂ) * (τ : ℂ))) := by
  have hA1 : IsBoundedAtImInfty (fun τ : ℍ => thetaA ((c : ℂ) * (τ : ℂ))) := by
    have h := isBoundedAtImInfty_jacobiTheta_mul (2 * c) (by positivity)
    refine h.congr_left fun τ => ?_
    simp only [thetaA]; congr 1; push_cast; ring
  have hA3 : IsBoundedAtImInfty (fun τ : ℍ => thetaA (3 * ((c : ℂ) * (τ : ℂ)))) := by
    have h := isBoundedAtImInfty_jacobiTheta_mul (6 * c) (by positivity)
    refine h.congr_left fun τ => ?_
    simp only [thetaA]; congr 1; push_cast; ring
  have hH1 : IsBoundedAtImInfty (fun τ : ℍ => jacobiTheta (((c : ℂ) * (τ : ℂ)) / 2)) := by
    have h := isBoundedAtImInfty_jacobiTheta_mul (c / 2) (by positivity)
    refine h.congr_left fun τ => ?_
    congr 1; push_cast; ring
  have hH3 : IsBoundedAtImInfty (fun τ : ℍ => jacobiTheta (3 * ((c : ℂ) * (τ : ℂ)) / 2)) := by
    have h := isBoundedAtImInfty_jacobiTheta_mul (3 * c / 2) (by positivity)
    refine h.congr_left fun τ => ?_
    congr 1; push_cast; ring
  have hB1 : IsBoundedAtImInfty (fun τ : ℍ => thetaB ((c : ℂ) * (τ : ℂ))) := hH1.sub hA1
  have hB3 : IsBoundedAtImInfty (fun τ : ℍ => thetaB (3 * ((c : ℂ) * (τ : ℂ)))) := hH3.sub hA3
  exact (hA1.mul hA3).add (hB1.mul hB3)

private lemma E1Fun_slash_S_eq (τ : ℍ) :
    ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ ModularGroup.S) τ =
      (-Complex.I * (Real.sqrt 3 : ℂ) / 3) * E1Fun (((1 / 3 : ℝ) : ℂ) * (τ : ℂ)) := by
  change ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] ModularGroup.S) τ = _
  rw [ModularForm.SL_slash_def]
  dsimp only
  have hden : UpperHalfPlane.denom (mapGL ℝ ModularGroup.S) τ = (τ : ℂ) := by
    rw [denom_SL_int]; simp [ModularGroup.S]
  have hτ0 : (τ : ℂ) ≠ 0 := ne_of_apply_ne Complex.im (by simpa using τ.2.ne')
  have hsmul : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / (τ : ℂ) := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [inv_neg, neg_div, one_div]
  change E1Fun (ModularGroup.S • τ : ℍ) * UpperHalfPlane.denom (mapGL ℝ ModularGroup.S) τ ^ (-(1 : ℤ)) = _
  rw [hden, hsmul]
  let τ3 : ℍ := ⟨((1 / 3 : ℝ) : ℂ) * (τ : ℂ), im_mul_pos_real (by norm_num) τ.2⟩
  have heq : -1 / (τ : ℂ) = -1 / (3 * (τ3 : ℂ)) := by
    change -1 / (τ : ℂ) = -1 / (3 * (((1 / 3 : ℝ) : ℂ) * (τ : ℂ)))
    push_cast; field_simp [hτ0]
  rw [heq, E1Fun_fricke τ3, zpow_neg_one]
  change (-Complex.I * (Real.sqrt 3 : ℂ) * (((1 / 3 : ℝ) : ℂ) * (τ : ℂ))) *
      E1Fun (((1 / 3 : ℝ) : ℂ) * (τ : ℂ)) * (τ : ℂ)⁻¹ = _
  push_cast
  field_simp [hτ0]

private lemma E1Fun_mdifferentiable : MDiff (fun τ : ℍ => E1Fun (τ : ℂ)) := by
  intro τ
  have hdiff : DifferentiableAt ℂ E1Fun (τ : ℂ) := by
    have h2 : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta (2 * z)) (τ : ℂ) :=
      (differentiableAt_jacobiTheta (im_mul_pos_real (by norm_num : (0 : ℝ) < 2) τ.2)).comp (τ : ℂ)
        ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id)
    have h6 : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta (2 * (3 * z))) (τ : ℂ) := by
      have him : 0 < (2 * (3 * (τ : ℂ))).im := by
        rw [show 2 * (3 * (τ : ℂ)) = ((6 : ℝ) : ℂ) * (τ : ℂ) by push_cast; ring]
        exact im_mul_pos_real (by norm_num) τ.2
      exact (differentiableAt_jacobiTheta him).comp (τ : ℂ)
        ((differentiableAt_const (2 : ℂ)).mul ((differentiableAt_const (3 : ℂ)).mul differentiableAt_id))
    have hh : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta (z / 2)) (τ : ℂ) := by
      have him : 0 < ((τ : ℂ) / 2).im := by
        rw [show (τ : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) * (τ : ℂ) by push_cast; ring]
        exact im_mul_pos_real (by norm_num) τ.2
      exact (differentiableAt_jacobiTheta him).comp (τ : ℂ)
        (differentiableAt_id.div_const (2 : ℂ))
    have h3h : DifferentiableAt ℂ (fun z : ℂ => jacobiTheta (3 * z / 2)) (τ : ℂ) := by
      have him : 0 < (3 * (τ : ℂ) / 2).im := by
        rw [show 3 * (τ : ℂ) / 2 = ((3 / 2 : ℝ) : ℂ) * (τ : ℂ) by push_cast; ring]
        exact im_mul_pos_real (by norm_num) τ.2
      exact (differentiableAt_jacobiTheta him).comp (τ : ℂ)
        (((differentiableAt_const (3 : ℂ)).mul differentiableAt_id).div_const (2 : ℂ))
    exact (h2.mul h6).add ((hh.sub h2).mul (h3h.sub h6))
  exact hdiff.mdifferentiableAt.comp τ τ.mdifferentiable_coe

private noncomputable def E1ModularForm : ModularForm ((Gamma1 3).map (mapGL ℝ)) 1 where
  toFun := fun τ => E1Fun (τ : ℂ)
  slash_action_eq' := by
    intro g hg
    rcases hg with ⟨γ, hγ, rfl⟩
    have hγ0 : γ ∈ Gamma0 3 := Gamma1_in_Gamma0 3 hγ
    have h11 : (γ 1 1 : ZMod 3) = 1 := (Gamma1_mem 3 γ).mp hγ |>.2.1
    have hmod : (γ 1 1 : ℤ) % 3 = 1 := by
      have hdvd : (3 : ℤ) ∣ (γ 1 1 - 1) := by
        have h0 : ((γ 1 1 - 1 : ℤ) : ZMod 3) = 0 := by simp [h11]
        exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 1 - 1) 3).mp h0
      omega
    ext τ
    have h := E1Fun_slash_Gamma0 γ hγ0 τ
    simp [hmod] at h
    exact h
  holo' := E1Fun_mdifferentiable
  bdd_at_cusps' := by
    have : NeZero 3 := ⟨by decide⟩
    intro c hc
    have hcSL : IsCusp c 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hcSL
    by_cases h3 : (3 : ℤ) ∣ γ 1 0
    · have hγ0 : γ ∈ Gamma0 3 := by
        rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact_mod_cast h3
      rw [OnePoint.isBoundedAt_iff rfl]
      have hfun : ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ γ) =
          (if (γ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) • (fun z : ℍ => E1Fun z) := by
        ext τ; exact E1Fun_slash_Gamma0 γ hγ0 τ
      rw [hfun]
      have hbdd1 : IsBoundedAtImInfty (fun τ : ℍ => E1Fun (τ : ℂ)) := by
        simpa using isBoundedAtImInfty_E1Fun_scale 1 one_pos
      exact hbdd1.smul _
    · have hk_ex : ∃ k : ℤ, (3 : ℤ) ∣ (γ 1 0 * k + γ 1 1) := by
        have hmod : γ 1 0 % 3 = 1 ∨ γ 1 0 % 3 = 2 := by omega
        rcases hmod with h1 | h2
        · obtain ⟨q, hq⟩ : ∃ q : ℤ, γ 1 0 = 3 * q + 1 := ⟨γ 1 0 / 3, by omega⟩
          exact ⟨-γ 1 1, ⟨-q * γ 1 1, by rw [hq]; ring⟩⟩
        · obtain ⟨q, hq⟩ : ∃ q : ℤ, γ 1 0 = 3 * q + 2 := ⟨γ 1 0 / 3, by omega⟩
          exact ⟨γ 1 1, ⟨(q + 1) * γ 1 1, by rw [hq]; ring⟩⟩
      obtain ⟨k, hk⟩ := hk_ex
      let γ₁ : SL(2, ℤ) := γ * ModularGroup.T ^ k * ModularGroup.S⁻¹
      have hγ₁_mem : γ₁ ∈ Gamma0 3 := by
        rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
        have h10 : γ₁ 1 0 = -(γ 1 0 * k + γ 1 1) := by
          have hSinv : (ModularGroup.S⁻¹ : SL(2, ℤ)).1 = !![0, 1; -1, 0] := by
            have hmul : (ModularGroup.S : SL(2, ℤ)) * ⟨!![0, 1; -1, 0], by decide⟩ = 1 := by
              ext i j
              fin_cases i <;> fin_cases j <;> decide
            have hEq := inv_eq_of_mul_eq_one_right hmul
            rw [hEq]
          change ((γ * ModularGroup.T ^ k) * ModularGroup.S⁻¹).1 1 0 = _
          rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
            ModularGroup.coe_T_zpow, hSinv]
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
            Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [h10]
        exact_mod_cast dvd_neg.mpr hk
      have hsmul_eq : mapGL ℝ (γ₁ * ModularGroup.S) • (OnePoint.infty : OnePoint ℝ) =
          mapGL ℝ γ • OnePoint.infty := by
        have hmul : γ₁ * ModularGroup.S = γ * ModularGroup.T ^ k := by
          simp [γ₁, mul_assoc]
        rw [hmul, map_mul, mul_smul]
        have hTinf : mapGL ℝ (ModularGroup.T ^ k) • (OnePoint.infty : OnePoint ℝ) =
            OnePoint.infty := by
          rw [OnePoint.smul_infty_eq_self_iff]
          change ((ModularGroup.T ^ k : SL(2, ℤ)).1.map (Int.cast : ℤ → ℝ)) 1 0 = 0
          rw [ModularGroup.coe_T_zpow]
          simp
        rw [hTinf]
      rw [OnePoint.isBoundedAt_iff hsmul_eq, map_mul, SlashAction.slash_mul]
      have hfun1 : ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ γ₁) =
          (if (γ₁ 1 1 : ℤ) % 3 = 1 then (1 : ℂ) else -1) • (fun z : ℍ => E1Fun z) := by
        ext τ; exact E1Fun_slash_Gamma0 γ₁ hγ₁_mem τ
      rw [hfun1, ModularForm.smul_slash]
      have hSfun : ((fun z : ℍ => E1Fun z) ∣[(1 : ℤ)] mapGL ℝ ModularGroup.S) =
          (-Complex.I * (Real.sqrt 3 : ℂ) / 3) •
            (fun τ : ℍ => E1Fun (((1 / 3 : ℝ) : ℂ) * (τ : ℂ))) := by
        ext τ; exact E1Fun_slash_S_eq τ
      rw [hSfun]
      exact ((isBoundedAtImInfty_E1Fun_scale (1 / 3) (by norm_num)).smul _).smul _

end OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2

open OMA.P_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2
open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped ModularForm

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  have : NeZero 3 := ⟨by decide⟩
  refine ⟨E1ModularForm, ?_, ?_, ?_⟩
  · intro γ hγ τ
    exact E1Fun_slash_Gamma0 γ hγ τ
  · have hΓ13 : (1 : ℝ) ∈ ((Gamma1 3).map (mapGL ℝ)).strictPeriods := by
      have h := ((Gamma1 3).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
      rwa [strictWidthInfty_Gamma1 3] at h
    have hq0 := ModularFormClass.qExpansion_coeff_unique (f := E1ModularForm) one_pos hΓ13
      hasSum_E1Fun_qParam 0
    rw [← hq0, hexFinset_zero_card]
    norm_num
  · intro n hn
    have hΓ13 : (1 : ℝ) ∈ ((Gamma1 3).map (mapGL ℝ)).strictPeriods := by
      have h := ((Gamma1 3).map (mapGL ℝ)).strictWidthInfty_mem_strictPeriods
      rwa [strictWidthInfty_Gamma1 3] at h
    have hqn := ModularFormClass.qExpansion_coeff_unique (f := E1ModularForm) one_pos hΓ13
      hasSum_E1Fun_qParam n
    obtain ⟨m, hm⟩ := three_dvd_hexFinset_card hn
    refine ⟨(m : ℤ), ?_⟩
    rw [← hqn, hm]
    push_cast
    rfl
