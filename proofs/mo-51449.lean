import OMAStatements.S_mo_51449
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv

open OMA.S_mo_51449
open scoped Matrix Topology

namespace OMA.P_mo_51449

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def shear (z : ℝ) : Matˣ where
  val := !![1, -z; 0, 1]
  inv := !![1, z; 0, 1]
  val_inv := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  inv_val := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp

lemma shear_exp (a z : ℝ) :
    NormedSpace.exp (!![a, a * z; 0, 0] : Mat) =
      !![Real.exp a, (Real.exp a - 1) * z; 0, 1] := by
  have h := Matrix.exp_units_conj (shear z) (Matrix.diagonal ![a, (0 : ℝ)])
  rw [Matrix.exp_diagonal] at h
  have hd : Matrix.diagonal (fun i : Fin 2 => NormedSpace.exp (![a, (0 : ℝ)] i)) =
      (!![Real.exp a, 0; 0, 1] : Mat) := by
    rw [Matrix.diagonal_fin_two, ← Real.exp_eq_exp_ℝ]
    simp
  rw [Pi.exp_def, hd, Matrix.diagonal_fin_two] at h
  change NormedSpace.exp
      ((!![1, -z; 0, 1] : Mat) * !![a, 0; 0, 0] * !![1, z; 0, 1]) =
      (!![1, -z; 0, 1] : Mat) * !![Real.exp a, 0; 0, 1] * !![1, z; 0, 1] at h
  simp only [Matrix.mul_fin_two, one_mul, mul_one, mul_zero, zero_mul, add_zero,
    zero_add] at h
  rw [sub_mul, one_mul, sub_eq_add_neg]
  exact h

def A : Mat := !![0, 1; 0, 0]
def B : Mat := !![1, 0; 0, 0]

lemma exp_formula (s : ℝ) (hs : s ≠ 0) :
    NormedSpace.exp (s • A + (s ^ 2) • B) =
      !![Real.exp (s ^ 2), (Real.exp (s ^ 2) - 1) / s; 0, 1] := by
  have h : s • A + (s ^ 2) • B = !![s ^ 2, s; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  have hsq : s ^ 2 * s⁻¹ = s := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ hs, mul_one]
  rw [h, div_eq_mul_inv, ← shear_exp, hsq]

lemma commuting_case {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    (X Y : 𝔸) (w : ℝ → ℝ) (t v : ℝ) (hxy : X * Y = Y * X)
    (hw : HasDerivAt w v t) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X + w s • Y))
      ((X + v • Y) * NormedSpace.exp (t • X + w t • Y)) t := by
  let _ : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hc : Commute X Y := hxy
  have hsplit (s : ℝ) :
      NormedSpace.exp (s • X + w s • Y) =
        NormedSpace.exp (s • X) * NormedSpace.exp (w s • Y) :=
    NormedSpace.exp_add_of_commute ((hc.smul_left s).smul_right (w s))
  simp only [hsplit]
  have hY := (hasDerivAt_exp_smul_const' Y (w t)).scomp t hw
  have hX := hasDerivAt_exp_smul_const' X t
  have hcomm : Commute (NormedSpace.exp (t • X)) Y := (hc.smul_left t).exp_left
  have hmul : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • X) *
      NormedSpace.exp (w s • Y))
      ((X * NormedSpace.exp (t • X)) * NormedSpace.exp (w t • Y) +
        NormedSpace.exp (t • X) * (v • (Y * NormedSpace.exp (w t • Y)))) t :=
    hX.mul hY
  convert hmul using 1
  rw [add_mul, smul_mul_assoc, mul_smul_comm,
    ← mul_assoc (NormedSpace.exp (t • X)) Y, hcomm.eq]
  simp only [mul_assoc]

end OMA.P_mo_51449

open OMA.P_mo_51449

theorem OMA.solution : type_of% @OMA.S_mo_51449.main := by
  refine ⟨commuting_case, ?_⟩
  change A * B ≠ B * A ∧
    deriv (fun s : ℝ => (NormedSpace.exp (s • A + (s ^ 2) • B)) 0 1) 1 ≠
      ((A + (2 : ℝ) • B) * NormedSpace.exp ((1 : ℝ) • A + (1 : ℝ) • B)) 0 1
  constructor
  · intro h
    have he := congrArg (fun M : Mat => M 0 1) h
    norm_num [A, B, Matrix.mul_fin_two] at he
  · have hscalar : HasDerivAt (fun s : ℝ => (Real.exp (s ^ 2) - 1) / s)
        (Real.exp 1 + 1) 1 := by
      have hnum : HasDerivAt (fun s : ℝ => Real.exp (s ^ 2) - 1)
          (Real.exp 1 * 2) 1 := by
        simpa using (hasDerivAt_pow 2 (1 : ℝ)).exp.sub_const 1
      have hquot : HasDerivAt (fun s : ℝ => (Real.exp (s ^ 2) - 1) / s)
          ((Real.exp 1 * 2 * 1 - (Real.exp ((1 : ℝ) ^ 2) - 1) * 1) / (1 : ℝ) ^ 2) 1 :=
        hnum.fun_div (hasDerivAt_id' (1 : ℝ)) one_ne_zero
      convert hquot using 1
      norm_num <;> ring
    have hentry := hscalar.congr_of_eventuallyEq (f₁ :=
        fun s : ℝ => (NormedSpace.exp (s • A + (s ^ 2) • B)) 0 1) (by
      filter_upwards [eventually_ne_nhds (one_ne_zero : (1 : ℝ) ≠ 0)] with s hs
      rw [exp_formula s hs]
      rfl)
    have hmatrix : A + (2 : ℝ) • B = !![2, 1; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [A, B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hexp := exp_formula 1 one_ne_zero
    norm_num at hexp
    rw [hentry.deriv, hmatrix, one_smul, one_smul, hexp, Matrix.mul_fin_two]
    change Real.exp 1 + 1 ≠ 2 * (Real.exp 1 - 1) + 1 * 1
    have hlt := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    intro h
    linarith
