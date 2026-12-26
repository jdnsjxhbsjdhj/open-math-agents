import OMAStatements.S_mo_312163
import Mathlib.Data.Complex.BigOperators

open OMA.S_mo_312163
open scoped BigOperators

namespace OMA.P_mo_312163

theorem trace_normSq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (M * M.conjTranspose) =
      ((∑ i, ∑ j, Complex.normSq (M i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.ofReal_sum]

end OMA.P_mo_312163

open OMA.P_mo_312163

theorem OMA.solution : type_of% @OMA.S_mo_312163.main := by
  constructor
  · intro n A _ _ π
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro f g h
      simp only [tracePairing, map_add, add_mul, Matrix.trace_add]
    · intro c f g
      rw [tracePairing, π.map_smul_of_tower, Matrix.smul_mul, Matrix.trace_smul]
      rfl
    · intro f g h
      simp only [tracePairing, map_add, Matrix.conjTranspose_add, mul_add, Matrix.trace_add]
    · intro c f g
      rw [tracePairing, π.map_smul_of_tower, Matrix.conjTranspose_smul,
        Matrix.mul_smul, Matrix.trace_smul]
      rfl
    · intro f g
      simp only [tracePairing, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    · intro f
      rw [tracePairing, trace_normSq, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨Finset.sum_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _)), rfl⟩
  · intro n M
    constructor
    · intro h
      have hsum : (∑ i, ∑ j, Complex.normSq (M i j)) = 0 := by
        simpa only [trace_normSq, Complex.ofReal_re, Complex.zero_re] using
          congrArg Complex.re h
      have hrows : ∀ i, (∑ j, Complex.normSq (M i j)) = 0 := by
        intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg
          (fun k _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (M k j)))).mp
          hsum i (Finset.mem_univ i)
      ext i j
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Complex.normSq_nonneg (M i k))).mp
          (hrows i) j (Finset.mem_univ j))
    · rintro rfl
      simp
