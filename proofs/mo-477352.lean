import OMAStatements.S_mo_477352
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

open OMA.S_mo_477352 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_477352.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro lam y hlam
    refine ⟨by simp [resolventKernel1D], ?_⟩
    have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
    have hsq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
    unfold resolventKernel1D
    rw [integral_const_mul]
    simp_rw [abs_sub_comm y]
    rw [integral_sub_right_eq_self (f := fun x : ℝ => Real.exp (-Real.sqrt lam * |x|)) y,
      integral_comp_abs (f := fun x : ℝ => Real.exp (-Real.sqrt lam * x)),
      integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
    simp only [mul_zero, Real.exp_zero]
    conv_rhs => rw [← hsq]
    field_simp [hs.ne']
  · intro n T i hT
    classical
    have hsym (j : Fin n) : T j i = T i j :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j) hT
    have hmul : (T * T) i i = (T i i) ^ 2 + ∑ j ∈ Finset.univ.erase i, (T i j) ^ 2 := by
      rw [Matrix.mul_apply]
      simp_rw [hsym, ← pow_two]
      rw [← Finset.sum_erase_add Finset.univ (fun j => (T i j) ^ 2) (Finset.mem_univ i),
        add_comm]
    refine ⟨hmul, ?_⟩
    rw [hmul, add_eq_left, Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (T i j))]
    simp
  · dsimp
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
