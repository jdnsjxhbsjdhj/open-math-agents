import OMAStatements.S_mo_288737
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_288737.main := by
  intro K _ _ q hq
  constructor
  · intro a
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a : K) (show 0 < q - 1 by omega)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (by omega)] at hz
      exact a.ne_zero hz.symm
    refine ⟨Units.mk0 z hz0, ?_⟩
    ext
    rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_mk0, ← hz, ← pow_succ]
    congr 1
    omega
  · intro a
    have hlt : (X + C a : K[X]).degree < (q : WithBot ℕ) := by
      rw [degree_X_add_C]
      exact_mod_cast hq
    have hd : (X ^ q - (X + C a) : K[X]).degree = (q : WithBot ℕ) := by
      rw [degree_sub_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (X ^ q - (X + C a) : K[X]) (by
      rw [hd]
      exact_mod_cast (show q ≠ 0 by omega))
    refine ⟨x, ?_⟩
    simp only [IsRoot.def, eval_sub, eval_add, eval_pow, eval_X, eval_C] at hx
    linear_combination hx
