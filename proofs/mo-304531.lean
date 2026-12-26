import OMAStatements.S_mo_304531
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_304531 Polynomial

lemma irr : Irreducible (X ^ 2 - C (RatFunc.X : F2t)) := by
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two ?_
  intro b hb
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using hb.symm)
  have h := congrArg RatFunc.intDegree hb
  rw [pow_two, RatFunc.intDegree_mul hb0 hb0, RatFunc.intDegree_X] at h
  omega

lemma two_eq : (2 : F2t) = 0 := by
  have h : ((2 : ℕ) : F2t) = 0 := CharP.cast_eq_zero F2t 2
  exact_mod_cast h

lemma not_sep (s : Module.End F2t (Fin 2 → F2t))
    (hs : s * s = (RatFunc.X : F2t) • 1) : ¬ (minpoly F2t s).Separable := by
  have h : X ^ 2 - C (RatFunc.X : F2t) = minpoly F2t s := by
    refine minpoly.eq_of_irreducible_of_monic irr ?_ (monic_X_pow_sub_C _ two_ne_zero)
    simp [pow_two, hs, Algebra.algebraMap_eq_smul_one]
  rw [← h]
  intro hsep
  have hd : derivative (X ^ 2 - C (RatFunc.X : F2t)) = 0 := by
    have h2 : (C ((2 : ℕ) : F2t)) = 0 := by rw [Nat.cast_ofNat, two_eq, C_0]
    rw [derivative_sub, derivative_C, sub_zero, derivative_X_pow, h2, zero_mul]
  rw [Polynomial.Separable, hd, isCoprime_zero_right] at hsep
  exact irr.not_isUnit hsep

lemma gsq : gmat * gmat = (RatFunc.X : F2t) • (1 : Matrix (Fin 2) (Fin 2) F2t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gmat, Matrix.mul_apply, Fin.sum_univ_two]

lemma fsq : Matrix.toLin' gmat * Matrix.toLin' gmat = (RatFunc.X : F2t) • 1 := by
  rw [Module.End.mul_eq_comp, ← Matrix.toLin'_mul, gsq, map_smul, Matrix.toLin'_one]
  rfl

end OMA_Helpers

open OMA_Helpers OMA.S_mo_304531 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_304531.main := by
  refine ⟨?_, gsq, ?_, ?_, not_sep _ fsq⟩
  · intro K V _ _ _ _ _ f
    obtain ⟨n, hn, s, hs, hnil, hss, hf⟩ := Module.End.exists_isNilpotent_isSemisimple (f := f)
    refine ⟨s, n, hnil, PerfectField.separable_iff_squarefree.mpr hss.minpoly_squarefree, ?_, ?_⟩
    · exact Algebra.commute_of_mem_adjoin_singleton_of_commute hn
        (Algebra.commute_of_mem_adjoin_self hs).symm
    · rw [hf, add_comm]
  · rintro ⟨s, n, hn, hsep, hc, hf⟩
    refine not_sep s ?_ hsep
    have hn2 : n * n = 0 := by
      have h1 := (LinearMap.isNilpotent_iff_charpoly n).mp hn
      have h2 := LinearMap.aeval_self_charpoly n
      rw [h1] at h2
      simpa [pow_two] using h2
    have h := fsq
    rw [hf, add_mul, mul_add, mul_add, hn2, ← hc.eq, add_zero, add_assoc, ← two_smul F2t (s * n),
      two_eq, zero_smul, add_zero] at h
    exact h
  · refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero irr.squarefree ?_
    simp [pow_two, fsq, Algebra.algebraMap_eq_smul_one]
