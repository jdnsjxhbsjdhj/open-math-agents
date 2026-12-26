import OMAStatements.S_mo_132232
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_mo_132232

lemma comm (R : Type*) [CommRing R] (p a : ℕ) (f : Polynomial R) :
    cycloEnd R p (cycloEnd R a f) = cycloEnd R a (cycloEnd R p f) := by
  have h : (cycloEnd R p).comp (cycloEnd R a) = (cycloEnd R a).comp (cycloEnd R p) := by
    apply Polynomial.algHom_ext
    simp only [cycloEnd, AlgHom.comp_apply, aeval_X, map_sub, map_pow, map_add, map_one]
    rw [add_sub_cancel, add_sub_cancel, ← pow_mul, ← pow_mul, mul_comm]
  exact DFunLike.congr_fun h f

lemma diff (R : Type*) [CommRing R] (p : ℕ) (f : Polynomial R) :
    diffOp R (cycloEnd R p f) = (p : Polynomial R) * cycloEnd R p (diffOp R f) := by
  have h : cycloEnd R p (1 + X) = (1 + X) ^ p := by
    simp [cycloEnd]
  unfold diffOp
  rw [map_mul, h]
  have h2 : derivative (cycloEnd R p f) =
      cycloEnd R p (derivative f) * derivative ((1 + X : Polynomial R) ^ p - 1) := by
    simp only [cycloEnd, ← Polynomial.comp_eq_aeval]
    rw [derivative_comp, mul_comm]
  rw [h2]
  rcases p with _ | n
  · simp
  · simp [derivative_pow]
    ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_132232.main := by
  intro R _ p a
  refine ⟨OMA_Helpers.comm R p a, ?_, OMA_Helpers.diff R p, OMA_Helpers.diff R a, ?_⟩
  · intro f g
    simp only [OMA.S_mo_132232.diffOp, Polynomial.derivative_mul]
    ring
  · intro M1 M2 _ _ φ1 N1 φ2 N2 h1 h2 x y
    rw [h1, h2, smul_add, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
