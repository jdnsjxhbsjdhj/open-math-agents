import OMAStatements.S_mo_294333
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open OMA.S_mo_294333

theorem OMA.solution : type_of% @OMA.S_mo_294333.main := by
  constructor
  · intro n Λ a u v x hs hu hv hfu hfv
    have cross : (∑ i, partialDeriv i v x * flux Λ u x i) =
        ∑ i, partialDeriv i u x * flux Λ v x i := by
      simp only [flux, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hs.apply i j]
      ring
    have prod (i : Fin n) :
        partialDeriv i (fun y => v y * flux Λ u y i - u y * flux Λ v y i) x =
          (partialDeriv i v x * flux Λ u x i +
            v x * partialDeriv i (fun y => flux Λ u y i) x) -
          (partialDeriv i u x * flux Λ v x i +
            u x * partialDeriv i (fun y => flux Λ v y i) x) := by
      have h := (((hv i).hasDerivAt.mul (hfu i).hasDerivAt).sub
        ((hu i).hasDerivAt.mul (hfv i).hasDerivAt)).deriv
      simp only [Function.update_eq_self] at h
      exact h
    simp only [ellipticOp, divOp, prod, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, cross]
    ring
  · intro a b u v lam q hu hv hfu hfv hint
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => v t * (lam t * deriv u t) - u t * (lam t * deriv v t)) ?_ hint
    intro x hx
    convert ((hv x hx).hasDerivAt.mul (hfu x hx).hasDerivAt).sub
      ((hu x hx).hasDerivAt.mul (hfv x hx).hasDerivAt) using 1 <;> first | rfl | ring
