import OMAStatements.S_mo_414720
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_414720 MvPolynomial

lemma two_zero (k : ℕ) : (2 : BorelRing k) = 0 := CharTwo.two_eq_zero

lemma lin_sq (k : ℕ) (c : Fin k → ZMod 2) :
    (linearClass k c) ^ 2 = ∑ i : Fin k, C (c i) * (X i : BorelRing k) ^ 2 := by
  unfold linearClass
  rw [CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ∀ a : ZMod 2, a ^ 2 = a := by decide
  rw [mul_pow, ← C_pow, h]

lemma sum_der (k : ℕ) (s : Finset (Fin k))
    (D : Fin k → Derivation (ZMod 2) (BorelRing k) (BorelRing k)) (f : BorelRing k) :
    (∑ i ∈ s, D i) f = ∑ i ∈ s, D i f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

lemma sqOne_X (k : ℕ) (i : Fin k) : sqOne k (X i) = (X i : BorelRing k) ^ 2 := by
  classical
  unfold sqOne
  rw [sum_der, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [pderiv_X_of_ne hj.symm]
  · simp

lemma sqOne_C (k : ℕ) (a : ZMod 2) : sqOne k (C a) = 0 :=
  (sqOne k).map_algebraMap a

lemma sqOne_sq (k : ℕ) (f : BorelRing k) : sqOne k (sqOne k f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [sqOne_C, map_zero]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p i hp =>
    have h2 := two_zero k
    simp only [Derivation.leibniz, map_add, sqOne_X, hp, smul_eq_mul, pow_two]
    linear_combination (p * X i ^ 3 + X i ^ 2 * sqOne k p) * h2

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_414720.main := by
  intro k
  refine ⟨fun i => ?_, fun c => ?_, fun f g => map_mul _ f g, fun c => ?_,
    OMA_Helpers.sqOne_sq k, ?_⟩
  · simp [OMA.S_mo_414720.totalSq]
  · rw [OMA_Helpers.lin_sq]
    simp [OMA.S_mo_414720.totalSq, OMA.S_mo_414720.linearClass, mul_add,
      Finset.sum_add_distrib, MvPolynomial.algebraMap_eq]
  · rw [OMA_Helpers.lin_sq]
    unfold OMA.S_mo_414720.linearClass
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, OMA_Helpers.sqOne_C, OMA_Helpers.sqOne_X, smul_zero, add_zero,
      smul_eq_mul]
  · simp
