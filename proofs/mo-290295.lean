import OMAStatements.S_mo_290295
import Mathlib

open OMA.S_mo_290295

theorem OMA.solution : type_of% @OMA.S_mo_290295.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Hochschild d^2 = 0 on any associative algebra
    intro R A _ _ _ x y z
    unfold hochB1Lift hochB1
    simp only [mul_assoc]
    abel
  · -- (2) Vanishing of b_1 on commutative algebras
    intro R A _ _ _ x y
    unfold hochB1
    rw [mul_comm, sub_self]
  · -- (3) Algebra-homomorphism equivariance of b_1
    intro R A B _ _ _ _ _ f x y
    unfold hochB1
    rw [map_sub, map_mul, map_mul]
  · -- (4) Horizontal composition of TCFT morphism squares
    intro M Phi Psi F muP muQ hsq a b c m1 m2 x
    rw [hsq b c m2, hsq a b m1]
