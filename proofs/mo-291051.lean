import OMAStatements.S_mo_291051
import Mathlib

open OMA.S_mo_291051

theorem OMA.solution : type_of% @OMA.S_mo_291051.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ A _ _ x y z r
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change dual2Mul (exp1 x) (exp1 (-x)) = ⟨1, 0, 0, 0⟩
      simp [dual2Mul, exp1]
    · change dual2Mul (exp1 (-x)) (exp1 x) = ⟨1, 0, 0, 0⟩
      simp [dual2Mul, exp1]
    · change dual2Mul (exp2 y) (exp2 (-y)) = ⟨1, 0, 0, 0⟩
      simp [dual2Mul, exp2]
    · change dual2Mul (exp2 (-y)) (exp2 y) = ⟨1, 0, 0, 0⟩
      simp [dual2Mul, exp2]
    · change dual2Mul (dual2Mul (dual2Mul (exp1 x) (exp2 y)) (exp1 (-x))) (exp2 (-y)) =
        ⟨1, 0, 0, x * y - y * x⟩
      dsimp [dual2Mul, exp1, exp2]
      congr 1
      · simp
      · simp
      · simp
      · simp [sub_eq_add_neg]; abel
    · dsimp [OMA.S_mo_291051.comm]
      rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    · dsimp [OMA.S_mo_291051.comm]
      rw [mul_smul_comm, smul_mul_assoc, smul_sub]
    · dsimp [OMA.S_mo_291051.comm]; exact sub_self _
    · dsimp [OMA.S_mo_291051.comm]; abel
    · dsimp [OMA.S_mo_291051.comm]
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
    · dsimp [OMA.S_mo_291051.comm]
      simp only [mul_sub, sub_mul, mul_assoc]
      abel
  · intro R _ M _ _ B p q s x y
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [fglOp]; simp
    · dsimp [fglOp]; simp
    · dsimp [fglOp]
      refine Prod.ext (add_assoc _ _ _) (Prod.ext (add_assoc _ _ _) ?_)
      simp only [map_add, LinearMap.add_apply]
      abel
    · dsimp [fglOp]; simp
    · dsimp [fglOp]; simp
    · dsimp [fglOp]
      refine Prod.ext (by simp) (Prod.ext (by simp) ?_)
      simp [map_neg, sub_eq_add_neg]
    · abel
    · constructor
      · intro h a b; exact sub_eq_zero.mp (h a b)
      · intro h a b; rw [h a b, sub_self]
  · let B : (ℤ × ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ × ℤ) :=
      { toFun := fun x =>
          { toFun := fun y => (0, 0, x.1 * y.2.1)
            map_add' := fun y₁ y₂ => by
              refine Prod.ext (by simp) (Prod.ext (by simp) (by dsimp; ring))
            map_smul' := fun r y => by
              refine Prod.ext (by simp) (Prod.ext (by simp) (by dsimp; ring)) }
        map_add' := fun x₁ x₂ => by
          apply LinearMap.ext; intro y
          refine Prod.ext (by simp) (Prod.ext (by simp) (by dsimp; ring))
        map_smul' := fun r x => by
          apply LinearMap.ext; intro y
          refine Prod.ext (by simp) (Prod.ext (by simp) (by dsimp; ring)) }
    refine ⟨B, ⟨(1, 0, 0), (0, 1, 0), by decide⟩, ?_⟩
    intro x y z
    simp [B]
