import OMAStatements.S_mo_314564
import Mathlib

open OMA.S_mo_314564

theorem OMA.solution : type_of% @OMA.S_mo_314564.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Lefschetz fibration Euler characteristic balance
    intro g r l b1 b2; omega
  · -- (2) Picard-Lefschetz Dehn-twist symplectic invariance and inverse
    intro R _ M _ _ ω v x y halt hskew
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold dehnT
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        halt v, mul_zero, add_zero]
      have h1 : ω v y = -ω y v := hskew y v
      rw [h1]; ring
    · unfold dehnT; simp [halt v]
    · unfold dehnT dehnTInv
      simp [map_add, map_smul, halt v]
    · unfold dehnT dehnTInv
      simp [map_sub, map_smul, halt v]
  · -- (3) SL(2, Z) braid relation, (T_a T_b)^6 = -I, (T_a T_b)^12 = I
    have hdetA : twistA.det = 1 := by rw [Matrix.det_fin_two]; simp [twistA]
    have hdetB : twistB.det = 1 := by rw [Matrix.det_fin_two]; simp [twistB]
    have hbraid : twistA * twistB * twistA = twistB * twistA * twistB := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [twistA, twistB]
    have hab : twistA * twistB = ![![0, 1], ![-1, 1]] := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [twistA, twistB]
    have hpow3 : (twistA * twistB) ^ 3 = -1 := by
      rw [pow_succ, pow_succ, pow_one]
      have hab : ∀ i j : Fin 2, (twistA * twistB) i j = (![![0, 1], ![-1, 1]] : Matrix (Fin 2) (Fin 2) ℤ) i j := by
        intro i j; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp [twistA, twistB]
      ext i j
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply, hab]
      fin_cases i <;> fin_cases j <;> simp
    have h6 : (twistA * twistB) ^ 6 = 1 := by
      rw [show (6 : ℕ) = 3 * 2 by norm_num, pow_mul, hpow3, neg_one_sq]
    exact ⟨hdetA, hdetB, hbraid, hpow3, h6⟩
