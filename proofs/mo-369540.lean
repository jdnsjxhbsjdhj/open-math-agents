import OMAStatements.S_mo_369540
import Mathlib

open OMA.S_mo_369540

theorem OMA.solution : type_of% @OMA.S_mo_369540.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ _ p
    have hmul : p.val * p.inv = 1 := p.val_inv
    have hdeg_add : p.val.natDegree + p.inv.natDegree = 0 := by
      have h1 : p.val ≠ 0 := p.ne_zero
      have h2 : p.inv ≠ 0 := fun hz => by rw [hz, mul_zero] at hmul; exact zero_ne_one hmul
      rw [← Polynomial.natDegree_mul h1 h2, hmul, Polynomial.natDegree_one]
    have hd1 : p.val.natDegree = 0 := by omega
    have hd2 : p.inv.natDegree = 0 := by omega
    have hp : p.val = Polynomial.C (p.val.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd1
    have hq : p.inv = Polynomial.C (p.inv.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd2
    have hprod : p.val.coeff 0 * p.inv.coeff 0 = 1 := by
      rw [hp, hq, ← map_mul] at hmul
      exact Polynomial.C_injective (by simpa using hmul)
    exact ⟨⟨p.val.coeff 0, p.inv.coeff 0, hprod, by rw [mul_comm]; exact hprod⟩, hp⟩
  · intro k _ a b
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Matrix.det_fin_two]; simp [shearMat]
    · apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [shearMat]
    · apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;> simp [shearMat]
    · apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [shearMat, Matrix.mul_apply, Fin.sum_univ_two, map_add, add_mul] <;> ring
  · intro I G _ g h hdiag hcoc
    dsimp only
    refine ⟨fun i => by simp [hdiag i], fun i j k => ?_⟩
    calc (h i * g i j * (h j)⁻¹) * (h j * g j k * (h k)⁻¹)
        = h i * g i j * ((h j)⁻¹ * h j) * g j k * (h k)⁻¹ := by group
      _ = h i * (g i j * g j k) * (h k)⁻¹ := by simp only [inv_mul_cancel, mul_one]; group
      _ = h i * g i k * (h k)⁻¹ := by rw [hcoc i j k]
