import OMAStatements.S_mo_288070
import Mathlib
-- Credit: @pankajarm

open LaurentPolynomial

theorem OMA.S_mo_288070.coeff_C_mul_T_helper (a : ℂ) (m n : ℤ) :
    (C a * T m : ℂ[T;T⁻¹]).coeff n = if m = n then a else 0 := by
  rw [← single_eq_C_mul_T]
  exact Finsupp.single_apply

theorem OMA.S_mo_288070.part1_helper (t : ℂ) (ht : t ≠ 0) :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ[T;T⁻¹],
        (∀ i j, OMA.S_mo_288070.IsPosLaurent (A i j)) ∧
        (∀ i j, OMA.S_mo_288070.IsNegLaurent (B i j)) ∧
        (∃ cA : ℂ, cA ≠ 0 ∧ A 0 0 * A 1 1 - A 0 1 * A 1 0 = C cA) ∧
        (∃ cB : ℂ, cB ≠ 0 ∧ B 0 0 * B 1 1 - B 0 1 * B 1 0 = C cB) ∧
        A * OMA.S_mo_288070.transMat t = B := by
  refine ⟨!![T 1, C (-t); C t⁻¹, 0], !![1, 0; C t⁻¹ * T (-1), 1], ?_, ?_, ?_, ?_, ?_⟩
  · intro i j n hn
    fin_cases i <;> fin_cases j <;> simp [C_apply] <;> omega
  · intro i j n hn
    fin_cases i <;> fin_cases j
    · show (1 : ℂ[T;T⁻¹]).coeff n = 0
      rw [← map_one C, C_apply]; simp; omega
    · simp
    · show (C t⁻¹ * T (-1) : ℂ[T;T⁻¹]).coeff n = 0
      rw [OMA.S_mo_288070.coeff_C_mul_T_helper]; simp; omega
    · show (1 : ℂ[T;T⁻¹]).coeff n = 0
      rw [← map_one C, C_apply]; simp; omega
  · refine ⟨1, one_ne_zero, ?_⟩
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [mul_zero, zero_sub, ← map_mul, ← map_neg]
    congr 1
    field_simp
  · refine ⟨1, one_ne_zero, ?_⟩
    simp
  · show !![T 1, C (-t); C t⁻¹, 0] * !![T (-1), C t; 0, T 1] = _
    rw [Matrix.mul_fin_two]
    have e1 : (T 1 * T (-1) : ℂ[T;T⁻¹]) = 1 := by rw [← T_add]; simp [T_zero]
    have e2 : (C t⁻¹ * C t : ℂ[T;T⁻¹]) = 1 := by rw [← map_mul, inv_mul_cancel₀ ht, map_one]
    have e3 : (T 1 * C t + C (-t) * T 1 : ℂ[T;T⁻¹]) = 0 := by
      rw [map_neg]; ring
    rw [e1, e2, e3]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_288070.main := by
  refine ⟨OMA.S_mo_288070.part1_helper, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hne, hind⟩ hneg
    simp only [OMA.S_mo_288070.interF2] at hneg
    -- a = 0 or b = 0
    have hab : a = 0 ∨ b = 0 := by
      by_contra hc
      push Not at hc
      rcases hind (1, 0) (a - 1, b) ⟨by norm_num, by norm_num⟩ ⟨by omega, hb⟩
        (by simp) with h | h
      · simp at h
      · simp at h; omega
    rcases hab with rfl | rfl
    · have hb1 : b ≤ 1 := by
        by_contra hc
        rcases hind (0, 1) (0, b - 1) ⟨le_refl _, by norm_num⟩ ⟨le_refl _, by omega⟩
          (by simp) with h | h
        · simp at h
        · simp at h; omega
      have : b ≠ 0 := by rintro rfl; exact hne rfl
      have : b = 1 := by omega
      subst this; rfl
    · simp at hneg
  · intro φ hform heff
    have he : OMA.S_mo_288070.IsEff (φ (0, 1)) :=
      (heff (0, 1)).2 ⟨le_refl _, by norm_num⟩
    have hf := hform (0, 1) (0, 1)
    obtain ⟨ha, hb⟩ := he
    set a := (φ (0, 1)).1
    set b := (φ (0, 1)).2
    have hf' : a * b + b * a - 2 * b * b = -2 := by
      simpa [OMA.S_mo_288070.interF2] using hf
    have hmul : b * (b - a) = 1 := by linarith
    have hb1 : b = 1 := Int.eq_one_of_mul_eq_one_right hb hmul
    have ha0 : a = 0 := by rw [hb1] at hmul; omega
    exact Prod.ext ha0 hb1
  · rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [OMA.S_mo_288070.interF0]
    nlinarith
