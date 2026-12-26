import OMAStatements.S_mo_355778
import Mathlib

open OMA.S_mo_355778

theorem OMA.solution : type_of% @OMA.S_mo_355778.main := by
  have hint : ∀ (R α : ℝ), 0 < R →
      (∫ θ in (0 : ℝ)..α, (1 / R ^ 2) * (2 * Real.pi * R ^ 2 * Real.sin θ)) =
        2 * Real.pi * (1 - Real.cos α) := fun R α hR => by
    have hfn : (fun θ : ℝ => (1 / R ^ 2) * (2 * Real.pi * R ^ 2 * Real.sin θ)) =
        fun θ : ℝ => (2 * Real.pi) * Real.sin θ := funext fun θ => by
      have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
      field_simp [hR2]
    rw [hfn, intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Spherical cap Gauss-Bonnet holonomy
    intro R α hR
    refine ⟨hint R α hR, ?_, ?_⟩
    · rw [hint R (Real.pi / 2) hR, Real.cos_pi_div_two]; ring
    · rw [hint R Real.pi hR, Real.cos_pi]; ring
  · -- (2) SO(2) commutativity and additivity
    intro θ₁ θ₂
    have hmul : ∀ a b : ℝ, rot2 a * rot2 b = rot2 (a + b) := fun a b => by
      ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [rot2, Real.cos_add, Real.sin_add]; (try ring))
    refine ⟨?_, hmul θ₁ θ₂, by rw [hmul θ₁ θ₂, hmul θ₂ θ₁, add_comm]⟩
    rw [Matrix.det_fin_two]; simp [rot2]
    nlinarith [Real.sin_sq_add_cos_sq θ₁]
  · -- (3) SO(3) non-commutativity
    let Rx : Matrix (Fin 3) (Fin 3) ℝ := ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]]
    let Ry : Matrix (Fin 3) (Fin 3) ℝ := ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]]
    change Rx.transpose * Rx = 1 ∧ Rx.det = 1 ∧ Ry.transpose * Ry = 1 ∧ Ry.det = 1 ∧ Rx * Ry ≠ Ry * Rx
    have hRxt : Rx.transpose = (![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]] : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hRyt : Ry.transpose = (![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]] : Matrix (Fin 3) (Fin 3) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hRxt, Rx])
    · rw [Matrix.det_fin_three]; simp [Rx]
    · ext i j; fin_cases i <;> fin_cases j <;>
        (rw [Matrix.mul_apply, Fin.sum_univ_three]; simp [hRyt, Ry])
    · rw [Matrix.det_fin_three]; simp [Ry]
    · intro h
      have h01 := congr_fun (congr_fun h 0) 1
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_three] at h01
      simp [Rx, Ry] at h01
  · -- (4) Sphere Euler characteristic chi(S^m) = 1 + (-1)^m
    intro m
    exact ⟨fun hm => by rw [Even.neg_one_pow hm]; norm_num,
      fun hm => by rw [Odd.neg_one_pow hm]; norm_num⟩
  · -- (5) Girard spherical triangle identity
    intro α β γ; ring
