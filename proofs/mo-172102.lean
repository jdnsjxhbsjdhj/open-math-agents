import OMAStatements.S_mo_172102
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_172102.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ _
    let S : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, 1], ![1, 0]]
    let T : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, -1], ![1, -1]]
    change S * S = 1 ∧ (¬ ∃ c : R, S = c • (1 : Matrix (Fin 2) (Fin 2) R)) ∧
      T ^ 3 = 1 ∧ (¬ ∃ c : R, T = c • (1 : Matrix (Fin 2) (Fin 2) R)) ∧
      (¬ ∃ c : R, T ^ 2 = c • (1 : Matrix (Fin 2) (Fin 2) R))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [S]
    · rintro ⟨c, hc⟩
      have h01 := congrFun (congrFun hc 0) 1
      simp [S] at h01
    · rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two]
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [T, Matrix.mul_apply, Fin.sum_univ_two]
    · rintro ⟨c, hc⟩
      have h10 := congrFun (congrFun hc 1) 0
      simp [T] at h10
    · rw [pow_two]
      rintro ⟨c, hc⟩
      have h01 := congrFun (congrFun hc 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_two] at h01
      simp [T] at h01
  · intro p hp
    let U : Polynomial (ZMod p) → Matrix (Fin 2) (Fin 2) (Polynomial (ZMod p)) :=
      fun a ↦ Matrix.of ![![1, a], ![0, 1]]
    change (∀ a b, U a * U b = U (a + b)) ∧ (∀ a, U a ^ p = 1) ∧
      (∀ a, (∃ c : Polynomial (ZMod p), U a = c • 1) ↔ a = 0)
    have hmul : ∀ a b : Polynomial (ZMod p), U a * U b = U (a + b) := by
      intro a b
      refine Matrix.ext fun i j ↦ ?_
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [U, add_comm]
    have hpow : ∀ (a : Polynomial (ZMod p)) (k : ℕ),
        U a ^ k = U ((k : Polynomial (ZMod p)) * a) := by
      intro a k
      induction k with
      | zero =>
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [U]
      | succ k ih =>
        rw [pow_succ, ih, hmul]
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [U, Nat.cast_succ, add_mul]
    refine ⟨hmul, fun a ↦ ?_, fun a ↦ ?_⟩
    · rw [hpow]
      have hp0 : (p : Polynomial (ZMod p)) = 0 := by
        simpa using (CharP.cast_eq_zero (Polynomial (ZMod p)) p)
      rw [hp0, zero_mul]
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;> simp [U]
    · constructor
      · rintro ⟨c, hc⟩
        have h01 := congrFun (congrFun hc 0) 1
        simpa [U] using h01
      · rintro rfl
        refine ⟨1, ?_⟩
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [U]
  · intro R _ c x y
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
