import OMAStatements.S_mo_102742
import Mathlib

open OMA.S_mo_102742

theorem OMA.solution : type_of% @OMA.S_mo_102742.main := by
  have hlag : ∀ a b : Fin 3 → ℝ, s2Curv a b = dot3 (cross3 a b) (cross3 a b) := fun a b => by
    unfold s2Curv dot3 cross3; ring
  have hnn : ∀ a b : Fin 3 → ℝ, 0 ≤ s2Curv a b := fun a b => by
    rw [hlag]; unfold dot3
    nlinarith [sq_nonneg (cross3 a b 0), sq_nonneg (cross3 a b 1), sq_nonneg (cross3 a b 2)]
  have hzero : ∀ a b : Fin 3 → ℝ, s2Curv a b = 0 ↔ cross3 a b = 0 := fun a b => by
    rw [hlag]; unfold dot3
    constructor
    · intro h
      have h0 : cross3 a b 0 = 0 := by nlinarith [sq_nonneg (cross3 a b 0), sq_nonneg (cross3 a b 1), sq_nonneg (cross3 a b 2)]
      have h1 : cross3 a b 1 = 0 := by nlinarith [sq_nonneg (cross3 a b 0), sq_nonneg (cross3 a b 1), sq_nonneg (cross3 a b 2)]
      have h2 : cross3 a b 2 = 0 := by nlinarith [sq_nonneg (cross3 a b 0), sq_nonneg (cross3 a b 1), sq_nonneg (cross3 a b 2)]
      ext i; fin_cases i <;> assumption
    · intro h; simp [h]
  refine ⟨fun a b => ⟨hlag a b, hnn a b, hzero a b⟩, ?_, ?_, ?_⟩
  · intro u v
    unfold prodCurv
    constructor
    · exact add_nonneg (hnn u.1 v.1) (hnn u.2 v.2)
    · constructor
      · intro h
        have h1 : s2Curv u.1 v.1 = 0 := by linarith [hnn u.1 v.1, hnn u.2 v.2]
        have h2 : s2Curv u.2 v.2 = 0 := by linarith [hnn u.1 v.1, hnn u.2 v.2]
        exact ⟨(hzero u.1 v.1).mp h1, (hzero u.2 v.2).mp h2⟩
      · rintro ⟨h1, h2⟩
        rw [(hzero u.1 v.1).mpr h1, (hzero u.2 v.2).mpr h2, add_zero]
  · intro a b
    refine ⟨by simp [prodCurv, s2Curv, dot3], fun ha hb hab => ?_⟩
    exact ⟨by simp only [prodCurv, s2Curv, ha, hb, hab]; simp [dot3],
      by simp only [prodCurv, s2Curv, ha, hb, hab]; simp [dot3]⟩
  · refine ⟨by norm_num, fun a b => ?_⟩
    have h1 : (-1 : ℤ) ^ (2 * a) = 1 := by rw [pow_mul]; norm_num
    have h2 : (-1 : ℤ) ^ (2 * b) = 1 := by rw [pow_mul]; norm_num
    rw [h1, h2]; norm_num
