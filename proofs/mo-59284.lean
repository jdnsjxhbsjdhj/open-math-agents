import OMAStatements.S_mo_59284
import Mathlib
-- ID: mo-59284
-- UTC: 2026-12-25T10:52:35Z
-- SHA: 6750a6bfdb8bd43a64d837137e1f3a89c2a82394
-- Model: GPT-6

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_59284.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ s n x g hx hn hg
    let v := fun i => g i 0
    let a := g.map s
    have ha : IsUnit a.det := by
      change IsUnit (s.mapMatrix g).det
      rw [← s.map_det]
      exact hg.map s
    let B := a⁻¹ * x * g
    constructor
    · intro h
      change ∀ i, i ≠ 0 → B i 0 = 0 at h
      have hb : a * B = x * g := by
        unfold B
        rw [← mul_assoc, ← mul_assoc, mul_nonsing_inv a ha, one_mul]
      have hv : x *ᵥ v = B 0 0 • (s ∘ v) := by
        funext i
        change (x * g) i 0 = B 0 0 * a i 0
        rw [← hb, Matrix.mul_apply, Finset.sum_eq_single 0, mul_comm]
        · intro j _ hj
          rw [h j hj, mul_zero]
        · simp
      change x *ᵥ v = 0
      by_cases hc : B 0 0 = 0
      · rw [hv, hc, zero_smul]
      obtain ⟨k, hk⟩ := hn
      have hz : (x ^ k) *ᵥ v = 0 := by rw [hk, zero_mulVec]
      clear hk
      induction k with
      | zero =>
        rw [pow_zero, one_mulVec] at hz
        rw [hz, mulVec_zero]
      | succ k ih =>
        rw [pow_succ, ← mulVec_mulVec, hv, mulVec_smul] at hz
        have h0 := (smul_eq_zero.mp hz).resolve_left hc
        apply ih
        funext i
        apply s.injective
        rw [s.map_mulVec, Matrix.map_pow, hx, h0]
        simp
    · intro h i _
      change x *ᵥ v = 0 at h
      change ((a⁻¹ * x) *ᵥ v) i = 0
      rw [← mulVec_mulVec, h, mulVec_zero]
      rfl
  · intro R _ q t
    simp [Matrix.inv_def, det_fin_two, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  · intro R _ _ q t
    simp [Matrix.inv_def, det_fin_two, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
