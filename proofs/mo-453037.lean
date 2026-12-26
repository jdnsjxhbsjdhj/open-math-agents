import OMAStatements.S_mo_453037
import Mathlib

open OMA.S_mo_453037

theorem OMA.solution : type_of% @OMA.S_mo_453037.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V _ dot K E e k hKE hEK hEE
    have h1 : dot (K + E) E = -1 := by
      rw [map_add, AddMonoidHom.add_apply, hKE, hEE, zero_add]
    have h2 : dot (K + E) (K + E) = dot K K - 1 := by
      rw [map_add, h1, map_add, AddMonoidHom.add_apply, hEK]
      ring
    exact ⟨h1, h2, by linarith, by ring⟩
  · intro V _ dot K E D' m t hKE hEE hdE heq
    have h := congrArg (fun v : V => dot v E) heq
    simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.zsmul_apply,
      hKE, hEE, zsmul_eq_mul, Int.cast_id] at h
    omega
  · intro χ K2 m
    have h2 : (2 : ℤ) ∣ m * (m - 1) := by
      rcases Int.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (m - 1), by rw [ht]; ring⟩
      · exact ⟨m * t, by rw [ht]; ring⟩
    refine ⟨h2, fun hK2 hm => ?_⟩
    unfold pGen
    have hstep : (m + 1) * (m + 1 - 1) * K2 = m * (m - 1) * K2 + 2 * (m * K2) := by ring
    obtain ⟨q, hq⟩ := h2
    have hq1 : m * (m - 1) * K2 = 2 * (q * K2) := by rw [hq]; ring
    have hq2 : (m + 1) * (m + 1 - 1) * K2 = 2 * (q * K2 + m * K2) := by linarith
    rw [hq1, hq2, Int.mul_ediv_cancel_left _ (by norm_num),
      Int.mul_ediv_cancel_left _ (by norm_num)]
    nlinarith
  · dsimp only
    exact ⟨by simp [show ¬ Even (1 : ℕ) by decide], by simp [show Even (2 : ℕ) by decide],
      by simp [show ¬ Even (3 : ℕ) by decide], by simp [show Even (4 : ℕ) by decide]⟩
