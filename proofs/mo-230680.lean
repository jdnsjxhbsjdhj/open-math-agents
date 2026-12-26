import OMAStatements.S_mo_230680
import Mathlib

namespace OMA_Helpers

theorem tors {Pic H2 : Type} [AddCommGroup Pic] [AddCommGroup H2] [Module ℝ H2] (f : Pic →+ H2)
    (L : Pic) (h : ∃ n : ℕ, 0 < n ∧ n • L = 0) : f L = 0 := by
  obtain ⟨n, hn, h⟩ := h
  have h1 : n • f L = 0 := by rw [← map_nsmul, h, map_zero]
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h1
  exact (smul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_230680.main := by
  intro Pic H2 _ _ _ f
  refine ⟨OMA_Helpers.tors f, map_neg f, ?_, ?_⟩
  · intro n m L K hn h
    have h1 : n • f L = m • f K := by rw [← map_nsmul, h, map_zsmul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ] at h1
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hn', one_smul]
  · intro T
    exact ⟨QuotientAddGroup.lift T f (fun L hL => OMA_Helpers.tors f L hL), fun L => rfl⟩
