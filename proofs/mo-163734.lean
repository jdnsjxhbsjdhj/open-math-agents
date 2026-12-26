import OMAStatements.S_mo_163734
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_163734.main := by
  intro n M
  dsimp only
  have hdet : (M.map (algebraMap ℚ ℝ)).det = (M.det : ℝ) := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rfl
  have htr : (M.map (algebraMap ℚ ℝ)).trace = (M.trace : ℝ) := by
    simp [Matrix.trace, Matrix.map_apply]
  have hdet_iff : M.det ≠ 0 ↔ (M.map (algebraMap ℚ ℝ)).det ≠ 0 := by
    rw [hdet]
    exact_mod_cast Iff.rfl
  have hinj_det : ∀ (K : Type) [Field K] (A : Matrix (Fin n) (Fin n) K),
      Function.Injective A.mulVec ↔ A.det ≠ 0 := by
    intro K _ A
    constructor
    · intro hinj h0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      exact hv_ne (hinj (hv0.trans (Matrix.mulVec_zero A).symm))
    · intro hne u v huv
      have h0 : A.mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      have hz : u - v = 0 := by
        by_contra hsub
        exact hne (Matrix.exists_mulVec_eq_zero_iff.mp ⟨u - v, hsub, h0⟩)
      exact sub_eq_zero.mp hz
  refine ⟨hdet, htr, hdet_iff, ?_⟩
  rw [hinj_det ℚ M, hinj_det ℝ (M.map (algebraMap ℚ ℝ)), hdet_iff]
