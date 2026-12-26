import OMAStatements.S_mo_370229
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_370229.main := by
  constructor
  · intro N _ _ pair K H hK hH
    let t : ℝ := -(pair K) / pair H
    have ht0 : pair (K + t • H) = 0 := by
      rw [map_add, map_smul, smul_eq_mul]
      dsimp only [t]
      field_simp [hH.ne']
      ring
    refine ⟨⟨t, ht0, fun t' ht' ↦ ?_⟩, div_pos (neg_pos.mpr hK) hH, fun s ↦ ?_⟩
    · dsimp only at ht'
      rw [map_add, map_smul, smul_eq_mul] at ht'
      dsimp only [t]
      field_simp [hH.ne']
      linarith
    · rw [map_add, map_smul, smul_eq_mul]
      constructor
      · intro hpos
        rw [div_lt_iff₀ hH]
        linarith
      · intro hlt
        rw [div_lt_iff₀ hH] at hlt
        linarith
  · intro N N' _ _ B NE
    dsimp only
    refine ⟨fun c _ ↦ by simp, fun D₁ D₂ h1 h2 c hc ↦ ?_, fun a D ha hD c hc ↦ ?_⟩
    · change 0 ≤ (B (D₁ + D₂)) c
      rw [map_add]; exact add_nonneg (h1 c hc) (h2 c hc)
    · change 0 ≤ (B (a • D)) c
      rw [map_smul]; exact mul_nonneg ha (hD c hc)
