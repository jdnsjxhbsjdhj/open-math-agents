import OMAStatements.S_mo_110570
import Mathlib

open OMA.S_mo_110570

theorem OMA.solution : type_of% @OMA.S_mo_110570.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro chiO K2 m; unfold surfChi; ring
  · intro chiO K2
    refine ⟨by simp [surfChi], by simp [surfChi], fun hK m₁ m₂ hm1 hlt => ?_⟩
    unfold surfChi
    have h1 : (1 : ℚ) ≤ (m₁ : ℚ) := by exact_mod_cast hm1
    have h2 : (m₁ : ℚ) < (m₂ : ℚ) := by exact_mod_cast hlt
    have hprod : 0 < ((m₂ : ℚ) - (m₁ : ℚ)) * ((m₁ : ℚ) + (m₂ : ℚ) - 1) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [mul_pos hK hprod]
  · intro chiO DD DK K2; unfold surfChi; ring
  · intro K2 c2 r; exact ⟨by ring, fun chiO h => by omega⟩
  · rintro chiO DD DK ⟨c, hc⟩
    unfold surfChi at hc
    have hq : ((2 * (c - chiO) : ℤ) : ℚ) = ((DD - DK : ℤ) : ℚ) := by
      push_cast; linarith
    have hz : 2 * (c - chiO) = DD - DK := by exact_mod_cast hq
    exact ⟨c - chiO, hz.symm⟩
