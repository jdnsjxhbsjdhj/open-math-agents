import OMAStatements.S_mo_492551
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_492551.main := by
  constructor
  · intro Pic _ K L₀ h0
    let e : {L : Pic // 2 • L = K} ≃ {T : Pic // 2 • T = 0} :=
      { toFun := fun ⟨L, hL⟩ ↦ ⟨L - L₀, by rw [nsmul_sub, hL, h0, sub_self]⟩
        invFun := fun ⟨T, hT⟩ ↦ ⟨T + L₀, by rw [nsmul_add, hT, h0, zero_add]⟩
        left_inv := fun ⟨L, _⟩ ↦ Subtype.ext (by abel)
        right_inv := fun ⟨T, _⟩ ↦ Subtype.ext (by abel) }
    refine ⟨⟨e⟩, fun L₁ L₂ h1 h2 ↦ by rw [nsmul_sub, h1, h2, sub_self]⟩
  · intro g hg ⟨k, hk⟩
    dsimp only
    have hdiv : g / 3 = k := by omega
    rw [hdiv, hk]
    exact ⟨by omega, by omega, by omega, fun h6 ↦ by omega⟩
