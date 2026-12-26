import OMAStatements.S_mo_46469
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_46469.main := by
  intro p hp V _ _ _
  dsimp only
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L
    exact ⟨0, fun v hv ↦ by simpa using hv, fun v hv ↦ by simpa using hv⟩
  · rintro L₁ L₂ ⟨k, h12, h21⟩
    exact ⟨k, h21, h12⟩
  · rintro L₁ L₂ L₃ ⟨k₁, h12, h21⟩ ⟨k₂, h23, h32⟩
    refine ⟨k₁ + k₂, ?_, ?_⟩
    · intro v hv
      have h1 := h23 _ (h12 v hv)
      rwa [smul_smul, ← pow_add, add_comm] at h1
    · intro v hv
      have h1 := h21 _ (h32 v hv)
      rwa [smul_smul, ← pow_add] at h1
  · rintro L₁ L₂ ⟨k, h12, h21⟩
    have hsub : ∀ (A B : Submodule ℤ_[p] V), (∀ v ∈ A, (p : ℚ_[p]) ^ k • v ∈ B) →
        Submodule.span ℚ_[p] (A : Set V) ≤ Submodule.span ℚ_[p] (B : Set V) := by
      intro A B hAB
      refine Submodule.span_le.mpr fun v hv ↦ ?_
      have hmem : (p : ℚ_[p]) ^ k • v ∈ Submodule.span ℚ_[p] (B : Set V) :=
        Submodule.subset_span (hAB v hv)
      have hinv := (Submodule.span ℚ_[p] (B : Set V)).smul_mem (((p : ℚ_[p]) ^ k)⁻¹) hmem
      rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero k hp_ne), one_smul] at hinv
    exact le_antisymm (hsub L₁ L₂ h12) (hsub L₂ L₁ h21)
