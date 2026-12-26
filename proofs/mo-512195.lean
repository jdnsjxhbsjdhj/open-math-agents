import OMAStatements.S_mo_512195
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_512195.main := by
  intro K V _ _ _ _ W₁ W₂
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
  have h1 : Module.finrank K ↥W₁ ≤ Module.finrank K V := Submodule.finrank_le W₁
  have h2 : Module.finrank K ↥W₂ ≤ Module.finrank K V := Submodule.finrank_le W₂
  have hiff : W₁ ⊔ W₂ = ⊤ ↔
      Module.finrank K ↥(W₁ ⊓ W₂) + Module.finrank K V =
      Module.finrank K ↥W₁ + Module.finrank K ↥W₂ := by
    constructor
    · intro htop
      rw [htop, finrank_top] at hgrass
      omega
    · intro hdim
      have hsup : Module.finrank K ↥(W₁ ⊔ W₂) = Module.finrank K V := by omega
      exact Submodule.eq_top_of_finrank_eq hsup
  refine ⟨hiff, fun htop ↦ ?_⟩
  have hdim := hiff.mp htop
  omega
