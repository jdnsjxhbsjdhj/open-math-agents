import OMAStatements.S_mo_96448
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_96448.main := by
  intro K G V W _ _ _ _ _ _ ρ σ
  constructor
  · let H : Submodule K (V →ₗ[K] W) :=
      { carrier := {f | ∀ g v, f (ρ g v) = σ g (f v)}
        zero_mem' := fun g v ↦ by simp
        add_mem' := fun {f₁ f₂} h1 h2 g v ↦ by simp [h1 g v, h2 g v]
        smul_mem' := fun c {f} hf g v ↦ by simp [hf g v] }
    refine ⟨H, fun _ ↦ Iff.rfl, fun f hf ↦ ⟨?_, ?_⟩⟩
    · intro g v hv
      rw [LinearMap.mem_ker] at hv ⊢
      rw [hf g v, hv, map_zero]
    · rintro g _ ⟨v, rfl⟩
      exact ⟨ρ g v, hf g v⟩
  · let E : Subalgebra K (Module.End K V) :=
      { carrier := {f | ∀ g v, f (ρ g v) = ρ g (f v)}
        mul_mem' := fun {f₁ f₂} h1 h2 g v ↦ by
          change f₁ (f₂ (ρ g v)) = ρ g (f₁ (f₂ v))
          rw [h2 g v, h1 g (f₂ v)]
        one_mem' := fun _ _ ↦ rfl
        add_mem' := fun {f₁ f₂} h1 h2 g v ↦ by simp [h1 g v, h2 g v]
        zero_mem' := fun _ _ ↦ by simp
        algebraMap_mem' := fun c g v ↦ by
          change c • ρ g v = ρ g (c • v)
          exact (map_smul (ρ g) c v).symm }
    exact ⟨E, fun _ ↦ Iff.rfl⟩
