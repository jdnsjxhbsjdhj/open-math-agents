import OMAStatements.S_mo_488165
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_488165.main := by
  intro R A V W _ _ _ _ _ _ ρ σ Φ hinter
  have ha : ∀ (a : A) (v : V), Φ (ρ a v) = σ a (Φ v) := fun a v ↦
    congrArg (fun f : V →ₗ[R] W ↦ f v) (hinter a)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro χ v hv a
    rw [← ha a v, hv a, map_smul]
  · intro a v hv
    change Φ (ρ a v) = 0
    rw [ha a v, hv, map_zero]
  · rintro a _ ⟨v, rfl⟩
    exact ⟨ρ a v, ha a v⟩
  · intro hinj a h0
    ext v
    apply hinj
    rw [ha a v, h0]; simp
  · intro hsurj a h0
    ext w
    obtain ⟨v, rfl⟩ := hsurj w
    rw [← ha a v, h0]; simp
