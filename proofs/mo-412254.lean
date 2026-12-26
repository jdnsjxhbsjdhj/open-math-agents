import OMAStatements.S_mo_412254
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412254.main := by
  intro A C₀ C₀' H H' _ _ _ _ _ ρ ρ' cl cl' e hρ hρ' hcl hcl' h
  have hker : ∀ a, ρ a = 0 ↔ ρ' a = 0 := by
    intro a
    constructor
    · intro ha
      apply hcl'
      rw [← h a, ha, map_zero, map_zero, map_zero]
    · intro ha
      apply hcl
      apply e.injective
      rw [h a, ha, map_zero, map_zero, map_zero]
  have key : ∀ x : C₀, ∃ y : C₀', cl' y = e (cl x) := by
    intro x
    obtain ⟨a, rfl⟩ := hρ x
    exact ⟨ρ' a, (h a).symm⟩
  choose f hf using key
  have hfρ : ∀ a, f (ρ a) = ρ' a := fun a => hcl' (by rw [hf, h])
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      apply hcl
      apply e.injective
      rw [← hf x, ← hf y, hxy]
    · intro y
      obtain ⟨a, rfl⟩ := hρ' y
      exact ⟨ρ a, hfρ a⟩
  let g : C₀ →+* C₀' :=
    { toFun := f
      map_one' := hcl' (by simp [hf])
      map_mul' := fun x y => hcl' (by simp [hf])
      map_zero' := hcl' (by simp [hf])
      map_add' := fun x y => hcl' (by simp [hf]) }
  refine ⟨?_, RingEquiv.ofBijective g hbij, ⟨hfρ, hf⟩, ?_⟩
  · ext a
    exact hker a
  · rintro ψ ⟨_, h2⟩
    ext x
    exact hcl' ((h2 x).trans (hf x).symm)
