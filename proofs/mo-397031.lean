import OMAStatements.S_mo_397031
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397031.main := by
  intro K _ C _ _ d hd2
  refine ⟨?_, ?_, ?_⟩
  · rintro i _ ⟨x, rfl⟩
    change d (i + 1) (d i x) = 0
    exact congrArg (fun f : C i →ₗ[K] C (i + 2) ↦ f x) (hd2 i)
  · intro m
    dsimp only
    refine ⟨by ext; simp, ?_, fun x ↦ ?_⟩
    · ext y
      simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨z, hz⟩, ⟨x, hx⟩, rfl⟩
        exact ⟨x, congrArg Subtype.val hx⟩
      · rintro ⟨x, rfl⟩
        have hmem : d m x ∈ LinearMap.ker (d (m + 1)) :=
          congrArg (fun f : C m →ₗ[K] C (m + 2) ↦ f x) (hd2 m)
        exact ⟨⟨d m x, hmem⟩, ⟨x, rfl⟩, rfl⟩
    · constructor
      · intro h; exact congrArg Subtype.val h
      · intro h; exact Subtype.ext h
  · intro V _ _ _
    exact Module.finrank_zero_of_subsingleton
