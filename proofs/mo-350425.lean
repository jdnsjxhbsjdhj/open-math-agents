import OMAStatements.S_mo_350425

open OMA.S_mo_350425

theorem OMA.solution : type_of% @OMA.S_mo_350425.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G K V₁ V₂ _ _ _ _ _ _ _ _ ρ₁ ρ₂ e h g
    have he : e.conj (ρ₁ g) = ρ₂ g := by
      ext v
      simpa using h g (e.symm v)
    rw [← he]
    exact ⟨(LinearMap.trace_conj' (ρ₁ g) e).symm, (LinearMap.det_conj (ρ₁ g) e).symm⟩
  · intro K V₁ V₂ _ _ _ _ _ _ _ f g
    exact LinearMap.trace_tensorProduct' f g
  · intro G H ι _ _ P _ r ψ₁ ψ₂
    have hiff : (∀ i, (r i).comp ψ₁ = (r i).comp ψ₂) ↔
        (∀ g, ψ₁ g * (ψ₂ g)⁻¹ ∈ ⋂ i, ((r i).ker : Set H)) := by
      constructor
      · intro h g
        apply Set.mem_iInter.mpr
        intro i
        have hi := DFunLike.congr_fun (h i) g
        change r i (ψ₁ g) = r i (ψ₂ g) at hi
        change r i (ψ₁ g * (ψ₂ g)⁻¹) = 1
        rw [map_mul, map_inv, hi, mul_inv_cancel]
      · intro h i
        ext g
        have hi := Set.mem_iInter.mp (h g) i
        change r i (ψ₁ g * (ψ₂ g)⁻¹) = 1 at hi
        rw [map_mul, map_inv] at hi
        exact mul_inv_eq_one.mp hi
    refine ⟨hiff, ?_⟩
    intro hk h
    ext g
    have hg := hiff.mp h g
    rw [hk, Set.mem_singleton_iff] at hg
    exact mul_inv_eq_one.mp hg
