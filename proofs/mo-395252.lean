import OMAStatements.S_mo_395252
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_395252.main := by
  constructor
  · intro A B _ _ _ _ e S
    have hmap : Submodule.span ℚ (e '' S) = (Submodule.span ℚ S).map e.toLinearMap :=
      (Submodule.map_span e.toLinearMap S).symm
    refine ⟨?_, fun hS T hST ↦ ?_⟩
    · rw [hmap]
      constructor
      · intro h; rw [h, Submodule.map_top, LinearMap.range_eq_top]; exact e.surjective
      · intro h
        ext a; constructor
        · intro _; trivial
        · intro _
          have ha : e a ∈ (Submodule.span ℚ S).map e.toLinearMap := by rw [h]; trivial
          obtain ⟨a', ha', heq⟩ := ha
          rwa [e.injective heq] at ha'
    · have hle : Submodule.span ℚ (e '' S) ≤ Submodule.span ℚ T := by
        rw [Submodule.span_le]
        rintro _ ⟨s, hs, rfl⟩
        exact hST s hs
      have htop : Submodule.span ℚ (e '' S) = ⊤ := by
        rw [hmap, hS, Submodule.map_top, LinearMap.range_eq_top]; exact e.surjective
      exact top_unique (htop ▸ hle)
  · let e : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
      { toFun := fun v ↦ (2 : ℚ) • v
        invFun := fun v ↦ (1 / 2 : ℚ) • v
        left_inv := fun v ↦ by ext i; dsimp; ring
        right_inv := fun v ↦ by ext i; dsimp; ring
        map_add' := fun u v ↦ by ext i; dsimp; ring
        map_smul' := fun r v ↦ by ext i; dsimp; ring }
    let e0 : Fin 2 → ℚ := fun i ↦ if i = 0 then 1 else 0
    let e1 : Fin 2 → ℚ := fun i ↦ if i = 1 then 1 else 0
    refine ⟨e, {e0, e1}, ?_, ?_⟩
    · rw [eq_top_iff]
      intro v _
      have hv : v = v 0 • e0 + v 1 • e1 := by
        ext i; fin_cases i <;> simp [e0, e1]
      rw [hv]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
    · intro hsub
      have hmem : e e0 ∈ ({e0, e1} : Set (Fin 2 → ℚ)) := hsub ⟨e0, Or.inl rfl, rfl⟩
      rcases hmem with h | h
      · have h0 := congrFun h 0; dsimp [e, e0] at h0; norm_num at h0
      · have h0 := congrFun h 0; dsimp [e, e0, e1] at h0; norm_num at h0
