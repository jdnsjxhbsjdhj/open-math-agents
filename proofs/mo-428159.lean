import OMAStatements.S_mo_428159

open TensorProduct OMA.S_mo_428159 in
theorem OMA.solution : type_of% @OMA.S_mo_428159.main := by
  intro k _ J _ _ _ F G _ _ _ _ _ _ Fmap Gmap
  have := Fintype.ofFinite J
  -- `E r η = ∑ j, (evaluation pairing of r j with η j)`
  let E : _ →ₗ[k] Module.Dual k (∀ j, F j →ₗ[k] G j) := LinearMap.lsum k _ k fun j =>
    (LinearMap.proj j).dualMap ∘ₗ lift (Module.Dual.transpose ∘ₗ LinearMap.applyₗ).flip
  have hE : ∀ j ϕ x η, E (Pi.single j (ϕ ⊗ₜ x)) η = ϕ (η j x) := by
    intros; rw [LinearMap.lsum_piSingle]; rfl
  -- the pairing is nondegenerate on the `η` side, and both sides have the same dimension
  have h : Function.Injective E.flip := fun η η' h => by
    ext j x
    exact Module.eval_apply_injective k (LinearMap.ext fun ϕ => by
      simpa [hE] using LinearMap.congr_fun h (Pi.single j (ϕ ⊗ₜ x)))
  have hb := (LinearMap.flip_bijective_iff₁ (V₁ := ∀ j, Module.Dual k (G j) ⊗[k] F j)).1
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      simp [Module.finrank_pi_fintype, Module.finrank_linearMap, mul_comm,
        Subspace.dual_finrank_eq (V := ∀ j, Module.Dual k (G j) ⊗[k] F j)])).1 h⟩
  -- natural transformations are exactly the annihilator of the image of the coend relations
  have hN : NatSpace Fmap Gmap = ((CoendRel Fmap Gmap).map E).dualCoannihilator :=
    SetLike.coe_injective <| by
    rw [CoendRel, Submodule.map_span, Submodule.coe_dualCoannihilator_span]
    ext η
    constructor
    · rintro h _ ⟨_, ⟨j, j', u, ϕ, x, rfl⟩, rfl⟩
      simp [map_sub E, hE, h u x]
    · intro h j j' u x
      exact Module.eval_apply_injective k (LinearMap.ext fun ϕ => by
        simpa [map_sub E, hE, sub_eq_zero] using h _ ⟨_, ⟨j, j', u, ϕ, x, rfl⟩, rfl⟩)
  refine ⟨(NatSpace Fmap Gmap).dualRestrict ∘ₗ E,
    Subspace.dualRestrict_surjective.comp hb.2, ?_, fun j ϕ x η => hE j ϕ x η.1⟩
  rw [LinearMap.ker_comp, Submodule.dualRestrict_ker_eq_dualAnnihilator, hN,
    Subspace.dualCoannihilator_dualAnnihilator_eq, Submodule.comap_map_eq_of_injective hb.1]
