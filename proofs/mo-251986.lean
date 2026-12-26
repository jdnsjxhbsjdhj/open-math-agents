import OMAStatements.S_mo_251986
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251986.main := by
  intro K _ G _ V₁ V₂ _ _ _ _ F₁ F₂ α ρ₁ ρ₂ hanti₁ hanti₂ hmap hρ₁ hρ₂ heq
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have hmem : ∀ q : ℤ, ∀ v : V₁, v ∈ F₁ q ↔ α v ∈ F₂ q := by
      intro q v
      rw [← hmap q, Submodule.mem_map]
      constructor
      · intro hv; exact ⟨v, hv, rfl⟩
      · rintro ⟨w, hw, hwa⟩; exact α.injective hwa ▸ hw
    let f : F₁ p →ₗ[K] F₂ p :=
      { toFun := fun x ↦ ⟨α x.1, (hmem p x.1).mp x.2⟩
        map_add' := fun x y ↦ Subtype.ext (map_add α x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul α c x.1) }
    let g : F₂ p →ₗ[K] F₁ p :=
      { toFun := fun y ↦ ⟨α.symm y.1, (hmem p (α.symm y.1)).mpr (by simp [y.2])⟩
        map_add' := fun x y ↦ Subtype.ext (map_add α.symm x.1 y.1)
        map_smul' := fun c x ↦ Subtype.ext (map_smul α.symm c x.1) }
    let s₁ := (F₁ (p + 1)).comap (F₁ p).subtype
    let s₂ := (F₂ (p + 1)).comap (F₂ p).subtype
    have hf : s₁ ≤ s₂.comap f := fun x hx ↦ (hmem (p + 1) x.1).mp hx
    have hg : s₂ ≤ s₁.comap g := fun y hy ↦ (hmem (p + 1) (α.symm y.1)).mpr (by
      change y.1 ∈ F₂ (p + 1) at hy; simp [hy])
    let ef : (F₁ p ⧸ s₁) →ₗ[K] (F₂ p ⧸ s₂) := Submodule.mapQ s₁ s₂ f hf
    let eg : (F₂ p ⧸ s₂) →ₗ[K] (F₁ p ⧸ s₁) := Submodule.mapQ s₂ s₁ g hg
    let e : (F₁ p ⧸ s₁) ≃ₗ[K] (F₂ p ⧸ s₂) :=
      LinearEquiv.ofLinearMap ef eg
        (Submodule.linearMap_qext s₂ <| LinearMap.ext fun y ↦ by
          change (s₁.mapQ s₂ f hf) ((s₂.mapQ s₁ g hg) (Submodule.Quotient.mk y)) = Submodule.Quotient.mk y
          rw [Submodule.mapQ_apply, Submodule.mapQ_apply]
          exact congrArg Submodule.Quotient.mk (Subtype.ext (α.apply_symm_apply y.1)))
        (Submodule.linearMap_qext s₁ <| LinearMap.ext fun x ↦ by
          change (s₂.mapQ s₁ g hg) ((s₁.mapQ s₂ f hf) (Submodule.Quotient.mk x)) = Submodule.Quotient.mk x
          rw [Submodule.mapQ_apply, Submodule.mapQ_apply]
          exact congrArg Submodule.Quotient.mk (Subtype.ext (α.symm_apply_apply x.1)))
    refine ⟨e, fun x ↦ ?_, fun gr x ↦ ?_⟩
    · change (s₁.mapQ s₂ f hf) (Submodule.Quotient.mk x) = Submodule.Quotient.mk _
      rw [Submodule.mapQ_apply]; rfl
    · change (s₁.mapQ s₂ f hf) (Submodule.Quotient.mk _) = Submodule.Quotient.mk _
      rw [Submodule.mapQ_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (heq gr x.1))
  · intro hfd N h0 hN
    have hstep : ∀ p : ℕ,
        Module.finrank K (F₁ p ⧸ (F₁ ((p : ℤ) + 1)).comap (F₁ p).subtype) +
          Module.finrank K (F₁ ((p : ℤ) + 1)) = Module.finrank K (F₁ p) := by
      intro p
      let s := (F₁ ((p : ℤ) + 1)).comap (F₁ p).subtype
      have hle : F₁ ((p : ℤ) + 1) ≤ F₁ p := hanti₁ (by omega)
      have heq_sub : Module.finrank K s = Module.finrank K (F₁ ((p : ℤ) + 1)) := by
        let eqv : s ≃ₗ[K] F₁ ((p : ℤ) + 1) :=
          { toFun := fun x ↦ ⟨x.1.1, x.2⟩
            invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩
            left_inv := fun x ↦ rfl
            right_inv := fun y ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        exact eqv.finrank_eq
      rw [← heq_sub]
      exact Submodule.finrank_quotient_add_finrank s
    have htel : ∀ m : ℕ,
        ∑ p ∈ Finset.range m, Module.finrank K (F₁ p ⧸ (F₁ ((p : ℤ) + 1)).comap (F₁ p).subtype) +
          Module.finrank K (F₁ m) = Module.finrank K (F₁ 0) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_assoc]
        have hs := hstep m
        push_cast at hs ⊢
        omega
    have := htel (N + 1)
    rw [show ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 by push_cast; rfl, hN, h0] at this
    simpa [finrank_bot, finrank_top] using this
  · intro A _ _ D M _ _ _ _ nabla f _ hcomm m hm
    rw [LinearMap.mem_ker] at hm ⊢
    rw [hcomm, hm, map_zero]
