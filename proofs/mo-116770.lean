import OMAStatements.S_mo_116770

open OMA.S_mo_116770

theorem OMA.solution : type_of% @OMA.S_mo_116770.main := by
  intro n A B _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f g α β hfg
    constructor
    · refine ⟨{
        toFun := fun x => ⟨α.symm x.1, by
          rw [LinearMap.mem_ker, hfg, α.apply_symm_apply, LinearMap.mem_ker.mp x.2, map_zero]⟩
        invFun := fun y => ⟨α y.1, by
          simp only [LinearMap.mem_ker]
          have hy := y.2
          simp only [LinearMap.mem_ker, hfg] at hy
          exact β.injective (by simpa using hy)⟩
        left_inv := fun x => Subtype.ext (α.apply_symm_apply x.1)
        right_inv := fun y => Subtype.ext (α.symm_apply_apply y.1)
        map_add' := fun x y => Subtype.ext (map_add α.symm x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_smul α.symm r x.1) }⟩
    · refine ⟨Submodule.Quotient.equiv (LinearMap.range f) (LinearMap.range g) β ?_⟩
      ext y
      simp only [Submodule.mem_map, LinearMap.mem_range, hfg]
      constructor
      · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
        exact ⟨α.symm a, by simp⟩
      · rintro ⟨a, rfl⟩
        exact ⟨f (α a), ⟨α a, rfl⟩, rfl⟩
  · intro f u
    constructor
    · ext x
      simp only [LinearMap.mem_ker, LinearMap.smul_apply]
      constructor
      · intro h
        have := congrArg (fun z => ((u⁻¹ : (ZMod n)ˣ) : ZMod n) • z) h
        simpa [smul_smul] using this
      · intro h
        simp [h]
    · ext y
      simp only [LinearMap.mem_range, LinearMap.smul_apply]
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨(u : ZMod n) • x, by simp⟩
      · rintro ⟨x, rfl⟩
        exact ⟨((u⁻¹ : (ZMod n)ˣ) : ZMod n) • x, by simp [smul_smul]⟩
  · intro b
    constructor
    · intro h a ha
      apply h
      ext y
      simpa using ha y
    · intro h a₁ a₂ ha
      have hsub : a₁ - a₂ = 0 := h (a₁ - a₂) fun y => by
        rw [map_sub, LinearMap.sub_apply, ha, sub_self]
      exact sub_eq_zero.mp hsub
  · refine ⟨{ toFun := fun x => 2 * x
              map_zero' := by decide
              map_add' := by intro x y; ring },
            AddMonoidHom.id (ZMod 4),
            ⟨2, by decide, by decide⟩,
            fun x hx => hx⟩
