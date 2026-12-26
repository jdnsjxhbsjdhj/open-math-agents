import OMAStatements.S_mo_108491

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_108491.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C _ _ _ _ _ _ X hX
    refine ⟨_, _, contractible_distinguished₁ X, contractible_distinguished X, rfl, rfl, ?_⟩
    refine ⟨{ hom₁ := 0, hom₂ := 𝟙 X, hom₃ := 0,
               comm₃ := zero_comp.trans zero_comp.symm }, rfl, rfl, ?_⟩
    intro h
    exact hX ((IsZero.iff_id_eq_zero X).2 h)
  · intro C _ _ _ _ _ _ T T' hT hT' horth f h1 h2
    obtain ⟨g', hg'⟩ := Triangle.coyoneda_exact₂ T' hT' f h2
    have e1 : (T.mor₁ ≫ g') ≫ T'.mor₁ = 0 := by rw [Category.assoc, ← hg', h1]
    obtain ⟨m, hm⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT') (T.mor₁ ≫ g') e1
    have hm0 : m = 0 := horth m
    have e2 : T.mor₁ ≫ g' = 0 := by
      have hm1 := hm
      rw [hm0, zero_comp] at hm1
      exact hm1
    obtain ⟨h, hh⟩ := Triangle.yoneda_exact₂ T hT g' e2
    have fac : f = T.mor₂ ≫ h ≫ T'.mor₁ := by rw [hg', hh, Category.assoc]
    refine ⟨⟨h, fac⟩, fun hz => ?_⟩
    rw [fac, hz h, zero_comp, comp_zero]
  · intro C D E _ _ _ _ _ L R _ adj I hLI X Y g
    have e : (adj.homEquiv _ _).symm g = 0 := (hLI X).eq_of_src _ _
    have : g = adj.homEquiv _ _ ((adj.homEquiv _ _).symm g) := by simp
    rw [this, e, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]
