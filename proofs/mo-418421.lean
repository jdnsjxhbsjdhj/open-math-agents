import OMAStatements.S_mo_418421
import Mathlib

open CategoryTheory OMA.S_mo_418421

private lemma weightedCone_ext {J : Type u} [Category.{v} J] {C : Type u} [Category.{v} C]
    {W : J ⥤ Type v} {D : J ⥤ C} {X : C} {c₁ c₂ : WeightedCone W D X}
    (h : ∀ j w, c₁.leg j w = c₂.leg j w) : c₁ = c₂ := by
  cases c₁; cases c₂
  congr 1; funext j w; exact h j w

theorem OMA.solution : type_of% @OMA.S_mo_418421.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro J _ C _ W D L₁ L₂ c₁ c₂ h₁ h₂
    rcases h₂ L₁ c₁ with ⟨f, hf, hf_uniq⟩
    rcases h₁ L₂ c₂ with ⟨g, hg, _⟩
    have hfg : f ≫ g = 𝟙 L₁ := by
      apply (h₁ L₁ c₁).unique
      · apply weightedCone_ext; intro j w
        change (f ≫ g) ≫ c₁.leg j w = c₁.leg j w
        rw [Category.assoc]
        have hg' : g ≫ c₁.leg j w = c₂.leg j w := congrFun (congrFun (congrArg WeightedCone.leg hg) j) w
        have hf' : f ≫ c₂.leg j w = c₁.leg j w := congrFun (congrFun (congrArg WeightedCone.leg hf) j) w
        rw [hg', hf']
      · apply weightedCone_ext; intro j w; exact Category.id_comp _
    have hgf : g ≫ f = 𝟙 L₂ := by
      apply (h₂ L₂ c₂).unique
      · apply weightedCone_ext; intro j w
        change (g ≫ f) ≫ c₂.leg j w = c₂.leg j w
        rw [Category.assoc]
        have hf' : f ≫ c₂.leg j w = c₁.leg j w := congrFun (congrFun (congrArg WeightedCone.leg hf) j) w
        have hg' : g ≫ c₁.leg j w = c₂.leg j w := congrFun (congrFun (congrArg WeightedCone.leg hg) j) w
        rw [hf', hg']
      · apply weightedCone_ext; intro j w; exact Category.id_comp _
    refine ⟨⟨f, g, hfg, hgf⟩, hf, ?_⟩
    intro e' he'
    apply Iso.ext
    exact hf_uniq e'.hom he'
  · intro J _ C _ D L c
    constructor
    · intro hW X cx
      let cw : WeightedCone (constUnitWeight J) D X :=
        { leg := fun j _ => cx.leg j
          naturality := fun u _ => (cx.w u).symm }
      rcases hW X cw with ⟨f, hf, huniq⟩
      refine ⟨f, fun j => congrFun (congrFun (congrArg WeightedCone.leg hf) j) PUnit.unit, ?_⟩
      intro g hg
      exact huniq g (weightedCone_ext fun j w => by cases w; exact hg j)
    · intro hC X cw
      let cx : RawCone D X :=
        { leg := fun j => cw.leg j PUnit.unit
          w := fun u => (cw.naturality u PUnit.unit).symm }
      rcases hC X cx with ⟨f, hf, huniq⟩
      refine ⟨f, weightedCone_ext fun j w => by cases w; exact hf j, ?_⟩
      intro g hg
      exact huniq g (fun j => congrFun (congrFun (congrArg WeightedCone.leg hg) j) PUnit.unit)
  · intro J _ C _ D j₀ X c
    refine ⟨c.leg j₀ (𝟙 j₀), ?_, ?_⟩
    · apply weightedCone_ext
      intro j w
      change c.leg j₀ (𝟙 j₀) ≫ D.map w = c.leg j w
      have := c.naturality (show j₀ ⟶ j from w) (𝟙 j₀)
      change c.leg j (𝟙 j₀ ≫ (show j₀ ⟶ j from w)) = c.leg j₀ (𝟙 j₀) ≫ D.map (show j₀ ⟶ j from w) at this
      rw [Category.id_comp] at this
      exact this.symm
    · intro g hg
      have := congrFun (congrFun (congrArg WeightedCone.leg hg) j₀) (𝟙 j₀)
      change g ≫ D.map (𝟙 j₀) = c.leg j₀ (𝟙 j₀) at this
      rwa [D.map_id, Category.comp_id] at this
  · intro J _ C _ W D L c hW A
    refine ⟨
      { toFun := fun f => c.precomp f
        invFun := fun ca => Classical.choose (hW A ca)
        left_inv := fun f =>
          (Classical.choose_spec (hW A (c.precomp f))).2 f rfl |>.symm
        right_inv := fun ca => (Classical.choose_spec (hW A ca)).1 }⟩
  · intro J _ C _ F G
    refine ⟨
      { toFun := fun η => ⟨η.app, fun u => η.naturality u⟩
        invFun := fun α => ⟨α.1, fun _ _ u => α.2 u⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }⟩
