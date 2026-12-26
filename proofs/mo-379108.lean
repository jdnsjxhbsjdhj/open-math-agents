import OMAStatements.S_mo_379108
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_379108.main := by
  have hprod : ∀ {X Y : Type _} [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y),
      Nonempty (FundamentalGroup (X × Y) (x₀, y₀) ≃*
        (FundamentalGroup X x₀ × FundamentalGroup Y y₀)) := by
    intro X Y _ _ x₀ y₀
    refine ⟨{
      toFun := fun p => (Path.Homotopic.projLeft p, Path.Homotopic.projRight p)
      invFun := fun p => Path.Homotopic.prod p.1 p.2
      left_inv := fun p => Path.Homotopic.prod_projLeft_projRight p
      right_inv := fun p =>
        Prod.ext (Path.Homotopic.projLeft_prod p.1 p.2) (Path.Homotopic.projRight_prod p.1 p.2)
      map_mul' := fun p q => by
        apply Prod.ext
        · exact (FundamentalGroupoidFunctor.projLeft (TopCat.of X) (TopCat.of Y)).map_comp q p
        · exact (FundamentalGroupoidFunctor.projRight (TopCat.of X) (TopCat.of Y)).map_comp q p
    }⟩
  refine ⟨fun X Y _ _ x₀ y₀ => hprod x₀ y₀,
    fun X _ _ x₀ x₁ => ⟨FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x₀ x₁⟩,
    fun X _ x₀ => ?_⟩
  refine ⟨inferInstance, ?_⟩
  obtain ⟨e⟩ := hprod x₀ PUnit.unit
  exact ⟨e.trans {
    toFun := Prod.fst
    invFun := fun g => (g, 1)
    left_inv := fun ⟨g, h⟩ => Prod.ext rfl (Subsingleton.elim 1 h)
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
  }⟩
