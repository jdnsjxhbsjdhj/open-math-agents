import OMAStatements.S_mo_435399

open CategoryTheory CategoryTheory.Limits OMA.S_mo_435399 Simplicial

namespace Work435399

theorem noZero (C : Type) [SmallCategory C] [Nonempty C] (Z : Cᵒᵖ ⥤ Type) : ¬ IsZero Z := by
  intro h
  obtain ⟨c⟩ := ‹Nonempty C›
  let T : Cᵒᵖ ⥤ Type := (Functor.const Cᵒᵖ).obj PUnit
  let E : Cᵒᵖ ⥤ Type := (Functor.const Cᵒᵖ).obj PEmpty
  let f : T ⟶ E := h.from_ T ≫ h.to_ E
  have x : PEmpty := f.app (Opposite.op c) PUnit.unit
  exact x.elim

def pt : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PUnit

theorem pt_reduced (r : ℕ) : Reduced r pt := fun _ _ => ⟨(inferInstance : Unique PUnit)⟩

theorem zero (r : ℕ) (hr : 1 ≤ r) : ∃ Z : (Reduced r).FullSubcategory, IsZero Z := by
  refine ⟨⟨pt, pt_reduced r⟩, ?_, ?_⟩
  · intro Y
    have h0 : Nonempty (Unique (Y.obj.obj (Opposite.op ⦋0⦌))) :=
      Y.property (Opposite.op ⦋0⦌) (by change 0 < r; omega)
    obtain ⟨u⟩ := h0
    let v : Y.obj.obj (Opposite.op ⦋0⦌) := u.default
    let s : ∀ n : SimplexCategoryᵒᵖ, Y.obj.obj n := fun n =>
      Y.obj.map (SimplexCategory.const n.unop ⦋0⦌ 0).op v
    have hs : ∀ {m n : SimplexCategoryᵒᵖ} (g : m ⟶ n), Y.obj.map g (s m) = s n := by
      intro m n g
      have : (SimplexCategory.const m.unop ⦋0⦌ 0).op ≫ g
          = (SimplexCategory.const n.unop ⦋0⦌ 0).op := by
        apply Quiver.Hom.unop_inj
        exact SimplexCategory.isTerminalZero.hom_ext _ _
      simp only [s, ← this, Functor.map_comp]
      rfl
    let f : pt ⟶ Y.obj :=
      { app := fun n => TypeCat.ofHom (fun _ => s n)
        naturality := by
          intro m n g
          ext x
          exact (hs g).symm }
    refine ⟨⟨⟨ObjectProperty.homMk f⟩, ?_⟩⟩
    intro g
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext n
    ext x
    change g.hom.app n x = s n
    have key : g.hom.app (Opposite.op ⦋0⦌) PUnit.unit = v := u.uniq _
    have nat := ConcreteCategory.congr_hom
      (g.hom.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op) PUnit.unit
    refine Eq.trans nat ?_
    exact congrArg (Y.obj.map (SimplexCategory.const n.unop ⦋0⦌ 0).op) key
  · intro Y
    let f : Y.obj ⟶ pt :=
      { app := fun n => TypeCat.ofHom (fun _ => PUnit.unit)
        naturality := by
          intro m n g
          ext x
          rfl }
    refine ⟨⟨⟨ObjectProperty.homMk f⟩, ?_⟩⟩
    intro g
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext n
    ext x
    exact Subsingleton.elim (α := PUnit) _ _

end Work435399

theorem OMA.solution : type_of% @OMA.S_mo_435399.main := by
  refine ⟨fun r hr => ⟨Work435399.zero r hr, ?_⟩, fun C _ _ Z => Work435399.noZero C Z⟩
  intro C _ _
  refine ⟨fun e => ?_⟩
  obtain ⟨Z, hZ⟩ := Work435399.zero r hr
  apply Work435399.noZero C (e.functor.obj Z)
  refine ⟨fun Y => ?_, fun Y => ?_⟩
  · obtain ⟨u⟩ := hZ.unique_to (e.inverse.obj Y)
    exact ⟨(e.toAdjunction.homEquiv Z Y).unique⟩
  · obtain ⟨u⟩ := hZ.unique_from (e.inverse.obj Y)
    have : Unique (e.symm.functor.obj Y ⟶ Z) := u
    exact ⟨(e.symm.toAdjunction.homEquiv Y Z).symm.unique⟩
