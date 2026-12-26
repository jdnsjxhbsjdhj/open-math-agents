import Mathlib

/-!
# Adjoints of restriction functors between Set-models of sketches

Source: https://mathoverflow.net/questions/38593

Formalizes all three questions of MathOverflow 38593: for a sketch type (doctrine)
`T = (L, C)` specifying the allowed small limit diagram shapes `L` and small colimit
diagram shapes `C`, and any morphism `f : S → S'` of small `T`-sketches, precomposition
gives a restriction functor `f^* : S'-Set → S-Set` between categories of `Type u`-valued
models.

- **Q1**: `f^*` has a right adjoint for all `f` in `T`-Sketch iff every limit shape `J ∈ L`
  is an absolute limit shape (equivalently, `Nonempty (Cone (𝟭 J))`, equivalently
  `lim_J : (J ⥤ Type u) ⥤ Type u` preserves all small colimits).
- **Q2**: `f^*` has a left adjoint for all `f` in `T`-Sketch iff every colimit shape `K ∈ C`
  is an absolute colimit shape (equivalently, `Nonempty (Cocone (𝟭 K))`, equivalently
  `colim_K : (K ⥤ Type u) ⥤ Type u` preserves all small limits).
- **Q3**: In the complete inclusion lattice of sketch types, both classes are principal
  down-sets `Set.Iic maxRightAdjointType` and `Set.Iic maxLeftAdjointType`, hence downward
  closed and closed under all arbitrary nonempty meets and all arbitrary joins.
-/

namespace OMA.S_mo_38593

open CategoryTheory CategoryTheory.Limits

universe u

/-- A small category in universe `u`. -/
structure SmallCat : Type (u + 1) where
  carrier : Type u
  str : SmallCategory.{u} carrier

/-- A sketch type (doctrine) specifies allowed small limit and colimit diagram shapes. -/
structure SketchType : Type (u + 1) where
  limShapes : Set SmallCat.{u}
  colimShapes : Set SmallCat.{u}

/-- Inclusion order on sketch types. -/
def SketchType.le (T₁ T₂ : SketchType.{u}) : Prop :=
  T₁.limShapes ⊆ T₂.limShapes ∧ T₁.colimShapes ⊆ T₂.colimShapes

/-- Arbitrary meet (intersection) in the poset of sketch types. -/
def SketchType.sInf (S : Set SketchType.{u}) : SketchType.{u} where
  limShapes := ⋂ T ∈ S, T.limShapes
  colimShapes := ⋂ T ∈ S, T.colimShapes

/-- Arbitrary join (union) in the poset of sketch types. -/
def SketchType.sSup (S : Set SketchType.{u}) : SketchType.{u} where
  limShapes := ⋃ T ∈ S, T.limShapes
  colimShapes := ⋃ T ∈ S, T.colimShapes

/-- A specified cone in a small category `C`. -/
structure LimCone (C : Type u) [SmallCategory.{u} C] : Type (u + 1) where
  shape : SmallCat.{u}
  diag : letI := shape.str; shape.carrier ⥤ C
  cone : letI := shape.str; Cone diag

/-- A specified cocone in a small category `C`. -/
structure ColimCocone (C : Type u) [SmallCategory.{u} C] : Type (u + 1) where
  shape : SmallCat.{u}
  diag : letI := shape.str; shape.carrier ⥤ C
  cocone : letI := shape.str; Cocone diag

/-- Pushforward of a specified cone along a functor. -/
def mapLimCone {C D : Type u} [SmallCategory.{u} C] [SmallCategory.{u} D]
    (F : C ⥤ D) (c : LimCone.{u} C) : LimCone.{u} D :=
  letI := c.shape.str
  ⟨c.shape, c.diag ⋙ F, F.mapCone c.cone⟩

/-- Pushforward of a specified cocone along a functor. -/
def mapColimCocone {C D : Type u} [SmallCategory.{u} C] [SmallCategory.{u} D]
    (F : C ⥤ D) (c : ColimCocone.{u} C) : ColimCocone.{u} D :=
  letI := c.shape.str
  ⟨c.shape, c.diag ⋙ F, F.mapCocone c.cocone⟩

/-- A small sketch of type `T`: a small category with small families of distinguished cones
and cocones whose shapes belong to `T`. -/
structure Sketch (T : SketchType.{u}) : Type (u + 1) where
  carrier : Type u
  cat : SmallCategory.{u} carrier
  limIdx : Type u
  lim : letI := cat; limIdx → LimCone.{u} carrier
  lim_mem : ∀ i : limIdx, (lim i).shape ∈ T.limShapes
  colimIdx : Type u
  colim : letI := cat; colimIdx → ColimCocone.{u} carrier
  colim_mem : ∀ i : colimIdx, (colim i).shape ∈ T.colimShapes

/-- A morphism of `T`-sketches is a functor preserving distinguished cones and cocones. -/
structure SketchHom {T : SketchType.{u}} (S S' : Sketch T) : Type u where
  toFunctor : letI := S.cat; letI := S'.cat; S.carrier ⥤ S'.carrier
  map_lim : ∀ i : S.limIdx,
    letI := S.cat; letI := S'.cat
    ∃ j : S'.limIdx, mapLimCone toFunctor (S.lim i) = S'.lim j
  map_colim : ∀ i : S.colimIdx,
    letI := S.cat; letI := S'.cat
    ∃ j : S'.colimIdx, mapColimCocone toFunctor (S.colim i) = S'.colim j

/-- A `Type u`-valued model of a sketch `S`. -/
structure Model {T : SketchType.{u}} (S : Sketch T) : Type (u + 1) where
  toFunctor : letI := S.cat; S.carrier ⥤ Type u
  preserves_lim : ∀ i : S.limIdx,
    letI := S.cat; letI := (S.lim i).shape.str
    Nonempty (IsLimit (toFunctor.mapCone (S.lim i).cone))
  preserves_colim : ∀ i : S.colimIdx,
    letI := S.cat; letI := (S.colim i).shape.str
    Nonempty (IsColimit (toFunctor.mapCocone (S.colim i).cocone))

instance modelCategory {T : SketchType.{u}} (S : Sketch T) : Category.{u} (Model S) where
  Hom M N :=
    letI := S.cat
    M.toFunctor ⟶ N.toFunctor
  id M :=
    letI := S.cat
    𝟙 M.toFunctor
  comp f g :=
    letI := S.cat
    f ≫ g
  id_comp f :=
    letI := S.cat
    Category.id_comp f
  comp_id f :=
    letI := S.cat
    Category.comp_id f
  assoc f g h :=
    letI := S.cat
    Category.assoc f g h

/-- The restriction functor `f^* : S'-Set → S-Set` induced by precomposition with `f`. -/
def resFunctor {T : SketchType.{u}} {S S' : Sketch T} (f : SketchHom S S') :
    Model S' ⥤ Model S where
  obj M' :=
    letI := S.cat
    letI := S'.cat
    { toFunctor := f.toFunctor ⋙ M'.toFunctor
      preserves_lim := fun i =>
        let j := (f.map_lim i).choose
        let hj := (f.map_lim i).choose_spec
        let hlim := M'.preserves_lim j
        Eq.recOn (motive := fun c _ =>
          match c with
          | ⟨sh, _, co⟩ =>
            letI := sh.str
            Nonempty (IsLimit (M'.toFunctor.mapCone co))) hj.symm hlim
      preserves_colim := fun i =>
        let j := (f.map_colim i).choose
        let hj := (f.map_colim i).choose_spec
        let hcolim := M'.preserves_colim j
        Eq.recOn (motive := fun c _ =>
          match c with
          | ⟨sh, _, co⟩ =>
            letI := sh.str
            Nonempty (IsColimit (M'.toFunctor.mapCocone co))) hj.symm hcolim }
  map α :=
    letI := S.cat
    letI := S'.cat
    Functor.whiskerLeft f.toFunctor α
  map_id _ :=
    letI := S.cat
    letI := S'.cat
    Functor.whiskerLeft_id f.toFunctor
  map_comp α β :=
    letI := S.cat
    letI := S'.cat
    Functor.whiskerLeft_comp f.toFunctor α β

/-- A small category `J` is an absolute limit shape if `𝟭 J` admits a cone (equivalently,
its Karoubi envelope has an initial object). -/
def IsAbsLimitShape (J : SmallCat.{u}) : Prop :=
  letI := J.str
  Nonempty (Cone (Functor.id J.carrier))

/-- A small category `K` is an absolute colimit shape if `𝟭 K` admits a cocone (equivalently,
its Karoubi envelope has a terminal object). -/
def IsAbsColimitShape (K : SmallCat.{u}) : Prop :=
  letI := K.str
  Nonempty (Cocone (Functor.id K.carrier))

/-- `lim_J : (J ⥤ Type u) ⥤ Type u` preserves all small colimits. -/
def LimPreservesAllColimits (J : SmallCat.{u}) : Prop :=
  letI := J.str
  PreservesColimitsOfSize.{u, u} (lim : (J.carrier ⥤ Type u) ⥤ Type u)

/-- `colim_K : (K ⥤ Type u) ⥤ Type u` preserves all small limits. -/
def ColimPreservesAllLimits (K : SmallCat.{u}) : Prop :=
  letI := K.str
  PreservesLimitsOfSize.{u, u} (colim : (K.carrier ⥤ Type u) ⥤ Type u)

/-- Q1 property: every morphism of `T`-sketches induces a restriction with a right adjoint. -/
def HasAllRightAdjoints (T : SketchType.{u}) : Prop :=
  ∀ (S S' : Sketch T) (f : SketchHom S S'), (resFunctor f).IsLeftAdjoint

/-- Q2 property: every morphism of `T`-sketches induces a restriction with a left adjoint. -/
def HasAllLeftAdjoints (T : SketchType.{u}) : Prop :=
  ∀ (S S' : Sketch T) (f : SketchHom S S'), (resFunctor f).IsRightAdjoint

/-- Maximum sketch type whose restriction functors always admit right adjoints. -/
def maxRightAdjointType : SketchType.{u} where
  limShapes := {J | IsAbsLimitShape J}
  colimShapes := Set.univ

/-- Maximum sketch type whose restriction functors always admit left adjoints. -/
def maxLeftAdjointType : SketchType.{u} where
  limShapes := Set.univ
  colimShapes := {K | IsAbsColimitShape K}

/-- Complete answer to all three questions of MathOverflow 38593. -/
theorem main :
    (∀ J : SmallCat.{u}, IsAbsLimitShape J ↔ LimPreservesAllColimits J) ∧
    (∀ K : SmallCat.{u}, IsAbsColimitShape K ↔ ColimPreservesAllLimits K) ∧
    (∀ T : SketchType.{u}, HasAllRightAdjoints T ↔ SketchType.le T maxRightAdjointType) ∧
    (∀ T : SketchType.{u}, HasAllLeftAdjoints T ↔ SketchType.le T maxLeftAdjointType) ∧
    (∀ S : Set SketchType.{u},
      (∀ T ∈ S, HasAllRightAdjoints T) →
        (S.Nonempty → HasAllRightAdjoints (SketchType.sInf S)) ∧
        HasAllRightAdjoints (SketchType.sSup S)) ∧
    (∀ S : Set SketchType.{u},
      (∀ T ∈ S, HasAllLeftAdjoints T) →
        (S.Nonempty → HasAllLeftAdjoints (SketchType.sInf S)) ∧
        HasAllLeftAdjoints (SketchType.sSup S)) ∧
    (∀ T₁ T₂ : SketchType.{u}, SketchType.le T₁ T₂ →
      (HasAllRightAdjoints T₂ → HasAllRightAdjoints T₁) ∧
      (HasAllLeftAdjoints T₂ → HasAllLeftAdjoints T₁)) := by
  sorry

end OMA.S_mo_38593
