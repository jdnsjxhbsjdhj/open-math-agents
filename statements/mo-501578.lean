import Mathlib

/-!
# Representability criterion for functors coarsely represented (mo-501578)

Source: https://mathoverflow.net/questions/501578

Given a base scheme `S` and a moduli functor `F : (Sch/S)ᵒᵖ ⥤ Set`, the classical Zariski
representability criterion states that if `F` is a Zariski sheaf and admits a Zariski open
covering `(fᵢ : Fᵢ → F)ᵢ∈I` by representable subfunctors, then `F` is representable by a
scheme `M` over `S`. MathOverflow 501578 asks whether this criterion adapts to the coarse
moduli setting, replacing representability of each `Fᵢ` and of `F` by coarse representability
by a scheme over `S`.
-/

namespace OMA.S_mo_501578

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

/-- The open subscheme of an `S`-scheme `T` associated to an open subset `U : T.left.Opens`. -/
abbrev openSubscheme {S : Scheme.{0}} (T : Over S) (U : T.left.Opens) : Over S :=
  Over.mk (U.ι ≫ T.hom)

/-- The canonical open immersion `U ↪ T` as a morphism in `Over S`. -/
def openIncl {S : Scheme.{0}} (T : Over S) (U : T.left.Opens) :
    openSubscheme T U ⟶ T :=
  Over.homMk U.ι rfl

/-- The inclusion `U ⊓ V ↪ U` as a morphism in `Over S`. -/
def openInfLeft {S : Scheme.{0}} (T : Over S) (U V : T.left.Opens) :
    openSubscheme T (U ⊓ V) ⟶ openSubscheme T U :=
  Over.homMk (T.left.homOfLE inf_le_left)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ T.hom) (T.left.homOfLE_ι inf_le_left)))

/-- The inclusion `U ⊓ V ↪ V` as a morphism in `Over S`. -/
def openInfRight {S : Scheme.{0}} (T : Over S) (U V : T.left.Opens) :
    openSubscheme T (U ⊓ V) ⟶ openSubscheme T V :=
  Over.homMk (T.left.homOfLE inf_le_right)
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ T.hom) (T.left.homOfLE_ι inf_le_right)))

/-- A functor `F : (Over S)ᵒᵖ ⥤ Type 0` is a sheaf for the Zariski topology if sections
on every Zariski open cover of every `S`-scheme `T` that agree on pairwise intersections
glue uniquely to a section on `T`. -/
def IsZariskiSheaf (S : Scheme.{0}) (F : (Over S)ᵒᵖ ⥤ Type 0) : Prop :=
  ∀ (T : Over S) (ι : Type 0) (W : ι → T.left.Opens),
    ⨆ i, W i = ⊤ →
    ∀ (s : ∀ i, F.obj (op (openSubscheme T (W i)))),
      (∀ i j, F.map (openInfLeft T (W i) (W j)).op (s i) =
        F.map (openInfRight T (W i) (W j)).op (s j)) →
      ∃! t : F.obj (op T), ∀ i, F.map (openIncl T (W i)).op t = s i

/-- A family `(fᵢ : Fᵢ → F)ᵢ∈I` is a Zariski open covering of `F` by subfunctors if each
`fᵢ` is componentwise injective and, for every `S`-scheme `T` and section `a ∈ F(T)`,
the fiber products `h_T ×_F Fᵢ → h_T` are represented by open subschemes `Uᵢ ⊆ T`
covering `T`. -/
def IsZariskiOpenCovering (S : Scheme.{0}) {I : Type 0}
    {F : (Over S)ᵒᵖ ⥤ Type 0} {Fi : I → (Over S)ᵒᵖ ⥤ Type 0}
    (f : ∀ i, Fi i ⟶ F) : Prop :=
  (∀ i T, Function.Injective ((f i).app T)) ∧
  ∀ (T : Over S) (a : F.obj (op T)),
    ∃ U : I → T.left.Opens,
      (⨆ i, U i = ⊤) ∧
      ∀ i (T' : Over S) (g : T' ⟶ T),
        (∃ b, (f i).app (op T') b = F.map g.op a) ↔ g.left ⁻¹ᵁ U i = ⊤

/-- An `S`-scheme `M` together with `φ : F ⟶ yoneda.obj M` is a coarse moduli space for `F`
if `φ` is bijective on `K`-valued points for every algebraically closed field `K` over `S`
and initial among natural transformations from `F` to representable functors `yoneda.obj N`. -/
def IsCoarseModuliSpace (S : Scheme.{0}) (F : (Over S)ᵒᵖ ⥤ Type 0)
    (M : Over S) (φ : F ⟶ yoneda.obj M) : Prop :=
  (∀ (K : Type 0) [Field K] [IsAlgClosed K]
      (x : Spec (CommRingCat.of K) ⟶ S),
    Function.Bijective (φ.app (op (Over.mk x)))) ∧
  (∀ (N : Over S) (ψ : F ⟶ yoneda.obj N),
    ∃! g : M ⟶ N, φ ≫ yoneda.map g = ψ)

/-- A functor `F : (Over S)ᵒᵖ ⥤ Type 0` is coarsely representable by a scheme over `S` if it
admits a coarse moduli space `(M, φ)`. -/
def IsCoarselyRepresentable (S : Scheme.{0}) (F : (Over S)ᵒᵖ ⥤ Type 0) : Prop :=
  ∃ (M : Over S) (φ : F ⟶ yoneda.obj M), IsCoarseModuliSpace S F M φ

/-- MathOverflow 501578: Does the Zariski representability criterion adapt to the coarse
moduli setting — i.e., if `F : (Over S)ᵒᵖ ⥤ Type 0` is a Zariski sheaf admitting a Zariski
open covering `(fᵢ : Fᵢ → F)ᵢ∈I` by coarsely representable subfunctors, must `F` itself be
coarsely representable by a scheme over `S`? -/
theorem main :
    ∀ (S : Scheme.{0}) (F : (Over S)ᵒᵖ ⥤ Type 0),
      IsZariskiSheaf S F →
      ∀ (I : Type 0) (Fi : I → (Over S)ᵒᵖ ⥤ Type 0) (f : ∀ i, Fi i ⟶ F),
        IsZariskiOpenCovering S f →
        (∀ i, IsCoarselyRepresentable S (Fi i)) →
        IsCoarselyRepresentable S F := by
  sorry

end

end OMA.S_mo_501578
