import Mathlib

/-!
# Lifting an equivalence of module categories from a subcategory

Source: https://mathoverflow.net/questions/496345

The post asks when an equivalence of D-module categories between two C-module categories lifts to
an equivalence of C-module categories, for a symmetric subcategory D of a braided fusion
category C. Main works with Mathlib's module categories (left actions of monoidal categories) and
linear functors. First, for every finite abelian group B, let G = B x {1,-1}, C = Rep(G) and
D = Rep(B), embedded by inflation along the projection G -> B. The regular C-module category and
the C-module category Rep(G) on which X acts as the inflation of its restriction to B are
equivalent over D and not over C. Second, for any monoidal category C and any C-module category N,
N is equivalent to the regular module category C if and only if some object n of N makes
X |-> X n an equivalence of categories.
-/

namespace OMA.S_mo_496345

open CategoryTheory MonoidalCategory MonoidalLeftAction

/-- For a group homomorphism q : G -> H, representations of H act on representations of G:
X acts by tensoring with the pullback of X along q. For q = id this is the regular action. -/
abbrev actVia {V : Type 1} [Category.{0} V] [MonoidalCategory V] {G H : Type} [Monoid G] [Monoid H]
    (q : G →* H) : MonoidalLeftAction (Action V H) (Action V G) where
  actionObj X Y := (Action.res V q).obj X ⊗ Y
  actionHomLeft f Y := (Action.res V q).map f ▷ Y
  actionHomRight X _ _ g := (Action.res V q).obj X ◁ g
  actionHom f g := (Action.res V q).map f ⊗ₘ g
  actionAssocIso X X' Y := Action.mkIso (α_ X.V X'.V Y.V)
    (fun g => associator_naturality (X.ρ (q g)) (X'.ρ (q g)) (Y.ρ g))
  actionUnitIso Y := Action.mkIso (λ_ Y.V) (fun g => by
    change (𝟙 (𝟙_ V) ⊗ₘ Y.ρ g) ≫ (λ_ Y.V).hom = (λ_ Y.V).hom ≫ Y.ρ g
    rw [id_tensorHom, leftUnitor_naturality])
  actionHom_def f g := by ext; simp [MonoidalCategory.tensorHom_def]
  actionHomRight_id X Y := by ext; simp
  id_actionHomLeft X Y := by ext; simp
  actionHom_comp f f' g g' := by ext; simp
  actionAssocIso_hom_naturality f g h :=
    Action.hom_ext _ _ (associator_naturality f.hom g.hom h.hom)
  actionUnitIso_hom_naturality f := Action.hom_ext _ _ (leftUnitor_naturality f.hom).symm
  whiskerLeft_actionHomLeft X _ _ f Y := Action.hom_ext _ _ (whisker_assoc X.V f.hom Y.V)
  whiskerRight_actionHomLeft {X₁ X₂} X' f Y := Action.hom_ext _ _ (by
    change f.hom ▷ X'.V ▷ Y.V =
      (α_ X₁.V X'.V Y.V).hom ≫ f.hom ▷ (X'.V ⊗ Y.V) ≫ (α_ X₂.V X'.V Y.V).inv
    simp)
  associator_actionHom X X' X'' Y := by
    apply Action.hom_ext
    simp
    exact (pentagon X.V X'.V X''.V Y.V)
  leftUnitor_actionHom X Y := by
    apply Action.hom_ext
    simp
    exact (leftUnitor_whiskerRight X.V Y.V)
  rightUnitor_actionHom X Y := by
    apply Action.hom_ext
    simp
    exact (triangle X.V Y.V).symm

/-- Two C-module categories M and N are equivalent: there is an equivalence of categories whose
functor carries the structure of a C-module functor. -/
def ModuleEquivalent (C M N : Type 1) [Category.{0} C] [MonoidalCategory C] [Category.{0} M]
    [Category.{0} N] (actM : MonoidalLeftAction C M) (actN : MonoidalLeftAction C N) : Prop :=
  ∃ e : M ≌ N, Nonempty (e.functor.LeftLinear C)

/-- The idempotent endomorphism (b, z) |-> (b, 1) of B x {1,-1}. -/
def forgetSign (B : Type) [CommGroup B] : B × ℤˣ →* B × ℤˣ :=
  (MonoidHom.inl B ℤˣ).comp (MonoidHom.fst B ℤˣ)

theorem main :
    (∀ (B : Type) [CommGroup B] [Finite B],
      -- the two actions of D = Rep(B) below are the restrictions, along the inflation functor
      -- Rep(B) -> Rep(B x {1,-1}), of the two actions of C = Rep(B x {1,-1})
      (∀ (X : FDRep ℂ B) (Y : FDRep ℂ (B × ℤˣ)),
        (actVia (MonoidHom.fst B ℤˣ)).actionObj X Y =
          (actVia (MonoidHom.id (B × ℤˣ))).actionObj
            ((Action.res _ (MonoidHom.fst B ℤˣ)).obj X) Y ∧
        (actVia ((MonoidHom.fst B ℤˣ).comp (forgetSign B))).actionObj X Y =
          (actVia (forgetSign B)).actionObj ((Action.res _ (MonoidHom.fst B ℤˣ)).obj X) Y) ∧
      -- equivalent over D
      ModuleEquivalent (FDRep ℂ B) (FDRep ℂ (B × ℤˣ)) (FDRep ℂ (B × ℤˣ))
        (actVia (MonoidHom.fst B ℤˣ)) (actVia ((MonoidHom.fst B ℤˣ).comp (forgetSign B))) ∧
      -- not equivalent over C
      ¬ ModuleEquivalent (FDRep ℂ (B × ℤˣ)) (FDRep ℂ (B × ℤˣ)) (FDRep ℂ (B × ℤˣ))
        (actVia (MonoidHom.id (B × ℤˣ))) (actVia (forgetSign B))) ∧
    -- criterion for equivalence with the regular module category
    (∀ (C N : Type 1) [Category.{0} C] [MonoidalCategory C] [Category.{0} N]
      [MonoidalLeftAction C N],
      ModuleEquivalent C C N inferInstance inferInstance ↔
        ∃ n : N, (actionRight C n).IsEquivalence) := by
  sorry

end OMA.S_mo_496345
