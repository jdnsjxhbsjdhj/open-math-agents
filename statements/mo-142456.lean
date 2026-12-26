import Mathlib

/-!
# The spine lemma for labelled ribbon graphs

Source: https://mathoverflow.net/questions/142456
Credit: @Kay0k1

The post asks for a reference for the spine lemma.  Let G be a spine of a surface Y with labelled boundary points, and let C be
a semisimple pivotal category.  Then the Turaev-Viro vector space of Y has a basis given by the labellings of G, with simple
objects on the edges and basis vectors of the morphism spaces on the vertices.

main proves this for the vector space of labelled graphs carried by the spine.  Cutting along the arcs dual to the
edges of G gives the following description, which is taken as the definition.

* The spine is a ribbon graph with finite sets V of vertices and E of oriented edges and a set L of boundary points.  The
  half-edge (e, true) is the start of e and (e, false) is its end.  Each vertex v has a list star v of the half-edges and
  boundary points around it, in their order, and Once says that each half-edge occurs exactly once.
* If the edges carry objects X e, the vertex v carries a morphism from the unit object to the tensor product along star v.  A
  start of e contributes X e, an end contributes the dual of X e and a boundary point contributes its fixed label.
* Skein is spanned by the graphs with arbitrary objects on the edges and arbitrary morphisms on the vertices.  They are linear
  in each vertex, and a family of morphisms on the edges can be absorbed at the starts or at the ends of the edges.
-/

namespace OMA.S_mo_142456

open CategoryTheory MonoidalCategory TensorProduct DirectSum

universe w u v

section

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- The family S consists of pairwise different simple objects with scalar endomorphisms, and every object is a finite direct
sum of members of S. -/
def IsSemisimple {I : Type} (S : I → C) : Prop :=
  (∀ x y : I, x ≠ y → ∀ f : S x ⟶ S y, f = 0) ∧ (∀ (x : I) (f : S x ⟶ S x), ∃ c : k, f = c • 𝟙 (S x)) ∧
    ∀ X : C, ∃ (n : ℕ) (x : Fin n → I) (i : ∀ a, S (x a) ⟶ X) (p : ∀ a, X ⟶ S (x a)), ∑ a, p a ≫ i a = 𝟙 X

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]

variable {V E L : Type}

open Classical in
/-- Every half-edge occurs exactly once around the vertices. -/
def Once [Fintype V] (star : V → List ((E × Bool) ⊕ L)) : Prop :=
  ∀ h : E × Bool, ∑ v, (star v).countP (fun x => x = Sum.inl h) = 1

/-- The object at a half-edge or a boundary point. -/
def Obj (B : L → C) (O : E × Bool → C) : (E × Bool) ⊕ L → C
  | Sum.inl h => O h
  | Sum.inr l => B l

/-- The tensor product of the objects along a list. -/
def Tens (B : L → C) (O : E × Bool → C) : List ((E × Bool) ⊕ L) → C
  | [] => 𝟙_ C
  | h :: s => Obj B O h ⊗ Tens B O s

/-- The action of morphisms at the half-edges on one factor. -/
def move (B : L → C) {O O' : E × Bool → C} (φ : ∀ h, O h ⟶ O' h) : ∀ h, Obj B O h ⟶ Obj B O' h
  | Sum.inl h => φ h
  | Sum.inr l => 𝟙 (B l)

/-- The action of morphisms at the half-edges on a tensor product. -/
def tmap (B : L → C) {O O' : E × Bool → C} (φ : ∀ h, O h ⟶ O' h) : ∀ s, Tens B O s ⟶ Tens B O' s
  | [] => 𝟙 (𝟙_ C)
  | h :: s => move B φ h ⊗ₘ tmap B φ s

/-- The objects at the half-edges when the ends of the edges carry X and the starts carry Y. -/
def ends (X Y : E → C) : E × Bool → C
  | (e, true) => Y e
  | (e, false) => (X e)ᘁ

/-- Morphisms f on the ends and g on the starts of the edges. -/
def slide {X X' Y Y' : E → C} (f : ∀ e, X' e ⟶ X e) (g : ∀ e, Y e ⟶ Y' e) : ∀ h, ends X Y h ⟶ ends X' Y' h
  | (e, true) => g e
  | (e, false) => (f e)ᘁ

/-- The tensor product over the vertices of the morphism spaces of the spine cut in the middle of each edge. -/
abbrev Cut (B : L → C) (star : V → List ((E × Bool) ⊕ L)) (X Y : E → C) : Type (max w v) :=
  ⨂[k] v : V, (𝟙_ C ⟶ Tens B (ends X Y) (star v))

/-- The action of morphisms on the edges on the vertex labels. -/
noncomputable def act (B : L → C) (star : V → List ((E × Bool) ⊕ L)) {X X' Y Y' : E → C} (f : ∀ e, X' e ⟶ X e)
    (g : ∀ e, Y e ⟶ Y' e) : Cut k B star X Y →ₗ[k] Cut k B star X' Y' :=
  PiTensorProduct.map (fun v => Linear.rightComp k (𝟙_ C) (tmap B (slide f g) (star v)))

open Classical in
/-- The spine with objects X on the edges and the given labels on the vertices. -/
noncomputable def graph (B : L → C) (star : V → List ((E × Bool) ⊕ L)) (X : E → C) :
    Cut k B star X X →ₗ[k] ⨁ X : E → C, Cut k B star X X :=
  DirectSum.lof k (E → C) (fun X => Cut k B star X X) X

/-- The differences between absorbing morphisms f on the edges at the ends and at the starts. -/
def relations (B : L → C) (star : V → List ((E × Bool) ⊕ L)) : Submodule k (⨁ X : E → C, Cut k B star X X) :=
  Submodule.span k {r | ∃ (X Y : E → C) (f : ∀ e, X e ⟶ Y e) (m : Cut k B star Y X),
    r = graph k B star X (act k B star f (fun e => 𝟙 (X e)) m) - graph k B star Y (act k B star (fun e => 𝟙 (Y e)) f m)}

/-- The vector space of labelled graphs carried by the spine. -/
abbrev Skein (B : L → C) (star : V → List ((E × Bool) ⊕ L)) : Type (max u v w) :=
  (⨁ X : E → C, Cut k B star X X) ⧸ relations k B star

end

theorem main : ∀ (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
    -- the simple objects
    {I : Type} (S : I → C) (hS : IsSemisimple k S)
    -- the spine, with its boundary labels
    {V E L : Type} [Fintype V] [Fintype E] (star : V → List ((E × Bool) ⊕ L)) (hstar : Once star) (B : L → C)
    -- a basis of the morphism space of each vertex, for each labelling of the edges by simple objects
    {J : (E → I) → V → Type} (b : ∀ (x : E → I) (v : V),
      Module.Basis (J x v) k (𝟙_ C ⟶ Tens B (ends (fun e => S (x e)) (fun e => S (x e))) (star v))),
    -- the labellings of the spine by simple objects and basis vectors form a basis
    ∃ β : Module.Basis (Σ x : E → I, ∀ v, J x v) k (Skein k B star), ∀ (x : E → I) (j : ∀ v, J x v),
      β ⟨x, j⟩ = (relations k B star).mkQ (graph k B star (fun e => S (x e)) (PiTensorProduct.tprod k (fun v => b x v (j v)))) := by
  sorry

end OMA.S_mo_142456
