import Mathlib

/-!
# Abelianization of a Strict Groupoid: Universal Property, Products, and Connectedness

Source: https://mathoverflow.net/questions/100645

In MathOverflow question 100645, the author recalls the abelianization `π^{ab}`
of the strict fundamental groupoid `π_1^{top}`: "the 'largest' 'factor' groupoid
of `π_1^{top}(V)` with an abelian fundamental group", and notes basic functorial
properties including connectedness on connected objects and preservation of
direct products.

This statement formalizes the abelianization `AbGpd G` of an arbitrary strict
groupoid `G` (`Groupoid.{v} G`):
1. Defining `f ~ g` on `x ⟶ y` by `f ≫ inv g ∈ commutator (Aut x)` yields a
   groupoid congruence whose quotient `AbGpd G` is a strict groupoid with the
   same objects as `G` and abelian vertex automorphism groups.
2. Universal property: for any strict groupoid `H` with abelian vertex groups
   and any functor `F : G ⥤ H`, there is a unique functor `F̄ : AbGpd G ⥤ H`
   satisfying `abProj G ⋙ F̄ = F` (strictly on objects and morphisms).
3. Vertex groups: for every object `x : G`, the automorphism group of `x` in
   `AbGpd G` is canonically isomorphic to `Aut_G(x) ⧸ commutator (Aut_G(x))`.
4. Connectedness: `AbGpd G` is connected (nonempty hom between every pair of
   objects) iff `G` is connected.
5. Products: the canonical functor `AbGpd (G × H) ⥤ AbGpd G × AbGpd H` is a
   strict isomorphism of groupoids (identity on objects and bijective on every
   hom-set).
6. Functoriality: every functor `F : G ⥤ H` induces `abMap G H F : AbGpd G ⥤
   AbGpd H` satisfying `abMap (𝟭 G) = 𝟭 (AbGpd G)` and preserving composition.

What is not stated: the algebraic-geometry / model-theory axiomatization
question for `π : Vv → Groupoids` on varieties over `ℚ̄` up to `Aut(ℂ/ℚ)`.

Credit: @yhay81
-/

namespace OMA.S_mo_100645

open CategoryTheory
open scoped commutatorElement

universe u v

/-- Predicate asserting that every vertex automorphism group of a groupoid is abelian. -/
def HasAbelianAut (G : Type u) [Groupoid.{v} G] : Prop :=
  ∀ (x : G) (a b : x ⟶ x), a ≫ b = b ≫ a

/-- A groupoid is connected if every pair of objects admits a morphism between them. -/
def IsConnectedGpd (G : Type u) [Groupoid.{v} G] : Prop :=
  ∀ x y : G, Nonempty (x ⟶ y)

/-- Helper: build an `Aut x` element from a morphism `f : x ⟶ y` and `g : x ⟶ y`. -/
def diffAut {G : Type u} [Groupoid.{v} G] {x y : G} (f g : x ⟶ y) : Aut x :=
  ⟨f ≫ Groupoid.inv g, g ≫ Groupoid.inv f, by simp, by simp⟩

/-- Conjugation group homomorphism `Aut x →* Aut y` induced by `p : x ⟶ y`. -/
def conjAut {G : Type u} [Groupoid.{v} G] {x y : G} (p : x ⟶ y) :
    Aut x →* Aut y where
  toFun a := ⟨Groupoid.inv p ≫ a.hom ≫ p, Groupoid.inv p ≫ a.inv ≫ p,
    by simp [Category.assoc, a.hom_inv_id_assoc],
    by simp [Category.assoc, a.inv_hom_id_assoc]⟩
  map_one' := by
    ext; change Groupoid.inv p ≫ 𝟙 x ≫ p = 𝟙 y; simp
  map_mul' a b := by
    ext
    change Groupoid.inv p ≫ (b.hom ≫ a.hom) ≫ p =
      (Groupoid.inv p ≫ b.hom ≫ p) ≫ (Groupoid.inv p ≫ a.hom ≫ p)
    simp [Category.assoc]

/-- The abelianization congruence on morphisms `x ⟶ y` of a groupoid `G`. -/
def abSetoid (G : Type u) [Groupoid.{v} G] (x y : G) : Setoid (x ⟶ y) where
  r f g := diffAut f g ∈ commutator (Aut x)
  iseqv :=
    { refl := fun f => by
        have h : diffAut f f = (1 : Aut x) := by
          ext; change f ≫ Groupoid.inv f = 𝟙 x; simp
        rw [h]; exact (commutator (Aut x)).one_mem
      symm := fun {f g} h => by
        have heq : diffAut g f = (diffAut f g)⁻¹ := by
          ext; rfl
        rw [heq]; exact (commutator (Aut x)).inv_mem h
      trans := fun {f g h} h1 h2 => by
        have heq : diffAut f h = diffAut g h * diffAut f g := by
          ext
          change f ≫ Groupoid.inv h = (f ≫ Groupoid.inv g) ≫ (g ≫ Groupoid.inv h)
          simp [Category.assoc]
        rw [heq]; exact (commutator (Aut x)).mul_mem h2 h1 }

/-- Helper: any functor between groupoids sends `commutator (Aut x)` into `commutator (Aut (F x))`. -/
def autMap {G H : Type u} [Groupoid.{v} G] [Groupoid.{v} H] (F : G ⥤ H) (x : G) :
    Aut x →* Aut (F.obj x) where
  toFun a := ⟨F.map a.hom, F.map a.inv, by rw [← F.map_comp, a.hom_inv_id, F.map_id],
    by rw [← F.map_comp, a.inv_hom_id, F.map_id]⟩
  map_one' := by ext; change F.map (𝟙 x) = 𝟙 (F.obj x); simp
  map_mul' a b := by ext; change F.map (b.hom ≫ a.hom) = F.map b.hom ≫ F.map a.hom; simp

/-- Objects of the abelianized groupoid `AbGpd G`. -/
def AbGpd (G : Type u) : Type u := G

/-- Cast an object into `AbGpd G`. -/
def AbGpd.mk {G : Type u} (x : G) : AbGpd G := x

/-- Recover the underlying object of `AbGpd G`. -/
def AbGpd.val {G : Type u} (x : AbGpd G) : G := x

/-- Conjugation preserves commutators in a groupoid. -/
def conj_mem_commutator {G : Type u} [Groupoid.{v} G] {x y : G} (p : x ⟶ y)
    {a : Aut x} (ha : a ∈ commutator (Aut x)) : conjAut p a ∈ commutator (Aut y) := by
  have hle : commutator (Aut x) ≤ (commutator (Aut y)).comap (conjAut p) := by
    rw [commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨u, v, rfl⟩
    change conjAut p ⁅u, v⁆ ∈ commutator (Aut y)
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  exact hle ha

instance abGpdGroupoid (G : Type u) [Groupoid.{v} G] : Groupoid.{v} (AbGpd G) where
  Hom x y := Quotient (abSetoid G (AbGpd.val x) (AbGpd.val y))
  id x := Quotient.mk _ (𝟙 (AbGpd.val x))
  comp {x y z} := Quotient.lift₂ (fun f g => Quotient.mk _ (f ≫ g)) (by
    intro f₁ g₁ f₂ g₂ hf hg
    apply Quotient.sound
    change diffAut (f₁ ≫ g₁) (f₂ ≫ g₂) ∈ commutator (Aut (AbGpd.val x))
    have hconj := conj_mem_commutator (Groupoid.inv f₂) hg
    have heq : diffAut (f₁ ≫ g₁) (f₂ ≫ g₂) = conjAut (Groupoid.inv f₂) (diffAut g₁ g₂) * diffAut f₁ f₂ := by
      ext
      change (f₁ ≫ g₁) ≫ Groupoid.inv (f₂ ≫ g₂) =
        (f₁ ≫ Groupoid.inv f₂) ≫ (Groupoid.inv (Groupoid.inv f₂) ≫ (g₁ ≫ Groupoid.inv g₂) ≫ Groupoid.inv f₂)
      simp [Category.assoc]
    rw [heq]; exact (commutator (Aut (AbGpd.val x))).mul_mem hconj hf)
  inv {x y} := Quotient.lift (fun f => Quotient.mk _ (Groupoid.inv f)) (by
    intro f g hfg
    apply Quotient.sound
    change diffAut (Groupoid.inv f) (Groupoid.inv g) ∈ commutator (Aut (AbGpd.val y))
    have hconj := conj_mem_commutator f ((commutator (Aut (AbGpd.val x))).inv_mem hfg)
    have heq : diffAut (Groupoid.inv f) (Groupoid.inv g) = conjAut f (diffAut f g)⁻¹ := by
      ext
      change Groupoid.inv f ≫ Groupoid.inv (Groupoid.inv g) =
        Groupoid.inv f ≫ (g ≫ Groupoid.inv f) ≫ f
      simp [Category.assoc]
    rw [heq]; exact hconj)
  id_comp := by
    rintro x y f; induction f using Quotient.inductionOn with
    | h f => apply Quotient.sound; change diffAut (𝟙 x.val ≫ f) f ∈ _; rw [Category.id_comp]; exact (abSetoid G _ _).iseqv.refl f
  comp_id := by
    rintro x y f; induction f using Quotient.inductionOn with
    | h f => apply Quotient.sound; change diffAut (f ≫ 𝟙 y.val) f ∈ _; rw [Category.comp_id]; exact (abSetoid G _ _).iseqv.refl f
  assoc := by
    rintro w x y z f g h
    induction f using Quotient.inductionOn with | h f =>
    induction g using Quotient.inductionOn with | h g =>
    induction h using Quotient.inductionOn with | h h =>
    apply Quotient.sound; rw [Category.assoc]
  inv_comp := by
    rintro x y f; induction f using Quotient.inductionOn with
    | h f => apply Quotient.sound; simp
  comp_inv := by
    rintro x y f; induction f using Quotient.inductionOn with
    | h f => apply Quotient.sound; simp

/-- Canonical projection functor `G ⥤ AbGpd G`. -/
def abProj (G : Type u) [Groupoid.{v} G] : G ⥤ AbGpd G where
  obj x := AbGpd.mk x
  map f := Quotient.mk _ f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Induced functor `AbGpd G ⥤ AbGpd H` from any functor `F : G ⥤ H`. -/
def abFunctor {G H : Type u} [Groupoid.{v} G] [Groupoid.{v} H] (F : G ⥤ H) :
    AbGpd G ⥤ AbGpd H where
  obj x := AbGpd.mk (F.obj (AbGpd.val x))
  map {X Y} := Quotient.lift (fun f => Quotient.mk _ (F.map f)) (by
    intro f g hfg
    apply Quotient.sound
    change diffAut (F.map f) (F.map g) ∈ commutator (Aut (F.obj (AbGpd.val X)))
    have hle : commutator (Aut (AbGpd.val X)) ≤
        (commutator (Aut (F.obj (AbGpd.val X)))).comap (autMap F (AbGpd.val X)) := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      change autMap F (AbGpd.val X) ⁅a, b⁆ ∈ commutator (Aut (F.obj (AbGpd.val X)))
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    have hm := hle hfg
    have heq : diffAut (F.map f) (F.map g) = autMap F (AbGpd.val X) (diffAut f g) := by
      ext
      change F.map f ≫ Groupoid.inv (F.map g) = F.map (f ≫ Groupoid.inv g)
      rw [F.map_comp]
      congr 1
      have h1 : F.map (Groupoid.inv g) ≫ F.map g = 𝟙 (F.obj (AbGpd.val Y)) := by
        rw [← F.map_comp, Groupoid.inv_comp, F.map_id]
      calc Groupoid.inv (F.map g)
          = 𝟙 _ ≫ Groupoid.inv (F.map g) := (Category.id_comp _).symm
        _ = (F.map (Groupoid.inv g) ≫ F.map g) ≫ Groupoid.inv (F.map g) := by rw [h1]
        _ = F.map (Groupoid.inv g) := by simp [Category.assoc]
    rw [heq]; exact hm)
  map_id x := by change Quotient.mk _ (F.map (𝟙 _)) = Quotient.mk _ (𝟙 _); simp
  map_comp f g := by
    induction f using Quotient.inductionOn with | h f =>
    induction g using Quotient.inductionOn with | h g =>
    change Quotient.mk _ (F.map (f ≫ g)) = Quotient.mk _ (F.map f ≫ F.map g)
    simp

theorem main : (∀ (G : Type u) [Groupoid.{v} G], HasAbelianAut (AbGpd G) ∧ (IsConnectedGpd (AbGpd G) ↔ IsConnectedGpd G) ∧ ∀ (x : G), Nonempty (Aut (AbGpd.mk x) ≃* (Aut x ⧸ commutator (Aut x)))) ∧ (∀ {G H : Type u} [Groupoid.{v} G] [Groupoid.{v} H], HasAbelianAut H → ∀ (F : G ⥤ H), ∃! Fbar : AbGpd G ⥤ H, abProj G ⋙ Fbar = F) ∧ (∀ (G H : Type u) [Groupoid.{v} G] [Groupoid.{v} H], ∃ (Φ : AbGpd (G × H) ⥤ AbGpd G × AbGpd H), (∀ x, Φ.obj x = (AbGpd.mk (AbGpd.val x).1, AbGpd.mk (AbGpd.val x).2)) ∧ ∀ x y : AbGpd (G × H), Function.Bijective (Φ.map : (x ⟶ y) → (Φ.obj x ⟶ Φ.obj y))) ∧ (∀ (G : Type u) [Groupoid.{v} G], abFunctor (𝟭 G) = 𝟭 (AbGpd G)) ∧ (∀ {G H K : Type u} [Groupoid.{v} G] [Groupoid.{v} H] [Groupoid.{v} K] (F : G ⥤ H) (E : H ⥤ K), abFunctor (F ⋙ E) = abFunctor F ⋙ abFunctor E) := by sorry

end OMA.S_mo_100645
