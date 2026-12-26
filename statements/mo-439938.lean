import Mathlib

/-!
# The inclusion of an inner model such as L(R) into the universe, as a functor

Source: https://mathoverflow.net/questions/439938
Credit: @Kay0k1

Let V be the universe of sets and W an inner model of ZF, for example L(R) when V has large
cardinals. The post asks which functions of V belong to W, which sentences transfer between V and W,
and what the categorical relationship between the two categories of sets is.

An inner model is given here as a transitive class W that covers all its subsets by elements and
satisfies Separation for all formulas. By a standard criterion these are the transitive proper classes
that satisfy ZF. The category of sets of W has the elements of W as objects and those functions
as morphisms whose graph is an element of W. The theorem proves the following.
1. The inclusion functor from W to V is faithful.
2. The following are equivalent: the functor is full; it has a right adjoint; it has a left adjoint;
   it preserves power sets; W = V.
3. If the axiom of choice fails in W, then none of these properties holds. This is the case for
   dream mathematics, where all sets of reals are determined. So the inclusion is neither
   the inverse image nor the direct image part of a geometric morphism, and it is not logical.
4. Formulas in which all quantifiers are bounded have the same truth value in W and in V, for
   parameters from W.
-/

namespace OMA.S_mo_439938

open Function CategoryTheory

/-! ### Formulas and inner models -/

/-- Formulas of set theory. The last constructor is the quantifier for all `x_i` in `x_j`. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | neg (φ : Fm) : Fm
  | and (φ ψ : Fm) : Fm
  | all (i : ℕ) (φ : Fm) : Fm
  | ball (i j : ℕ) (φ : Fm) : Fm

/-- Satisfaction in the class `W`. -/
def Sat (W : Set ZFSet.{0}) : Fm → (ℕ → ZFSet.{0}) → Prop
  | .mem i j, e => e i ∈ e j
  | .eq i j, e => e i = e j
  | .neg φ, e => ¬ Sat W φ e
  | .and φ ψ, e => Sat W φ e ∧ Sat W ψ e
  | .all i φ, e => ∀ x ∈ W, Sat W φ (update e i x)
  | .ball i j φ, e => ∀ x ∈ W, x ∈ e j → Sat W φ (update e i x)

/-- Formulas in which every quantifier is bounded by a set. -/
def Bounded : Fm → Prop
  | .mem _ _ => True
  | .eq _ _ => True
  | .neg φ => Bounded φ
  | .and φ ψ => Bounded φ ∧ Bounded ψ
  | .all _ _ => False
  | .ball _ _ φ => Bounded φ

/-- `W` is an inner model: a transitive class that covers its subsets and satisfies Separation. -/
structure InnerModel (W : Set ZFSet.{0}) : Prop where
  trans : ∀ x ∈ W, ∀ y ∈ x, y ∈ W
  cover : ∀ x : ZFSet.{0}, (∀ y ∈ x, y ∈ W) → ∃ z ∈ W, x ⊆ z
  sep : ∀ (φ : Fm) (e : ℕ → ZFSet.{0}), (∀ n, e n ∈ W) → ∀ a ∈ W,
    ∃ b ∈ W, ∀ x, x ∈ b ↔ x ∈ a ∧ Sat W φ (update e 0 x)

/-- The graph of a function between sets. -/
noncomputable def graphSet {x y : ZFSet.{0}} (f : {a // a ∈ x} → {b // b ∈ y}) : ZFSet.{0} :=
  ZFSet.range fun a => ZFSet.pair a.1 (f a).1

/-- `W` is an inner model whose functions are closed under identities and composition. The two
additional conditions follow from the others; this is the first part of `main`. -/
structure CatModel (W : Set ZFSet.{0}) : Prop extends InnerModel W where
  id_mem : ∀ x ∈ W, graphSet (id : {a // a ∈ x} → {a // a ∈ x}) ∈ W
  comp_mem : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, ∀ (f : {a // a ∈ x} → {a // a ∈ y})
    (g : {a // a ∈ y} → {a // a ∈ z}), graphSet f ∈ W → graphSet g ∈ W → graphSet (g ∘ f) ∈ W

/-! ### The two categories of sets and the inclusion functor -/

/-- The sets that belong to the inner model `M`. -/
structure SetsOf (M : {W : Set ZFSet.{0} // CatModel W}) : Type 1 where
  carrier : ZFSet.{0}
  mem : carrier ∈ M.1

/-- The category of sets of `M`: a morphism is a function whose graph belongs to `M`. -/
instance (M : {W : Set ZFSet.{0} // CatModel W}) : Category.{1} (SetsOf M) where
  Hom x y := {f : {a // a ∈ x.carrier} → {b // b ∈ y.carrier} // graphSet f ∈ M.1}
  id x := ⟨id, M.2.id_mem _ x.mem⟩
  comp {x y z} f g := ⟨g.1 ∘ f.1, M.2.comp_mem _ x.mem _ y.mem _ z.mem f.1 g.1 f.2 g.2⟩

/-- The sets of the universe `V`. -/
structure SetsV : Type 1 where
  carrier : ZFSet.{0}

/-- The category of sets of `V`: a morphism is any function. -/
instance : Category.{1} SetsV where
  Hom x y := {a // a ∈ x.carrier} → {b // b ∈ y.carrier}
  id _ := id
  comp f g := g ∘ f

/-- The inclusion of the category of sets of `M` into the category of sets of `V`. -/
def incl (M : {W : Set ZFSet.{0} // CatModel W}) : SetsOf M ⥤ SetsV where
  obj x := ⟨x.carrier⟩
  map f := f.1

theorem main : (∀ W : Set ZFSet.{0}, InnerModel W → CatModel W) ∧
    ∀ M : {W : Set ZFSet.{0} // CatModel W},
    (incl M).Faithful ∧
    [(incl M).Full, (incl M).IsLeftAdjoint, (incl M).IsRightAdjoint,
      ∀ x ∈ M.1, ∀ y, y ⊆ x → y ∈ M.1, M.1 = Set.univ].TFAE ∧
    ((∃ (x y : SetsOf M) (f : x ⟶ y), Surjective f.1 ∧ ∀ g : y ⟶ x, ∃ b, f.1 (g.1 b) ≠ b) →
      M.1 ≠ Set.univ ∧ ¬ (incl M).Full ∧ ¬ (incl M).IsLeftAdjoint ∧ ¬ (incl M).IsRightAdjoint ∧
        ∃ x ∈ M.1, ∃ y, y ⊆ x ∧ y ∉ M.1) ∧
    ∀ φ, Bounded φ → ∀ e : ℕ → ZFSet.{0}, (∀ n, e n ∈ M.1) → (Sat M.1 φ e ↔ Sat Set.univ φ e) := by
  sorry

end OMA.S_mo_439938
