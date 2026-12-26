import Mathlib

/-!
# There is no `Ex^∞` for `(∞,n)`-categories with the exactness properties of Kan's functor

Source: https://mathoverflow.net/questions/413366

Kan's functor `Ex^∞` is a combinatorial fibrant replacement `X → Ex^∞ X` of simplicial sets by Kan
complexes, that is by `(∞,0)`-categories. Besides being a functor with a natural weak equivalence, it
preserves finite limits and fibrations. The post asks for an analogue with values in
`(∞,n)`-categories.

The model of `(∞,n)`-categories used here is that of `n`-complicial sets: simplicial sets with marked
simplices (`Strat`) in which complicial horns can be filled, marked simplices compose, and all
simplices of dimension greater than `n` are marked (`IsComplicial`). A simplicial set `X` is regarded
as an object of this world by marking all simplices of dimension at least two (`one`), so that `X`
generates an `(∞,1)`-category.

The theorem says that for every `n ≥ 1` no analogue of `Ex^∞` exists which preserves pullbacks and
fibrations. The two conditions are only imposed in weak forms, which makes the negative statement
stronger: fibrations are tested on the maps `Δ[a] → Δ[b]`, that is on the nerves of the monotone maps
`[a] → [b]`, and the first part of the theorem checks that these are fibrations between `n`-complicial
sets; instead of `X → Q X` being an equivalence it is only assumed that vertices of `X` which are
joined by an edge in `Q X` lie in the same connected component of `X`.
-/

namespace OMA.S_mo_413366

open CategoryTheory Simplicial SSet Limits

universe u

/-- A stratified simplicial set: a simplicial set with a class of marked simplices of positive
dimension which contains the degenerate ones. -/
structure Strat where
  /-- the simplicial set -/
  X : SSet.{u}
  /-- the marked simplices -/
  marked : ∀ r : ℕ, Set (X _⦋r⦌)
  degenerate_subset : ∀ r, X.degenerate r ⊆ marked r
  marked_zero : marked 0 = ∅

namespace Strat

/-- Maps of stratified simplicial sets preserve marked simplices. -/
structure Hom (A B : Strat.{u}) where
  /-- the map of simplicial sets -/
  f : A.X ⟶ B.X
  map_marked : ∀ r, ∀ x ∈ A.marked r, f.app _ x ∈ B.marked r

instance : Category Strat.{u} where
  Hom := Hom
  id A := ⟨𝟙 _, fun _ _ h => h⟩
  comp g h := ⟨g.f ≫ h.f, fun r x hx => h.map_marked r _ (g.map_marked r x hx)⟩

end Strat

/-- The marking of a simplicial set in which exactly the simplices of dimension at least two and the
degenerate edges are marked. -/
def one : SSet.{u} ⥤ Strat.{u} where
  obj X :=
    { X := X
      marked := fun r => {x | 2 ≤ r ∨ x ∈ X.degenerate r}
      degenerate_subset := fun _ _ hx => Or.inr hx
      marked_zero := by simp }
  map f := ⟨f, fun _ _ hx => hx.imp id fun h => degenerate_app_apply h f⟩

/-- The `k`-complicial `m`-simplex: a simplex is marked if it is degenerate or if its dimension is
positive and its vertices include those of `k - 1, k, k + 1` which lie between `0` and `m`. -/
def complicial (m : ℕ) (k : Fin (m + 1)) : Strat.{u} where
  X := Δ[m]
  marked r := {x | x ∈ Δ[m].degenerate r ∨ (1 ≤ r ∧ ∀ j : Fin (m + 1),
    (j : ℕ) + 1 = k ∨ j = k ∨ (j : ℕ) = k + 1 → ∃ i, x i = j)}
  degenerate_subset _ _ hx := Or.inl hx
  marked_zero := by simp

/-- The horn `Λ[m, k]` with the marking induced from the `k`-complicial `m`-simplex. -/
def complicialHorn (m : ℕ) (k : Fin (m + 1)) : Strat.{u} where
  X := Λ[m, k]
  marked r := {x | x.1 ∈ (complicial.{u} m k).marked r}
  degenerate_subset r _ hx :=
    (complicial.{u} m k).degenerate_subset r (degenerate_app_apply hx Λ[m, k].ι)
  marked_zero := by
    rw [(complicial.{u} m k).marked_zero]
    rfl

/-- The inclusion of the horn. -/
def hornInclusion (m : ℕ) (k : Fin (m + 1)) : complicialHorn.{u} m k ⟶ complicial.{u} m k :=
  Strat.Hom.mk Λ[m, k].ι fun _ _ hx => hx

/-- Complicial fibrations: maps with the right lifting property against complicial horns. -/
def IsFibration {A B : Strat.{u}} (p : A ⟶ B) : Prop :=
  ∀ (m : ℕ) (k : Fin (m + 1)), 1 ≤ m → HasLiftingProperty (hornInclusion.{u} m k) p

/-- `n`-complicial sets, a model of `(∞,n)`-categories. -/
structure IsComplicial (n : ℕ) (A : Strat.{u}) : Prop where
  /-- complicial horns have fillers -/
  fill : ∀ (m : ℕ) (k : Fin (m + 1)), 1 ≤ m → ∀ g : complicialHorn.{u} m k ⟶ A,
    ∃ h : complicial.{u} m k ⟶ A, hornInclusion m k ≫ h = g
  /-- if the faces next to the `k`-th one of a `k`-complicial simplex are marked, then so is the
  `k`-th face -/
  thin : ∀ (m : ℕ) (k : Fin (m + 3)) (g : complicial.{u} (m + 2) k ⟶ A),
    (∀ j : Fin (m + 3), (j : ℕ) + 1 = k ∨ (j : ℕ) = k + 1 →
      A.X.δ j (yonedaEquiv (Strat.Hom.f g)) ∈ A.marked (m + 1)) →
    A.X.δ k (yonedaEquiv (Strat.Hom.f g)) ∈ A.marked (m + 1)
  /-- all simplices of dimension greater than `n` are marked -/
  trivial : ∀ r, n < r → A.marked r = Set.univ

/-- Two vertices of a simplicial set lie in the same connected component. -/
def SameComponent (X : SSet.{u}) : X _⦋0⦌ → X _⦋0⦌ → Prop :=
  Relation.EqvGen fun x y => ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ X.δ 0 e = y

/-- For `n ≥ 1`: the maps `Δ[a] → Δ[b]` are fibrations between `n`-complicial sets, and there is no
functor `Q` from simplicial sets to `n`-complicial sets with a natural map `X → Q X` such that `Q`
preserves pullbacks, sends the maps `Δ[a] → Δ[b]` to fibrations, and does not join different
components. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (∀ (a b : ℕ) (φ : ⦋a⦌ ⟶ ⦋b⦌), IsComplicial n (one.{u}.obj Δ[a]) ∧
        IsFibration (one.{u}.map (SSet.stdSimplex.map φ))) ∧
      ¬ ∃ (Q : SSet.{u} ⥤ Strat.{u}) (η : one.{u} ⟶ Q),
        (∀ X, IsComplicial n (Q.obj X)) ∧
        PreservesLimitsOfShape WalkingCospan Q ∧
        (∀ (a b : ℕ) (φ : ⦋a⦌ ⟶ ⦋b⦌), IsFibration (Q.map (SSet.stdSimplex.map φ))) ∧
        (∀ (X : SSet.{u}) (x y : X _⦋0⦌),
          (∃ e : (Q.obj X).X _⦋1⦌, (Q.obj X).X.δ 1 e = (Strat.Hom.f (η.app X)).app _ x ∧
            (Q.obj X).X.δ 0 e = (Strat.Hom.f (η.app X)).app _ y) → SameComponent X x y) := by
  sorry

end OMA.S_mo_413366
