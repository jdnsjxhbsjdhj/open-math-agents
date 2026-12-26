import Mathlib

/-!
# An `(∞,2)`-category lifts against the third family of generating scaled anodyne maps

Source: https://mathoverflow.net/questions/461820

The post compares two definitions.

* `(∞,2)`-categories as in Kerodon, Definition 5.5.1.3: simplicial sets `X` with conditions on inner
  horns of dimension two, on degenerate `2`-simplices and on two kinds of outer horns
  (`IsInftyTwoCategory` below), where a `2`-simplex is thin if inner horns of dimension at least `3`
  whose middle triangle is the given one can be filled (`IsThin` below).
* weak `∞`-bicategories of Lurie, defined by lifting against scaled anodyne maps.

It asks why an `(∞,2)`-category, scaled by its thin `2`-simplices, lifts against the family (C):
`(Λ^n_0 ⊔_{Δ^{0,1}} Δ^0, T) ⊆ (Δ^n ⊔_{Δ^{0,1}} Δ^0, T)` for `n > 2`, where `T` consists of the
degenerate `2`-simplices and of the image of `Δ^{0,1,n}`.

A scaled map from the source of (C) to `X` is a map `f : Λ^n_0 → X` which sends the edge `{0, 1}` to
a degenerate edge and the triangle `{0, 1, n}` to a thin `2`-simplex (degenerate `2`-simplices are
thin by an axiom). The theorem says that every such `f` extends to `Δ^n`. In the axioms of an
`(∞,2)`-category the outer horn can be filled only if the triangle `{0, 1, n}` is degenerate.
-/

namespace OMA.S_mo_461820

open CategoryTheory Simplicial SSet

universe u

/-- A `2`-simplex `σ` of `X` is thin if for all `n ≥ 3` and `0 < i < n`, every map `Λ^n_i → X` whose
value on the triangle `{i - 1, i, i + 1}` is `σ` extends to `Δ^n`. -/
def IsThin (X : SSet.{u}) (σ : X _⦋2⦌) : Prop :=
  ∀ (n : ℕ) (i a b : Fin (n + 1)), 3 ≤ n → (a : ℕ) + 1 = i → (i : ℕ) + 1 = b →
    ∀ f : (Λ[n, i] : SSet.{u}) ⟶ X,
      (∀ t : (Λ[n, i] : SSet.{u}) _⦋2⦌, t.1 0 = a → t.1 1 = i → t.1 2 = b → f.app _ t = σ) →
      ∃ g : Δ[n] ⟶ X, Λ[n, i].ι ≫ g = f

/-- An `(∞,2)`-category in the sense of Kerodon, Definition 5.5.1.3. -/
structure IsInftyTwoCategory (X : SSet.{u}) : Prop where
  /-- every inner horn of dimension `2` has a thin filler -/
  exists_thin : ∀ f : (Λ[2, 1] : SSet.{u}) ⟶ X,
    ∃ g : Δ[2] ⟶ X, Λ[2, 1].ι ≫ g = f ∧ IsThin X (yonedaEquiv g)
  /-- degenerate `2`-simplices are thin -/
  thin_degenerate : ∀ σ ∈ X.degenerate 2, IsThin X σ
  /-- horns `Λ^n_0` with left degenerate triangle `{0, 1, n}` can be filled -/
  fill_left : ∀ (n : ℕ), 3 ≤ n → ∀ f : (Λ[n, 0] : SSet.{u}) ⟶ X,
    (∀ t : (Λ[n, 0] : SSet.{u}) _⦋2⦌, (t.1 0 : ℕ) = 0 → (t.1 1 : ℕ) = 1 → (t.1 2 : ℕ) = n →
      ∃ e : X _⦋1⦌, f.app _ t = X.σ 0 e) →
    ∃ g : Δ[n] ⟶ X, Λ[n, 0].ι ≫ g = f
  /-- horns `Λ^n_n` with right degenerate triangle `{0, n - 1, n}` can be filled -/
  fill_right : ∀ (n : ℕ), 3 ≤ n → ∀ f : (Λ[n, Fin.last n] : SSet.{u}) ⟶ X,
    (∀ t : (Λ[n, Fin.last n] : SSet.{u}) _⦋2⦌,
      (t.1 0 : ℕ) = 0 → (t.1 1 : ℕ) + 1 = n → (t.1 2 : ℕ) = n →
      ∃ e : X _⦋1⦌, f.app _ t = X.σ 1 e) →
    ∃ g : Δ[n] ⟶ X, Λ[n, Fin.last n].ι ≫ g = f

/-- Lifting against the family (C): if `X` is an `(∞,2)`-category and `n > 2`, then every map
`f : Λ^n_0 → X` which is degenerate on the edge `{0, 1}` and thin on the triangle `{0, 1, n}`
extends to `Δ^n`. -/
theorem main :
    ∀ X : SSet.{u}, IsInftyTwoCategory X → ∀ n : ℕ, 2 < n → ∀ f : (Λ[n, 0] : SSet.{u}) ⟶ X,
      (∀ t : (Λ[n, 0] : SSet.{u}) _⦋1⦌, (t.1 0 : ℕ) = 0 → (t.1 1 : ℕ) = 1 →
        f.app _ t ∈ X.degenerate 1) →
      (∀ t : (Λ[n, 0] : SSet.{u}) _⦋2⦌, (t.1 0 : ℕ) = 0 → (t.1 1 : ℕ) = 1 → (t.1 2 : ℕ) = n →
        IsThin X (f.app _ t)) →
      ∃ g : Δ[n] ⟶ X, Λ[n, 0].ι ≫ g = f := by
  sorry

end OMA.S_mo_461820
