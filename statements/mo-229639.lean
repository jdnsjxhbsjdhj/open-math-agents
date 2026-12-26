import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Connected.Basic

/-!
# MathOverflow 229639: Extra large spherical joins

Source: https://mathoverflow.net/questions/229639

A finite piecewise spherical simplicial complex `K` is *CAT(1)* (or *large*) if and only if all
closed (local) geodesics in `K` and in the spherical links of all simplices of `K` have length at
least `2π`, and is *extra large* if all such closed geodesics have length strictly greater than
`2π` (Moussong 1988; Charney--Davis 1993, Appendix; Charney--Davis 1995).

For piecewise spherical complexes `X` and `Y`, their spherical join `X * Y` is CAT(1) if and only
if `X` and `Y` are CAT(1). The question asks whether an analogue holds up to small metric
perturbation for extra large complexes: if `X` and `Y` are extra large, can one always perturb the
piecewise spherical metric on `X * Y` by an arbitrarily small amount to obtain an extra large
piecewise spherical metric on `X * Y`?
-/

namespace OMA.S_mo_229639

open scoped BigOperators Classical

/-- A finite simplicial complex on vertex type `V` equipped with an edge-length function assigning
spherical edge lengths to pairs of vertices. -/
structure SphComplex (V : Type*) where
  faces : Set (Finset V)
  len : V → V → ℝ

/-- The cosine Gram matrix `(cos (K.len u v))_{u, v ∈ σ}` of a finite vertex set `σ`. -/
noncomputable def gramMatrix {V : Type*} (K : SphComplex V) (σ : Finset V) : Matrix σ σ ℝ :=
  fun u v => Real.cos (K.len u.1 v.1)

/-- `K` is a valid piecewise spherical simplicial complex: `faces` is a nonempty abstract
simplicial complex on `V` containing every vertex singleton, `len` is symmetric with zero diagonal
and edge lengths strictly between `0` and `π`, and every simplex `σ ∈ K.faces` has strictly
positive definite cosine Gram matrix (so each simplex is realized by a nondegenerate spherical
simplex on the unit sphere, agreeing isometrically along shared faces). -/
def IsValidSphComplex {V : Type*} [DecidableEq V] (K : SphComplex V) : Prop :=
  K.faces.Nonempty ∧
    (∀ v : V, ({v} : Finset V) ∈ K.faces) ∧
    (∀ σ ∈ K.faces, σ.Nonempty) ∧
    (∀ σ ∈ K.faces, ∀ τ : Finset V, τ ⊆ σ → τ.Nonempty → τ ∈ K.faces) ∧
    (∀ u v : V, K.len u v = K.len v u) ∧
    (∀ v : V, K.len v v = 0) ∧
    (∀ u v : V, u ≠ v → ({u, v} : Finset V) ∈ K.faces →
      0 < K.len u v ∧ K.len u v < Real.pi) ∧
    (∀ σ ∈ K.faces, (gramMatrix K σ).PosDef)

/-- The closed spherical simplex associated with `σ`, realized in nonnegative cone coordinates of
unit Gram norm and vanishing outside `σ`. -/
def Cell {V : Type*} [Fintype V] (K : SphComplex V) (σ : Finset V) : Set (V → ℝ) :=
  {x | (∀ v : V, 0 ≤ x v) ∧ (∀ v : V, v ∉ σ → x v = 0) ∧
    ∑ u : V, ∑ v : V, x u * x v * Real.cos (K.len u v) = 1}

/-- The geometric realization of `K` as the union of its closed spherical simplices. -/
def Carrier {V : Type*} [Fintype V] (K : SphComplex V) : Set (V → ℝ) :=
  {x | ∃ σ ∈ K.faces, x ∈ Cell K σ}

/-- The intrinsic spherical distance on a common cell of `K`. -/
noncomputable def cellDist {V : Type*} [Fintype V] (K : SphComplex V) (x y : V → ℝ) : ℝ :=
  Real.arccos (∑ u : V, ∑ v : V, x u * y v * Real.cos (K.len u v))

/-- Lengths of finite piecewise spherical chains joining `x` to `y` in `K`. -/
def ChainLengths {V : Type*} [Fintype V] (K : SphComplex V) (x y : V → ℝ) : Set ℝ :=
  {s | ∃ (m : ℕ) (p : Fin (m + 1) → V → ℝ),
    p 0 = x ∧
    p (Fin.last m) = y ∧
    (∀ j : Fin m, ∃ σ ∈ K.faces, p j.castSucc ∈ Cell K σ ∧ p j.succ ∈ Cell K σ) ∧
    s = ∑ j : Fin m, cellDist K (p j.castSucc) (p j.succ)}

/-- The intrinsic piecewise spherical distance on `K` (infimum of piecewise spherical chain
lengths). -/
noncomputable def sphDist {V : Type*} [Fintype V] (K : SphComplex V) (x y : V → ℝ) : ℝ :=
  sInf (ChainLengths K x y)

/-- A closed (unit-speed local) geodesic of length `L` in `K`: a continuous `L`-periodic curve in
`Carrier K` that is locally an isometric embedding with respect to `sphDist`. -/
def IsClosedGeodesic {V : Type*} [Fintype V] (K : SphComplex V) (L : ℝ)
    (γ : ℝ → V → ℝ) : Prop :=
  Continuous γ ∧
    (∀ t : ℝ, γ t ∈ Carrier K) ∧
    (∀ t : ℝ, γ (t + L) = γ t) ∧
    (∀ t : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ s₁ s₂ : ℝ, |s₁ - t| < δ → |s₂ - t| < δ →
      (ChainLengths K (γ s₁) (γ s₂)).Nonempty ∧ sphDist K (γ s₁) (γ s₂) = |s₁ - s₂|)

/-- Every closed geodesic in `K` has length strictly greater than `2π`. -/
def HasSystoleGtTwoPi {V : Type*} [Fintype V] (K : SphComplex V) : Prop :=
  ∀ (L : ℝ) (γ : ℝ → V → ℝ), 0 < L → IsClosedGeodesic K L γ → 2 * Real.pi < L

/-- The vertex type of the link `lk(σ, K)` of a simplex `σ` in `K`. -/
def LinkVert {V : Type*} [DecidableEq V] (K : SphComplex V) (σ : Finset V) : Type _ :=
  {v : V // v ∉ σ ∧ insert v σ ∈ K.faces}

noncomputable instance {V : Type*} [Fintype V] [DecidableEq V]
    (K : SphComplex V) (σ : Finset V) : Fintype (LinkVert K σ) :=
  inferInstanceAs (Fintype {v : V // v ∉ σ ∧ insert v σ ∈ K.faces})

instance {V : Type*} [DecidableEq V] (K : SphComplex V) (σ : Finset V) :
    DecidableEq (LinkVert K σ) :=
  inferInstanceAs (DecidableEq {v : V // v ∉ σ ∧ insert v σ ∈ K.faces})

/-- Orthogonal-complement (Schur-complement) inner product of `u` and `w` perpendicular to `σ` in
a spherical realization of `σ ∪ {u, w}`. -/
noncomputable def linkInner {V : Type*} (K : SphComplex V) (σ : Finset V) (u w : V) : ℝ :=
  Real.cos (K.len u w) -
    dotProduct (fun a : σ => Real.cos (K.len u a.1))
      ((gramMatrix K σ)⁻¹.mulVec (fun b : σ => Real.cos (K.len w b.1)))

/-- The piecewise spherical link `lk(σ, K)` of a simplex `σ` in `K`. -/
noncomputable def linkComplex {V : Type*} [DecidableEq V] (K : SphComplex V) (σ : Finset V) :
    SphComplex (LinkVert K σ) where
  faces := {τ | τ.Nonempty ∧ σ ∪ τ.image Subtype.val ∈ K.faces}
  len u w :=
    if u = w then 0
    else Real.arccos (linkInner K σ u.1 w.1 /
      (Real.sqrt (linkInner K σ u.1 u.1) * Real.sqrt (linkInner K σ w.1 w.1)))

/-- `K` is *extra large* if all closed geodesics in `K` and in the links of all simplices of `K`
have length strictly greater than `2π`. -/
def IsExtraLarge {V : Type*} [Fintype V] [DecidableEq V] (K : SphComplex V) : Prop :=
  HasSystoleGtTwoPi K ∧ ∀ σ ∈ K.faces, HasSystoleGtTwoPi (linkComplex K σ)

/-- Left vertex slice `{v : V | Sum.inl v ∈ ρ}` of a simplex in `V ⊕ W`. -/
noncomputable def leftVerts {V W : Type*} [Fintype V] (ρ : Finset (V ⊕ W)) : Finset V :=
  Finset.univ.filter fun v => Sum.inl v ∈ ρ

/-- Right vertex slice `{w : W | Sum.inr w ∈ ρ}` of a simplex in `V ⊕ W`. -/
noncomputable def rightVerts {V W : Type*} [Fintype W] (ρ : Finset (V ⊕ W)) : Finset W :=
  Finset.univ.filter fun w => Sum.inr w ∈ ρ

/-- The spherical join `X * Y` of two piecewise spherical simplicial complexes `X` and `Y`, with
all edges between `X` and `Y` of length `π / 2`. -/
noncomputable def sphericalJoin {V W : Type*} [Fintype V] [Fintype W]
    (X : SphComplex V) (Y : SphComplex W) : SphComplex (V ⊕ W) where
  faces := {ρ | ρ.Nonempty ∧
    (leftVerts ρ = ∅ ∨ leftVerts ρ ∈ X.faces) ∧
    (rightVerts ρ = ∅ ∨ rightVerts ρ ∈ Y.faces)}
  len
    | Sum.inl v₁, Sum.inl v₂ => X.len v₁ v₂
    | Sum.inr w₁, Sum.inr w₂ => Y.len w₁ w₂
    | Sum.inl _, Sum.inr _ => Real.pi / 2
    | Sum.inr _, Sum.inl _ => Real.pi / 2

/-- `Z` is an `ε`-perturbation of the piecewise spherical metric on `K` if `Z` is a valid
piecewise spherical metric on `K.faces` whose edge lengths all differ from those of `K` by strictly
less than `ε`. -/
def IsMetricPerturbation {V : Type*} [DecidableEq V] (K Z : SphComplex V) (ε : ℝ) : Prop :=
  IsValidSphComplex Z ∧
    Z.faces = K.faces ∧
    ∀ u v : V, u ≠ v → ({u, v} : Finset V) ∈ K.faces → |Z.len u v - K.len u v| < ε

/-- If `X` and `Y` are extra large finite connected piecewise spherical simplicial complexes, can
the spherical join metric on `X * Y` always be perturbed by an arbitrarily small amount to obtain
an extra large piecewise spherical metric on `X * Y`? -/
theorem main :
    ∀ (V W : Type) [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
      (X : SphComplex V) (Y : SphComplex W),
      IsValidSphComplex X →
      IsValidSphComplex Y →
      IsConnected (Carrier X) →
      IsConnected (Carrier Y) →
      IsExtraLarge X →
      IsExtraLarge Y →
      ∀ ε : ℝ, 0 < ε →
        ∃ Z : SphComplex (V ⊕ W),
          IsMetricPerturbation (sphericalJoin X Y) Z ε ∧ IsExtraLarge Z := by
  sorry

end OMA.S_mo_229639
