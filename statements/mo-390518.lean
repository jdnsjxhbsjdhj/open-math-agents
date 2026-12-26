import Mathlib

/-!
# Slice-Fiber Reduction Fails for Non-Contractible Hom-Space Components

Source: https://mathoverflow.net/questions/390518

In MathOverflow question 390518, given arrows `f : X → Y` and `g : Y → Z` in a
model category `M` presenting an ∞-category `𝓜`, the author compares:
1. The connected component of `f` in `𝓜(X, Y)` is contractible.
2. Postcomposition `g_* : 𝓜(X, Y) → 𝓜(X, Z)` restricts to a homotopy equivalence
   between the connected components of `f` and `gf`.

The question claims: "in the case `Z` is fibrant, it can be reduced to the first
question for `f ∈ M_{/Z}(gf, g)`."

This statement formalizes that claimed reduction in `Top` (where every space is
fibrant and mapping spaces are `C(X, Y)` with the compact-open topology), under
the strong hypothesis that `g : C(Y, Z)` is a covering map (hence a Hurewicz and
Serre fibration, so `g` is fibrant in `Top_{/Z}` and its strict slice mapping
space agrees up to homotopy equivalence with the homotopy fiber of `g_*` over
`gf`), and assuming contractibility of the path component of `f` in BOTH the
strict slice mapping space `StrictFiber f g` and the homotopy fiber
`HomotopyFiber f g`.

It is in fact false (disproved in `proofs/mo-390518.lean`): taking `X = PUnit`,
`Y = Z = AddCircle (1 : ℝ)`, `f = const 0`, and `g(y) = 2 • y`, both path
components of the strict and homotopy fibers over `gf` are contractible, yet
`g_*` induces multiplication by `2` on `π₁(S¹)` and is not a homotopy equivalence
between the path components of `f` and `gf`.

What is not stated: the question's open-ended main request asking for an
elementary model-categorical reformulation of (1) and (2) without simplicial
machinery.

Credit: @yhay81
-/

namespace OMA.S_mo_390518

/-- The strict slice mapping space `Top_{/Z}(g ∘ f, g)`. -/
abbrev StrictFiber {X Y Z : Type 0} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) : Type 0 :=
  { h : C(X, Y) // g.comp h = g.comp f }

/-- The homotopy fiber of postcomposition `g_* : C(X, Y) → C(X, Z)` over `g ∘ f`. -/
abbrev HomotopyFiber {X Y Z : Type 0} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) : Type 0 :=
  { p : C(X, Y) × C(unitInterval, C(X, Z)) // p.2 0 = g.comp p.1 ∧ p.2 1 = g.comp f }

/-- The basepoint `(f, const (g ∘ f))` in `HomotopyFiber f g`. -/
def homotopyFiberBase {X Y Z : Type 0} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) : HomotopyFiber f g :=
  ⟨(f, ContinuousMap.const unitInterval (g.comp f)), rfl, rfl⟩

/-- Postcomposition `g_* : C(X, Y) → C(X, Z)` as a continuous map. -/
def postcomp {X Y Z : Type 0} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) : C(C(X, Y), C(X, Z)) where
  toFun h := g.comp h
  continuous_toFun := ContinuousMap.continuous_postcomp g

/-- Restriction of `g_*` to the path components of `f` and `g ∘ f`. -/
def postcompOnComponent {X Y Z : Type 0} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    C(pathComponent f, pathComponent (g.comp f)) where
  toFun h := ⟨g.comp h.1, by
    have hjoin : Joined f h.1 := h.2
    exact hjoin.map (postcomp g).continuous⟩
  continuous_toFun := (postcomp g).continuous.comp continuous_subtype_val |>.subtype_mk _

/-- Predicate asserting that a continuous map is a homotopy equivalence. -/
def IsHomotopyEquiv {A B : Type 0} [TopologicalSpace A] [TopologicalSpace B]
    (φ : C(A, B)) : Prop :=
  ∃ ψ : C(B, A),
    Nonempty (ContinuousMap.Homotopy (ψ.comp φ) (ContinuousMap.id A)) ∧
    Nonempty (ContinuousMap.Homotopy (φ.comp ψ) (ContinuousMap.id B))

theorem main : ∀ (X Y Z : Type 0) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)), IsCoveringMap g → ContractibleSpace (pathComponent (⟨f, rfl⟩ : StrictFiber f g)) → ContractibleSpace (pathComponent (homotopyFiberBase f g)) → IsHomotopyEquiv (postcompOnComponent f g) := by sorry

end OMA.S_mo_390518
