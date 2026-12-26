/-
Fundamental group of a product: π₁(X × Y, (x₀, y₀)) ≃* π₁(X, x₀) × π₁(Y, y₀)

Source: https://mathoverflow.net/questions/379108
The question recalls SGA 1's theorem that for a proper connected k-scheme X
and a locally noetherian connected k-scheme Y over an algebraically closed field k,
π₁(X ×_k Y) ≅ π₁(X) × π₁(Y) (implying invariance under algebraically closed
extensions π₁(X ×_k L) ≅ π₁(X)), and asks for a reference removing properness
in characteristic 0 (where over ℂ the comparison theorem reduces to topology).

We formalize the exact topological fundamental-group theorems underlying
the comparison step over ℂ:
1. Product isomorphism: For ANY topological spaces X, Y : Type u and ANY
   basepoints x₀ : X, y₀ : Y (no properness or compactness required!):
   FundamentalGroup (X × Y) (x₀, y₀) ≃* (FundamentalGroup X x₀ × FundamentalGroup Y y₀),
   implemented via FundamentalGroupoidFunctor.prodIso (projections π₁(p₁), π₁(p₂)
   with explicit inverse given by Path.Homotopic.prod!).
2. Basepoint independence: If X is path-connected, then for ALL x₀, x₁ : X,
   FundamentalGroup X x₀ ≃* FundamentalGroup X x₁.
3. Point-extension invariance (topological analogue of π₁(X ×_k L) = π₁(X)):
   FundamentalGroup PUnit PUnit.unit is trivial (Subsingleton), and hence
   FundamentalGroup (X × PUnit) (x₀, PUnit.unit) ≃* FundamentalGroup X x₀!

Not formalized: the SGA 1 étale comparison theorem or invariance of étale
π₁ under algebraically closed field extensions in char 0 (Landesman 2020).

Conventions: Explicit universe u; FundamentalGroup via Mathlib's
AlgebraicTopology.FundamentalGroupoid.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_379108

universe u

theorem main : (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y] (x₀ : X) (y₀ : Y), Nonempty (FundamentalGroup (X × Y) (x₀, y₀) ≃* (FundamentalGroup X x₀ × FundamentalGroup Y y₀))) ∧ (∀ (X : Type u) [TopologicalSpace X] [PathConnectedSpace X] (x₀ x₁ : X), Nonempty (FundamentalGroup X x₀ ≃* FundamentalGroup X x₁)) ∧ (∀ (X : Type u) [TopologicalSpace X] (x₀ : X), Subsingleton (FundamentalGroup PUnit.{u + 1} PUnit.unit) ∧ Nonempty (FundamentalGroup (X × PUnit.{u + 1}) (x₀, PUnit.unit) ≃* FundamentalGroup X x₀)) := by sorry

end OMA.S_mo_379108
