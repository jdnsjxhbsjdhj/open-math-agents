import Mathlib

/-!
# Étale monomorphisms are open immersions (in `Scheme` and on the small étale site)

Source: https://mathoverflow.net/questions/416070
Claim lives in: a comment on the question ("an étale morphism is an open immersion if and only if
it is a monomorphism"), noting the categorical characterization of open immersions inside the
étale site.

Conventions mapped to Mathlib:
- Schemes and morphisms of schemes are modeled by `AlgebraicGeometry.Scheme.{u}` and `f : X ⟶ Y`.
- Étale morphisms are modeled by `AlgebraicGeometry.Etale f`.
- Open immersions are modeled by `AlgebraicGeometry.IsOpenImmersion f`.
- Categorical monomorphisms are modeled by `CategoryTheory.Mono`.
- The small étale site over `Y` is modeled by `AlgebraicGeometry.Scheme.Etale Y`, with underlying
  scheme morphism `φ.left : U.left ⟶ V.left`.
- The diagonal morphism is `CategoryTheory.Limits.pullback.diagonal f`.

Statement:
For any universe `u`:
1. Every étale morphism of schemes `f : X ⟶ Y` is an open immersion if and only if it is a
   monomorphism in `Scheme.{u}`.
2. For any morphism `φ : U ⟶ V` in the small étale site `Y.Etale`, its underlying morphism of
   schemes `φ.left` is an open immersion if and only if `φ` is a monomorphism in `Y.Etale`.
3. Every étale morphism of schemes `f : X ⟶ Y` is an open immersion if and only if its diagonal
   `pullback.diagonal f` is an isomorphism.

What is not stated:
This does not formalize the main open-ended question about defining stratified sites/topoi and
generalizing constructible sheaves across étale, lisse-étale, and fppf topologies on schemes,
algebraic spaces, or Artin stacks.

Credit: @yhay81
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OMA.S_mo_416070

theorem main : (∀ {X Y : Scheme.{u}} (f : X ⟶ Y), Etale f → (IsOpenImmersion f ↔ Mono f)) ∧ (∀ {Y : Scheme.{u}} {U V : Y.Etale} (φ : U ⟶ V), IsOpenImmersion φ.left ↔ Mono φ) ∧ (∀ {X Y : Scheme.{u}} (f : X ⟶ Y), Etale f → (IsOpenImmersion f ↔ IsIso (pullback.diagonal f))) := by sorry

end OMA.S_mo_416070
