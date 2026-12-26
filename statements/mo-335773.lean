import Mathlib

/-!
# Kashiwara's constructibility theorem: the etale step

Source: https://mathoverflow.net/questions/335773

The post asks about the reduction step in the proof of Theorem 4.7.7 in the book of Hotta, Takeuchi and Tanisaki. For an etale map f : V -> V'
and a D-module M the book says: DR(M) is constructible if and only if f_* DR(M) is, because f is etale, and f_* DR(M) = DR(f_* M). The post asks why etaleness
gives the first claim, and why DR commutes with f_* although f is not assumed proper.

Part 1 (first claim, the direction used to go back from V' to V). Let f : X -> Y be a separated local homeomorphism (the analytification of any separated
etale map), F a sheaf of complex vector spaces on X, S any subset of Y. If f_* F is locally constant of finite rank along S, then F is locally constant
of finite rank along the preimage of S. So a stratification of Y adapted to f_* F pulls back to a stratification of X adapted to F, and algebraic
strata give algebraic strata. No finiteness or properness of f is needed. The reason is that locally F is a direct summand of the inverse image of f_* F.

Part 2 (second claim). Properness cannot be dropped: DR does not commute with f_* for the etale map j : C* -> C, not even in degree 0. Take the
algebraic integrable connection M = (O, d + dx/x^2) on C*. Germs at 0 of horizontal sections of the direct image D-module j_* M are meromorphic germs g
with g' + g/x^2 = 0, and all of them vanish. But j_* of the sheaf of horizontal sections of M has the nonzero germ exp(1/x) at 0.
So the equality f_* DR = DR f_* needs f to be finite over the part of V' under consideration, or M to be regular.
-/

open CategoryTheory Opposite TopologicalSpace Filter Topology

namespace OMA.S_mo_335773

/-- The restriction of F to the subset S is locally constant of finite rank: near each point of S there is a finite dimensional space M of sections of F
such that M maps isomorphically onto the stalk of F at each nearby point of S. -/
def LocConstOn {X : TopCat.{0}} (F : X.Presheaf (ModuleCat.{0} ℂ)) (S : Set X) : Prop :=
  ∀ s ∈ S, ∃ (U : Opens X) (_ : s ∈ U) (M : Submodule ℂ (F.obj (op U))), FiniteDimensional ℂ M ∧
    ∀ (x : X) (hx : x ∈ U), x ∈ S → Function.Bijective fun m : M => (F.germ U x hx).hom (m : F.obj (op U))

theorem main :
    (∀ (X Y : TopCat.{0}) (f : X ⟶ Y), IsLocalHomeomorph f → IsSeparatedMap f →
      ∀ (F : TopCat.Sheaf (ModuleCat.{0} ℂ) X) (S : Set Y),
        LocConstOn ((TopCat.Presheaf.pushforward _ f).obj F.obj) S → LocConstOn F.obj (f ⁻¹' S)) ∧
    (∀ g : ℂ → ℂ, MeromorphicAt g 0 → (∀ᶠ z in 𝓝[≠] 0, deriv g z + g z / z ^ 2 = 0) → ∀ᶠ z in 𝓝[≠] 0, g z = 0) ∧
    ∃ g : ℂ → ℂ, ∀ z, z ≠ 0 → DifferentiableAt ℂ g z ∧ deriv g z + g z / z ^ 2 = 0 ∧ g z ≠ 0 := by
  sorry

end OMA.S_mo_335773
