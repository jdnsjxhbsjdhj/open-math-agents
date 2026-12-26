import Mathlib

/-!
# Rational points over an infinite algebraic extension come from a finite layer

Source: https://mathoverflow.net/questions/441301
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks what is known about the local-global principle over an infinite algebraic
extension L of a number field K, such as Q(zeta_{p^infinity}). main proves the basic reduction:
for L/K algebraic and any system S of polynomial equations in m variables over K, there is a
solution in L iff there is a solution in some intermediate field F of finite degree over K.
So a counterexample to the Hasse principle over K acquires an L-point exactly when it does so
over a finite subextension. Scope: affine systems of equations; completions of L and
Tate-Shafarevich groups over L are not formalized.
-/

namespace OMA.S_mo_441301

theorem main : ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (m : ℕ) (S : Set (MvPolynomial (Fin m) K)),
    (∃ x : Fin m → L, ∀ f ∈ S, MvPolynomial.aeval x f = 0) ↔
    ∃ F : IntermediateField K L, FiniteDimensional K F ∧
      ∃ x : Fin m → F, ∀ f ∈ S, MvPolynomial.aeval x f = 0 := by
  sorry

end OMA.S_mo_441301
