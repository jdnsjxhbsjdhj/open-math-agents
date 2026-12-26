import Mathlib

/-!
# Differences of invariant Euler derivations and their generators

Source: https://mathoverflow.net/questions/291684
Credit: @Kay0k1

The question asks whether the invariant Deligne class of a star product invariant under a Lie
algebra can be computed from invariant local nu-Euler derivations. Main formalizes the algebraic
mechanism behind that construction, in any ring A with a formal parameter nu. A nu-Euler derivation
is an additive derivation E with E(nu) = nu, and an invariance direction is a derivation L with
L(nu) = 0 commuting with the Euler derivations. Then: (1) the difference of two nu-Euler
derivations is a derivation, (2) it is nu-linear, (3) it commutes with L, and (4) whenever
nu times this difference is the inner derivation of an element d, the element L(d) is central.
Point (4) is why the Cech cochain of generators d built from invariant local Euler derivations is
invariant only modulo the centre, which is where the extra invariant (Lie algebra cohomology)
component of the class comes from. Scope: only this ring level mechanism is proved. Star products,
symplectic manifolds, the Deligne class and its invariant refinement are not defined, and the
question whether the class is computed this way is not answered. WEAK to partial fit.
-/

namespace OMA.S_mo_291684

theorem main :
    ∀ (A : Type) [Ring A] (ν : A) (E₁ E₂ L : A →+ A),
      (∀ a b : A, E₁ (a * b) = E₁ a * b + a * E₁ b) →
      (∀ a b : A, E₂ (a * b) = E₂ a * b + a * E₂ b) →
      (∀ a b : A, L (a * b) = L a * b + a * L b) →
      E₁ ν = ν → E₂ ν = ν → L ν = 0 →
      (∀ a : A, L (E₁ a) = E₁ (L a)) → (∀ a : A, L (E₂ a) = E₂ (L a)) →
      (∀ a b : A, (E₁ - E₂) (a * b) = (E₁ - E₂) a * b + a * (E₁ - E₂) b) ∧
      (∀ a : A, (E₁ - E₂) (ν * a) = ν * (E₁ - E₂) a) ∧
      (∀ a : A, L ((E₁ - E₂) a) = (E₁ - E₂) (L a)) ∧
      (∀ d : A, (∀ a : A, ν * (E₁ a - E₂ a) = d * a - a * d) →
        ∀ a : A, L d * a = a * L d) := by
  sorry

end OMA.S_mo_291684
