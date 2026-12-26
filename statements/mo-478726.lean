import Mathlib

/-!
# A bar-invariant almost orthonormal basis is determined by the two conditions of Lusztig

Source: https://mathoverflow.net/questions/478726

The post recalls the characterization of the canonical basis in the K-theory of a Springer fiber: its elements are
fixed by an involution, and the pairing of two of them lies in delta_ab + v ℤ[v].  It asks whether an analogous
characterization exists in the equivariant K-theory of the Springer resolution.  main proves the uniqueness half of
any such characterization, in the generality of a module over ℤ[v, v⁻¹] with an index set of any size: if one basis
C with these two properties exists, then the elements xi that are fixed by the involution and satisfy
(xi, xi) in 1 + v ℤ[v] are exactly the elements C a and - C a.  So the two conditions determine the basis up to signs.

* The module M is over the Laurent polynomials ℤ[T;T⁻¹], and T plays the role of v.
* beta is additive and semilinear for the involution invert, which sends v to v⁻¹.
* pair is additive in both variables, linear in the first, and in the second either linear or semilinear for invert;
  tau records which of the two.  Both conventions occur in the literature.
* InShift c g says that g lies in c + v ℤ[v].
-/

namespace OMA.S_mo_478726

open LaurentPolynomial

/-- The Laurent polynomial g is a polynomial in v with constant term c, that is, g lies in c + v ℤ[v]. -/
def InShift (c : ℤ) (g : ℤ[T;T⁻¹]) : Prop :=
  ∃ G : Polynomial ℤ, Polynomial.toLaurent G = g ∧ G.coeff 0 = c

theorem main :
    ∀ (M I : Type) [AddCommGroup M] [Module ℤ[T;T⁻¹] M] [DecidableEq I]
      (β : M →+ M) (pair : M →+ M →+ ℤ[T;T⁻¹]) (τ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹])
      (C : Module.Basis I ℤ[T;T⁻¹] M),
      -- the involution is semilinear
      (∀ (p : ℤ[T;T⁻¹]) (x : M), β (p • x) = invert p • β x) →
      -- the pairing is linear in the first variable, and linear or semilinear in the second
      (∀ (p : ℤ[T;T⁻¹]) (x y : M), pair (p • x) y = p * pair x y) →
      ((∀ p, τ p = p) ∨ (∀ p, τ p = invert p)) →
      (∀ (p : ℤ[T;T⁻¹]) (x y : M), pair x (p • y) = τ p * pair x y) →
      -- the basis C is fixed by the involution and almost orthonormal
      (∀ a, β (C a) = C a) →
      (∀ a b, InShift (if a = b then 1 else 0) (pair (C a) (C b))) →
      -- the signed basis is cut out by the two conditions
      (∀ ξ : M, (β ξ = ξ ∧ InShift 1 (pair ξ ξ)) ↔ ∃ a, ξ = C a ∨ ξ = -C a) ∧
      -- hence any other basis with the two properties agrees with C up to signs
      (∀ (J : Type) [DecidableEq J] (D : Module.Basis J ℤ[T;T⁻¹] M),
        (∀ b, β (D b) = D b) →
        (∀ b c, InShift (if b = c then 1 else 0) (pair (D b) (D c))) →
        ∀ b, ∃ a, D b = C a ∨ D b = -C a) := by
  sorry

end OMA.S_mo_478726
