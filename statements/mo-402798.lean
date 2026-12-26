import Mathlib

/-!
# Algebraic cocycles of weight one on the spectrum of a field

Source: https://mathoverflow.net/questions/402798
Credit: @Kay0k1

The post computes `Mor(X, ℙ^d)` for `X = Spec F`, where `F` is the function field of a complex variety, and
asks what the group completion of `∐_d Mor(Spec F, ℙ^d)` looks like, and whether it is an infinite
symmetric product.

The monoid structure of Friedlander and Lawson comes from `ℙ^d = Sym^d ℙ¹`: a point of `ℙ^d` is a binary form of
degree `d` up to a constant, and the sum of cocycles is the product of forms.  The theorem determines this
monoid for a field `F`, without its topology.
* `form c` is the binary form with coefficients `c 0, ..., c d`.
* `Cyc F` is the monoid of nonzero homogeneous elements of `F[X₀, X₁]` up to constants, under multiplication.
* `ClosedPoint F` is the set of irreducible elements of `Cyc F`: these are the closed points of `ℙ¹` over `F`.
* `lin P` is the class of the linear form that vanishes at `P ∈ ℙ¹(F)`.

(1) `∐_d ℙ^d(F) = Cyc F`.  In particular `Mor(Spec F, ℙ^d)` is the set `ℙ^d(F)`, and not a
    product of `Spec F` and `ℙ^d`.
(2) `Cyc F` is the free commutative monoid on the closed points of `ℙ¹` over `F`: these are the effective
    divisors on `ℙ¹` over `F`.  So the group completion is the free abelian group on the closed points.
(3) The symmetric product of the set `ℙ¹(F)` embeds in `Cyc F`.
(4) It is all of `Cyc F` if and only if `F` is algebraically closed.
(5) For the function field `F = k(t)` it is not all of `Cyc F`.

So the infinite symmetric product suggested in the post, built from the points of `ℙ¹` with values in `F`, is too
small: points of `ℙ¹` over finite extensions of `F` are missing.

Caveats: the theorem describes the discrete monoid.  The topology on the spaces of morphisms, their
colimit over open subsets of `X`, and the homotopy groups of the group completion are not treated, so the
isomorphisms `L¹H⁰ = ℤ` and `L¹H¹ = H¹(X, ℤ)` are not derived here.  That the irreducible forms are the closed points
of `ℙ¹` over `F` is the standard description and is used as the definition.
-/

namespace OMA.S_mo_402798

open MvPolynomial LinearAlgebra.Projectivization

variable {F : Type} [Field F]

/-- The binary form of degree `d` with coefficients `c`. -/
noncomputable def form {d : ℕ} (c : Fin (d + 1) → F) : MvPolynomial (Fin 2) F :=
  ∑ i : Fin (d + 1), C (c i) * (X 0 ^ (d - i : ℕ) * X 1 ^ (i : ℕ))

/-- Nonzero binary forms up to constants. -/
def Cyc (F : Type) [Field F] : Submonoid (Associates (MvPolynomial (Fin 2) F)) where
  carrier := {a | ∃ (d : ℕ) (p : MvPolynomial (Fin 2) F), p ≠ 0 ∧ p.IsHomogeneous d ∧ Associates.mk p = a}
  one_mem' := ⟨0, 1, one_ne_zero, isHomogeneous_one _ _, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨d, p, hp, hd, rfl⟩ ⟨e, q, hq, he, rfl⟩
    exact ⟨d + e, p * q, mul_ne_zero hp hq, hd.mul he, rfl⟩

/-- The closed points of the projective line over `F`. -/
abbrev ClosedPoint (F : Type) [Field F] : Type :=
  {a : Associates (MvPolynomial (Fin 2) F) // a ∈ Cyc F ∧ Irreducible a}

/-- The class of the linear form that vanishes at a point of `ℙ¹(F)`. -/
noncomputable def lin (P : ℙ F (Fin 2 → F)) : Associates (MvPolynomial (Fin 2) F) :=
  Associates.mk (C (P.rep 1) * X 0 - C (P.rep 0) * X 1)

theorem main :
    -- (1)
    (∀ (F : Type) [Field F], ∃ e : (Σ d : ℕ, ℙ F (Fin (d + 1) → F)) ≃ Cyc F,
      ∀ (d : ℕ) (c : Fin (d + 1) → F) (hc : c ≠ 0),
        (e ⟨d, Projectivization.mk F c hc⟩ : Associates (MvPolynomial (Fin 2) F)) = Associates.mk (form c)) ∧
    -- (2)
    (∀ (F : Type) [Field F], Function.Bijective (fun s : Multiset (ClosedPoint F) =>
      (s.map (fun a => (⟨a.1, a.2.1⟩ : Cyc F))).prod)) ∧
    -- (3)
    (∀ (F : Type) [Field F], (∀ P, lin (F := F) P ∈ Cyc F) ∧
      Function.Injective (fun s : Multiset (ℙ F (Fin 2 → F)) => (s.map lin).prod)) ∧
    -- (4)
    (∀ (F : Type) [Field F], (∀ a ∈ Cyc F, ∃ s : Multiset (ℙ F (Fin 2 → F)), (s.map lin).prod = a) ↔
      IsAlgClosed F) ∧
    -- (5)
    (∀ (k : Type) [Field k], ∃ a ∈ Cyc (RatFunc k),
      ∀ s : Multiset (ℙ (RatFunc k) (Fin 2 → RatFunc k)), (s.map lin).prod ≠ a) := by
  sorry

end OMA.S_mo_402798
