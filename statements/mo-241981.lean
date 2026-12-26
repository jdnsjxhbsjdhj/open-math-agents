import Mathlib

/-!
MathOverflow 241981: in the computation of E^*(CP^n) by the Atiyah-Hirzebruch spectral sequence,
in which sense is the class x_H tensor 1 equal to the orientation x_E, and why does the module
structure follow?

Algebraic model: k is the coefficient ring, R the ring E^*(CP^n), F i the multiplicative skeletal
filtration (kernel of restriction to the (2i-1)-skeleton), so F 0 = R and F (n+1) = 0. A class g is
called a symbol generator if g lies in F 1 and each quotient F i / F (i+1) is free of rank one over
k on the class of g^i. This is what the collapsed multiplicative spectral sequence provides.

Proved:
1. a symbol generator g gives an isomorphism of k-algebras k[X]/(X^(n+1)) = R with X ↦ g;
2. for n at least 1, x is again a symbol generator iff x is a unit multiple of g modulo F 2, i.e.
   iff x restricts to a unit multiple of the generator on CP^1; so an orientation x_E works as soon
   as its leading symbol agrees with the one of x_H tensor 1;
3. the agreement is only modulo F 2: over the coefficients Z[v] with v of cohomological degree -2
   (as for connective complex K-theory) the classes x and x + v x^2 have the same degree 2, the
   same restriction modulo x^2, and differ modulo x^3. So restriction from CP^2 to CP^1 in degree 2
   is not injective in this model although the coefficients are connective.
Not proved: the construction of the spectral sequence, its multiplicativity and its collapse.
-/

namespace OMA.S_mo_241981

/-- g lies in filtration one and its powers freely generate the graded pieces up to degree n. -/
def SymbolGenerator {k R : Type} [CommRing k] [CommRing R] [Algebra k R] (F : ℕ → Ideal R) (n : ℕ)
    (g : R) : Prop :=
  g ∈ F 1 ∧ ∀ i ≤ n, (∀ y ∈ F i, ∃ c : k, y - c • g ^ i ∈ F (i + 1)) ∧
    ∀ c : k, c • g ^ i ∈ F (i + 1) → c = 0

theorem main :
    (∀ (k R : Type) [CommRing k] [CommRing R] [Algebra k R] (n : ℕ) (F : ℕ → Ideal R),
      F 0 = ⊤ → (∀ i, F (i + 1) ≤ F i) → (∀ i j, F i * F j ≤ F (i + j)) → F (n + 1) = ⊥ →
      ∀ g : R, SymbolGenerator (k := k) F n g →
        (∃ e : (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ (n + 1)}) ≃ₐ[k] R,
          e (Ideal.Quotient.mk _ Polynomial.X) = g) ∧
        (1 ≤ n → ∀ x : R, SymbolGenerator (k := k) F n x ↔
          ∃ u : kˣ, x - (u : k) • g ∈ F 2)) ∧
    (let v : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
     let x : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
     MvPolynomial.IsWeightedHomogeneous (![-2, 2] : Fin 2 → ℤ) x 2 ∧
     MvPolynomial.IsWeightedHomogeneous (![-2, 2] : Fin 2 → ℤ) (x + v * x ^ 2) 2 ∧
     (x + v * x ^ 2) - x ∈ Ideal.span {x ^ 2} ∧
     (x + v * x ^ 2) - x ∉ Ideal.span {x ^ 3}) := by
  sorry

end OMA.S_mo_241981
