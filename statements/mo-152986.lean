import Mathlib

/- Algebraic core of Drinfeld level structures and the Katz-Mazur compatibility
principle for level-N structures in mixed characteristic (mo-152986).
In Katz-Mazur theory, a Drinfeld level structure on a 1-dimensional group
scheme model with N-torsion polynomial f(X) in R[X] is a group homomorphism
phi : G ->+ R (where G is a finite group of order N, such as Z/NZ or
(Z/NZ)^2) satisfying the effective Cartier divisor identity in R[X]:
  prod_{a in G} (X - C (phi a)) = f.
We prove:
1. (Base change / functoriality) For any ring homomorphism sigma : R ->+* S,
   the pushed-forward map sigma ∘ phi satisfies the Drinfeld divisor identity
   for f.map sigma in S[X].
2. (Etale recovery away from char p) If R is an integral domain and the
   torsion polynomial f is separable (has no repeated roots, i.e., f.Separable
   or coprime to its derivative f'), then any Drinfeld structure phi for f
   is automatically INJECTIVE (hence recovers a classical etale level structure).
3. (Explicit mu_N case over Z[1/N]) For f = X^N - 1 over a field K with
   (N : K) != 0, every Drinfeld structure phi : G -> K (for any finite type G)
   is injective.
4. (Characteristic p phenomenon) For any prime p and R = ZMod p (or any ring
   of characteristic p), the constant zero map phi = 0 : ZMod p -> ZMod p
   satisfies the Drinfeld divisor identity for f(X) = X^p, even though phi is
   not injective (for p >= 2).
Does not formalize moduli stacks A_g, abelian varieties of dimension g >= 2,
or finite flatness of the Drinfeld level structure morphism. -/
namespace OMA.S_mo_152986

/-- The Drinfeld divisor polynomial prod_{a in G} (X - C (phi a)) in R[X]. -/
noncomputable def drinfeldPoly {G R : Type*} [Fintype G] [CommRing R] (φ : G → R) :
    Polynomial R :=
  ∏ a : G, (Polynomial.X - Polynomial.C (φ a))

theorem main :
    (∀ {G R S : Type*} [Fintype G] [CommRing R] [CommRing S]
        (σ : R →+* S) (φ : G → R) (f : Polynomial R),
        drinfeldPoly φ = f → drinfeldPoly (σ ∘ φ) = f.map σ) ∧
    (∀ {G R : Type*} [Fintype G] [CommRing R] [IsDomain R]
        (φ : G → R) (f : Polynomial R),
        drinfeldPoly φ = f → f.Separable → Function.Injective φ) ∧
    (∀ {G K : Type*} [Fintype G] [Field K] (N : ℕ)
        (φ : G → K),
        (N : K) ≠ 0 →
        drinfeldPoly φ = Polynomial.X ^ N - 1 →
        Function.Injective φ) ∧
    (∀ (p : ℕ) [Fact p.Prime],
        drinfeldPoly (fun _ : ZMod p => (0 : ZMod p)) = Polynomial.X ^ p ∧
        ¬ Function.Injective (fun _ : ZMod p => (0 : ZMod p))) := by
  sorry

end OMA.S_mo_152986
