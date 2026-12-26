import Mathlib

/-!
# Borger Frobenius-lift families and multiplicative monoid actions

Source: https://mathoverflow.net/questions/437369
Credit: @Kay0k1

In Borger's approach to geometry over F_1, a torsion-free lambda-ring is a commutative ring R
equipped with pairwise commuting ring endomorphisms phi_p indexed by prime numbers p such that
each phi_p lifts the p-th power Frobenius modulo p. Connes and Consani note that such data
correspond to an action of the multiplicative monoid of positive natural numbers on R by ring
endomorphisms (a ring object in the presheaf topos on BN*).

We prove:
1. For every commutative ring R, families of pairwise commuting ring endomorphisms
   phi : Nat.Primes -> (R ->+* R) are in canonical bijection with monoid homomorphisms
   Phi : PNat ->* (R ->+* R) (under composition), sending each prime p to phi p.
2. If each phi p is a Frobenius lift modulo p, then the unique multiplicative extension Phi
   satisfies the iterated Frobenius-lift congruence Phi(p^k)(x) = x^(p^k) mod p for all k : Nat
   and all x : R (equivalently, the induced endomorphism on R / (p) equals x |-> x^(p^k)).
3. For R = Int, the only monoid action PNat ->* (Int ->+* Int) is the trivial action.

Scope: algebraic equivalence between pairwise commuting prime-indexed ring endomorphisms and
PNat-actions by ring endomorphisms, iterated Frobenius-lift congruence, and uniqueness on Int.
Does not construct Connes-Consani Gamma-spaces, cyclic homology, or Borger's wittification
adjunction.
-/

namespace OMA.S_mo_437369

theorem main :
    (∀ (R : Type) [CommRing R],
      ∃ (e : {φ : Nat.Primes → (R →+* R) // ∀ p q, (φ p).comp (φ q) = (φ q).comp (φ p)} ≃
             (ℕ+ →* (R →+* R))),
        (∀ φ p, e φ ⟨p.1, p.2.pos⟩ = φ.1 p) ∧
        (∀ (φ : {φ : Nat.Primes → (R →+* R) // ∀ p q, (φ p).comp (φ q) = (φ q).comp (φ p)}),
          (∀ (p : Nat.Primes) (x : R), ∃ y : R, φ.1 p x = x ^ p.1 + (p.1 : R) * y) →
          ∀ (p : Nat.Primes) (k : ℕ) (x : R),
            ∃ y : R, e φ (⟨p.1, p.2.pos⟩ ^ k) x = x ^ (p.1 ^ k) + (p.1 : R) * y)) ∧
    (∀ (Φ : ℕ+ →* (ℤ →+* ℤ)) (n : ℕ+), Φ n = RingHom.id ℤ) := by
  sorry

end OMA.S_mo_437369
