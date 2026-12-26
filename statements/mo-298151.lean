import Mathlib

namespace OMA.S_mo_298151

/-!
# Kneser-Milnor prime decomposition: uniqueness of factorizations, b_1 additivity, and S^3 unit

Source: https://mathoverflow.net/q/298151 (question body recalls Kneser-Milnor existence and
uniqueness of prime decompositions M = P_1 # ... # P_k of closed connected orientable 3-manifolds
and asks about uniqueness of the decomposing spheres up to moves).

Formalized here are the exact algebraic uniqueness, additive-invariant, and unit-summand facts:
(1) exact Milnor-type uniqueness of prime decompositions in N (modeling connected sum of closed
    orientable 3-manifolds): every n >= 1 admits a multiset factorization into primes whose product
    is n, and any two prime multisets with the same product are equal (same length k = l and same
    prime factors up to permutation!);
(2) exact free-monoid connected-sum additivity of first Betti number b_1 and Euler characteristic
    chi = 0: for closed orientable 3-manifolds with b_1(P_1 # ... # P_k) = sum b_1(P_i),
    the total b_1 is invariant under any permutation of the prime factors, and
    chi(P_1 # ... # P_k) = 0 for all k >= 1 (induction using chi(N_1 # N_2) = chi(N_1) + chi(N_2));
(3) exact uniqueness up to permutation of finite multisets: if two lists P, Q of prime summands
    are permutations of each other, then P.length = Q.length and every additive invariant
    (sum_i f(P_i)) and multiplicative invariant (prod_i g(P_i)) agrees on P and Q;
(4) exact S^3 identity law for connected sum (b_1(S^3) = 0, |pi_1(S^3)| = 1): deleting or
    inserting trivial S^3 summands leaves b_1, chi, and |pi_1| unchanged.

Not formalized: topological 3-manifold prime decomposition theorems (Kneser, Milnor) or
sphere-complex move connectivity theorems.

Credit: @yhay81
-/

universe u

theorem main : (∀ (n : ℕ), 1 ≤ n → ∃ P : Multiset ℕ, (∀ p ∈ P, Nat.Prime p) ∧ P.prod = n ∧ ∀ Q : Multiset ℕ, (∀ q ∈ Q, Nat.Prime q) → Q.prod = n → Q = P) ∧ (∀ (α : Type u) (P Q : List α), P.Perm Q → P.length = Q.length ∧ (∀ f : α → ℕ, (P.map f).sum = (Q.map f).sum) ∧ (∀ g : α → ℕ, (P.map g).prod = (Q.map g).prod)) ∧ (∀ (k : ℕ) (χ : Fin k → ℤ), (∀ i, χ i = 0) → ∑ i : Fin k, χ i = 0) ∧ (∀ (b : List ℕ), ((0 :: b).sum = b.sum) ∧ ((1 :: b).prod = b.prod)) := by sorry

end OMA.S_mo_298151
