/-
The quotient stack [A^n / S_n] has coarse moduli space A^n

Source: https://mathoverflow.net/questions/385254
The question asks for Deligne-Mumford stacks whose coarse moduli space is A^n.
A comment points to the quotient stack [A^n / S_n].

We formalize the exact geometric coarse-moduli theorem for [A^n / S_n] over
any algebraically closed field K (and the stabilizer dichotomy over Q):
1. Action of Equiv.Perm (Fin n) on A^n(K) = (Fin n -> K) by permuting
   coordinates: permAct σ x i = x (σ⁻¹ i).
2. Coarse moduli map elemSymMap x : Fin n -> K, sending x to the signed
   coefficients k ↦ (∏ i, (X - C (x i))).coeff k (which determine and are
   determined by the elementary symmetric polynomials e_1, ..., e_n).
3. Exact bijection between S_n-orbits and A^n(K):
   - S_n-invariance: elemSymMap (permAct σ x) = elemSymMap x;
   - Orbit separation (over ANY field K):
     elemSymMap x = elemSymMap y <-> ∃ σ : Equiv.Perm (Fin n), permAct σ x = y;
   - Surjectivity (over ANY algebraically closed field K):
     Function.Surjective (elemSymMap (K := K) (n := n));
   - Universal property: for any type Y and any S_n-invariant function
     F : (Fin n -> K) -> Y, there exists a UNIQUE G : (Fin n -> K) -> Y
     such that G ∘ elemSymMap = F.
4. Genuine stackiness vs generic trivial stabilizer (over Q, for n >= 2):
   - the origin 0 in A^n(Q) has full stabilizer Equiv.Perm (Fin n) of
     cardinality n! >= 2 (non-scheme stacky point);
   - the tuple x_i = (i : Q) has trivial stabilizer {1} (generic scheme locus).

Not formalized: scheme-theoretic ring isomorphism K[x_1,...,x_n]^{S_n} = K[e_1,...,e_n]
and the étale atlas [A^n / S_n] -> A^n as an algebraic stack morphism.

Conventions: Explicit universes u, v; Equiv.Perm (Fin n) acts on Fin n -> K.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_385254

universe u v

/-- Left action of S_n on A^n(K) by permuting coordinates. -/
def permAct {K : Type u} {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → K) : Fin n → K :=
  fun i => x (σ⁻¹ i)

/-- Monic polynomial ∏_i (X - x_i) whose coefficients are signed elementary symmetric polynomials. -/
noncomputable def charPolyTuple {K : Type u} [Field K] {n : ℕ} (x : Fin n → K) : Polynomial K :=
  ∏ i : Fin n, (Polynomial.X - Polynomial.C (x i))

/-- Coarse moduli morphism A^n(K) -> A^n(K) given by coefficients 0, ..., n-1 of ∏_i (X - x_i). -/
noncomputable def elemSymMap {K : Type u} [Field K] {n : ℕ} (x : Fin n → K) : Fin n → K :=
  fun k => (charPolyTuple x).coeff k.val

theorem main : (∀ (K : Type u) [Field K] (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : Fin n → K), elemSymMap (permAct σ x) = elemSymMap x) ∧ (∀ (K : Type u) [Field K] (n : ℕ) (x y : Fin n → K), elemSymMap x = elemSymMap y ↔ ∃ σ : Equiv.Perm (Fin n), permAct σ x = y) ∧ (∀ (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ), Function.Surjective (elemSymMap (K := K) (n := n))) ∧ (∀ (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ) (Y : Type v) (F : (Fin n → K) → Y), (∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → K), F (permAct σ x) = F x) → ∃! G : (Fin n → K) → Y, G ∘ elemSymMap = F) ∧ (∀ n : ℕ, 2 ≤ n → (∀ σ : Equiv.Perm (Fin n), permAct σ (0 : Fin n → ℚ) = 0) ∧ 2 ≤ Fintype.card (Equiv.Perm (Fin n)) ∧ (∀ σ : Equiv.Perm (Fin n), permAct σ (fun i : Fin n => (i.val : ℚ)) = (fun i : Fin n => (i.val : ℚ)) → σ = 1)) := by sorry

end OMA.S_mo_385254
