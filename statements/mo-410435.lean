import Mathlib

/-!
MO-410435: Torsion in homology of Chow variety.
Formalizes the algebraic theory of the torsion-prime set S_n of a sequence of
abelian groups (modelling H^{BM}_n(C_{r,d}(X); Z) indexed by degree d):
1. Cauchy characterization: for a finite abelian group A, a prime p appears as
   torsion in A iff p divides |A|.
2. Product (Kunneth-type) rule: torsionPrimes(A x B) = torsionPrimes(A) union torsionPrimes(B).
3. Monotonicity under injective group homomorphisms.
4. Contrast on S_n (primes occurring as torsion for infinitely many d):
   - There exists a sequence of finite abelian groups (ZMod d!) whose S_n is
     the set of ALL primes.
   - For any constant finite group ZMod m (m >= 1), S_n equals the finite set of
     prime divisors of m.
-/

namespace OMA.S_mo_410435

/-- Primes p for which an abelian group A has a nonzero p-torsion element. -/
def torsionPrimes (A : Type*) [AddCommGroup A] : Set ℕ :=
  {p : ℕ | Nat.Prime p ∧ ∃ x : A, x ≠ 0 ∧ p • x = 0}

/-- Primes p appearing as torsion in T d for infinitely many indices d : ℕ. -/
def infTorsionPrimes (T : ℕ → Type*) [∀ d, AddCommGroup (T d)] : Set ℕ :=
  {p : ℕ | Nat.Prime p ∧ Set.Infinite {d : ℕ | ∃ x : T d, x ≠ 0 ∧ p • x = 0}}

theorem main :
    (∀ (A : Type) [AddCommGroup A] [Fintype A] (p : ℕ),
      p ∈ torsionPrimes A ↔ Nat.Prime p ∧ p ∣ Fintype.card A) ∧
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B],
      torsionPrimes (A × B) = torsionPrimes A ∪ torsionPrimes B) ∧
    (∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] (f : A →+ B),
      Function.Injective f → torsionPrimes A ⊆ torsionPrimes B) ∧
    (infTorsionPrimes (fun d => ZMod (Nat.factorial d)) = {p : ℕ | Nat.Prime p}) ∧
    (∀ (m : ℕ), 0 < m →
      infTorsionPrimes (fun _ => ZMod m) = {p : ℕ | Nat.Prime p ∧ p ∣ m}) := by
  sorry

end OMA.S_mo_410435
