/-
Algebraic construction of the Hilbert-Chow morphism via characteristic polynomial / norm

Source: https://mathoverflow.net/questions/173280
The question asks for the scheme-theoretic construction of the Hilbert-Chow
morphism Hilb^n(X) -> Sym^n(X) (comments cite Neeman and Rydh's thesis on
Hilbert/Chow schemes and divided powers).

We formalize the exact determinant / characteristic-polynomial construction
of the Hilbert-Chow morphism (Iversen / Mumford / Fogarty / Rydh) sending a
length-n finite flat quotient algebra B over a base ring R (modeling a family
in Hilb^n) to the multiplicative norm / characteristic polynomial of left
multiplication by any coordinate function b in B:
1. Multiplicative norm hcNorm R B b = LinearMap.det (Algebra.lmul R B b):
   - hcNorm R B 1 = 1 and hcNorm R B (a * b) = hcNorm R B a * hcNorm R B b
     (determinant norm is a MonoidHom B ->* R);
   - for any r : R, hcNorm R B (algebraMap R B r) = r ^ Module.finrank R B
     (multiplicity n along the base / small diagonal).
2. Reduced n-point scheme B = (Fin n -> K) over a field K:
   for any coordinate tuple f : Fin n -> K,
   - (Algebra.lmul K (Fin n -> K) f).charpoly = prod_{i : Fin n} (X - C (f i))
     (recovering the exact unordered n-tuple in Sym^n(A^1)!);
   - hcNorm K (Fin n -> K) f = prod_{i : Fin n} f i.
3. Punctual fat point B = K[X] / (X^n) over a field K (for n >= 1):
   let xbar be the image of X in K[X] / (X^n). Then:
   - Module.finrank K (K[X] / (X^n)) = n (colength n);
   - (Algebra.lmul K (K[X] / (X^n)) xbar).charpoly = X ^ n
     (so the Hilbert-Chow morphism sends the fat point V(X^n) to the cycle n*[0]
     in Sym^n(A^1), matching the reduced-to-fat specialization!).
4. Universal Hilbert-Chow isomorphism on A^1: for any monic polynomial
   f : Polynomial K of degree n >= 1, setting B = AdjoinRoot f,
   - Module.finrank K B = n;
   - (Algebra.lmul K B (AdjoinRoot.root f)).charpoly = f
     (so sending f ↦ B ↦ charpoly(x) is the exact inverse on Hilb^n(A^1) = Sym^n(A^1)!).

Not formalized: scheme-theoretic gluing over arbitrary smooth surfaces via
divided-power symmetric algebras.

Conventions: Explicit universes u, v; LinearMap.det and LinearMap.charpoly.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_173280

universe u v

/-- Hilbert-Chow norm map b ↦ det(lmul b) on a finite free R-algebra B. -/
noncomputable def hcNorm (R : Type u) [CommRing R] (B : Type v) [CommRing B] [Algebra R B]
    (b : B) : R :=
  LinearMap.det (Algebra.lmul R B b)

/-- The punctual fat-point algebra K[X] / (X^n). -/
abbrev FatAlg (K : Type u) [Field K] (n : ℕ) : Type u :=
  AdjoinRoot ((Polynomial.X : Polynomial K) ^ n)

theorem main : (∀ (R : Type u) [CommRing R] (B : Type v) [CommRing B] [Algebra R B], hcNorm R B 1 = 1 ∧ (∀ a b : B, hcNorm R B (a * b) = hcNorm R B a * hcNorm R B b) ∧ (∀ (r : R) [StrongRankCondition R] [Module.Free R B] [Module.Finite R B], hcNorm R B (algebraMap R B r) = r ^ Module.finrank R B)) ∧ (∀ (K : Type u) [Field K] (n : ℕ) (f : Fin n → K), (Algebra.lmul K (Fin n → K) f).charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (f i)) ∧ hcNorm K (Fin n → K) f = ∏ i : Fin n, f i) ∧ (∀ (K : Type u) [Field K] (n : ℕ), 1 ≤ n → letI : Module.Finite K (FatAlg K n) := (AdjoinRoot.powerBasis' (Polynomial.monic_X_pow n)).finite; Module.finrank K (FatAlg K n) = n ∧ (Algebra.lmul K (FatAlg K n) (AdjoinRoot.root ((Polynomial.X : Polynomial K) ^ n))).charpoly = Polynomial.X ^ n) ∧ (∀ (K : Type u) [Field K] (f : Polynomial K) (hf : f.Monic), 1 ≤ f.natDegree → letI : Module.Finite K (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).finite; Module.finrank K (AdjoinRoot f) = f.natDegree ∧ (Algebra.lmul K (AdjoinRoot f) (AdjoinRoot.root f)).charpoly = f) := by sorry

end OMA.S_mo_173280
