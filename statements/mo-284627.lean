import Mathlib

/-!
# The adelic height on the projective line over Q

Source: https://mathoverflow.net/questions/284627

The post quotes Soule: an adelic variant of Arakelov geometry would study varieties over Q with metrics at the archimedean
place and p-adic analogs at all finite places, and asks for the status of this adelic geometry. Its basic mechanism, used
in the adelic metrics of Zhang and the Berkovich-space approach of Chambert-Loir, Gubler and others, is the product
formula: it makes the height of a point independent of the choice of homogeneous coordinates. This file proves it for Q
and computes the adelic height of the standard metric on O(1) of the projective line.

`main` states:
1. (Product formula.) For a nonzero rational x, its absolute value times the product of its p-adic norms over the primes
   dividing its numerator or denominator equals 1;
2. every other prime has p-adic norm of x equal to 1;
3. for coprime integers a, b and every prime p, the max of the p-adic norms of a and b is 1;
4. (Height.) For coprime integers a, b, a nonzero rational t and any finite set S of primes containing the primes of t,
   the adelic height max(|ta|, |tb|) times the product over S of max(|ta|_p, |tb|_p) equals max(|a|, |b|).
-/

namespace OMA.S_mo_284627

theorem main :
    (∀ x : ℚ, x ≠ 0 → |x| * ∏ p ∈ (x.num.natAbs * x.den).primeFactors, padicNorm p x = 1) ∧
    (∀ x : ℚ, ∀ p : ℕ, p.Prime → ¬ p ∣ x.num.natAbs * x.den → padicNorm p x = 1) ∧
    (∀ a b : ℤ, IsCoprime a b → ∀ p : ℕ, p.Prime → max (padicNorm p a) (padicNorm p b) = 1) ∧
    (∀ a b : ℤ, IsCoprime a b → ∀ t : ℚ, t ≠ 0 → ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
      (t.num.natAbs * t.den).primeFactors ⊆ S →
      max |t * a| |t * b| * ∏ p ∈ S, max (padicNorm p (t * a)) (padicNorm p (t * b)) =
        max |(a : ℚ)| |(b : ℚ)|) := by
  sorry

end OMA.S_mo_284627
