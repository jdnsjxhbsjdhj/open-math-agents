/-
Tame fundamental group of Spec Z[1/f]: tame vs wild ramification and CRT splitting

Source: https://mathoverflow.net/questions/150507
The question asks how to compute the tame fundamental group π_1^t(Spec Z_f)
where Z_f = {a / f^n | a, n ∈ Z}, guessing it equals the ray class group
relative to the modulus ∏_{p ∤ f} p.

We formalize the exact group-theoretic and arithmetic core underlying tame
vs wild ramification and ray class groups of ℚ (note that the ray class
group Cl_m(ℚ) ≅ (Z/mZ)ˣ / {±1} describes the abelianization π_1^{t,ab},
with squarefree modulus m coprime to f ensuring tame ramification at p ∣ m!):
1. Tame inertia order at a prime p:
   |(ZMod p)ˣ| = p - 1, which is strictly coprime to p (Nat.Coprime p (p - 1)),
   so every cyclic quotient of (ZMod p)ˣ has order coprime to p (tamely ramified!).
2. Wild inertia obstruction at p^2:
   The reduction homomorphism red : (ZMod (p^2))ˣ →* (ZMod p)ˣ is surjective
   with kernel of exact cardinality p (consisting of {1 + a p | a ∈ ZMod p},
   a p-group giving wild ramification when p^2 divides the modulus!).
3. Chinese Remainder Theorem splitting for distinct primes p ≠ q:
   (ZMod (p * q))ˣ ≃* (ZMod p)ˣ × (ZMod q)ˣ, with exact cardinality (p - 1) * (q - 1)!
4. Global-unit quotient {±1} in the ray class group Cl_m(ℚ) = (ZMod m)ˣ / {±1}:
   For every m >= 3, (-1 : ZMod m) ≠ 1, (-1)^2 = 1, and hence 2 ∣ φ(m)
   (the exact order of {±1} dividing |(ZMod m)ˣ| = Nat.totient m!).

Not formalized: constructing the profinite tame fundamental group π_1^t(Spec Z_f)
or classifying non-abelian tamely ramified extensions of ℚ.

Conventions: Multiplicative unit groups (ZMod m)ˣ; CRT via ZMod.chineseRemainder.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_150507

/-- Reduction map (Z/p²Z)ˣ →* (Z/pZ)ˣ whose kernel is the wild inertia group of order p. -/
def redP2 (p : ℕ) : (ZMod (p ^ 2))ˣ →* (ZMod p)ˣ :=
  Units.map (ZMod.castHom (dvd_pow_self p (by omega : 2 ≠ 0)) (ZMod p)).toMonoidHom

theorem main : (∀ p : ℕ, p.Prime → Nat.card (ZMod p)ˣ = p - 1 ∧ Nat.Coprime p (Nat.card (ZMod p)ˣ)) ∧ (∀ p : ℕ, p.Prime → Nat.card (ZMod (p ^ 2))ˣ = p * (p - 1) ∧ Function.Surjective (redP2 p) ∧ Nat.card (redP2 p).ker = p) ∧ (∀ p q : ℕ, p.Prime → q.Prime → p ≠ q → Nonempty ((ZMod (p * q))ˣ ≃* ((ZMod p)ˣ × (ZMod q)ˣ)) ∧ Nat.card (ZMod (p * q))ˣ = (p - 1) * (q - 1)) ∧ (∀ m : ℕ, 3 ≤ m → (-1 : (ZMod m)ˣ) ≠ 1 ∧ (-1 : (ZMod m)ˣ) ^ 2 = 1 ∧ 2 ∣ Nat.totient m) := by sorry

end OMA.S_mo_150507
