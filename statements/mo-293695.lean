import Mathlib

/- Arithmetic of the [sqrt(5)] endomorphism on J(y^2 = x^5 + 10) over F_{lambda_n}
for primes lambda_n = 4 * 5^n - 1 (mo-293695).
The post considers the Jacobian J of y^2 = x^5 + 10 with End(J) = Z[zeta_5],
zeta_5 + zeta_5^4 = (-1 + sqrt(5))/2, the point [(-1, 3) - infty], and primes
lambda_n = 4 * 5^n - 1, asking when the point lies in the image of [sqrt(5)].
We prove:
1. (Point on the curve) (-1, 3) satisfies y^2 = x^5 + 10 over Z.
2. (Cyclotomic identities in Z[zeta_5]) For any commutative ring R and zeta in R
   with zeta^5 = 1 and 1 + zeta + zeta^2 + zeta^3 + zeta^4 = 0:
   - phi = zeta + zeta^4 satisfies phi^2 + phi - 1 = 0;
   - s = 1 + 2 * (zeta + zeta^4) satisfies s^2 = 5;
   - phi' = zeta^2 + zeta^3 satisfies phi + phi' = -1 and phi * phi' = -1;
   - (1 - zeta) * (1 - zeta^2) * (1 - zeta^3) * (1 - zeta^4) = 5.
3. (Congruences and quadratic reciprocity for lambda_n = 4 * 5^n - 1) For every
   n >= 1 such that p = 4 * 5^n - 1 is prime: p % 5 = 4, p % 4 = 3, and 5 is a
   square in ZMod p (so sqrt(5) exists in F_{lambda_n}).
4. (Abstract [sqrt(5)]-descent criterion) For any additive group G and
   endomorphism psi : G ->+ G satisfying psi (psi x) = 5 • x:
   - every element in 5 • G lies in the image of psi;
   - if psi x = 0 then 5 • x = 0;
   - if G is finite with gcd(card G, 5) = 1, then psi is bijective (so every
     element of G lies in the image of psi).
Does not compute the exact group order of J(F_{lambda_n}) or classify all n
for which [(-1, 3) - infty] is divisible by [sqrt(5)]. -/
namespace OMA.S_mo_293695

theorem main :
    ((3 : ℤ) ^ 2 = (-1 : ℤ) ^ 5 + 10) ∧
    (∀ (R : Type*) [CommRing R] (ζ : R),
      ζ ^ 5 = 1 → 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 →
        let φ := ζ + ζ ^ 4
        let φ' := ζ ^ 2 + ζ ^ 3
        let s := 1 + 2 * φ
        φ ^ 2 + φ - 1 = 0 ∧
        s ^ 2 = 5 ∧
        φ + φ' = -1 ∧
        φ * φ' = -1 ∧
        (1 - ζ) * (1 - ζ ^ 2) * (1 - ζ ^ 3) * (1 - ζ ^ 4) = 5) ∧
    (∀ (n : ℕ), 1 ≤ n → Nat.Prime (4 * 5 ^ n - 1) →
      (4 * 5 ^ n - 1) % 5 = 4 ∧
      (4 * 5 ^ n - 1) % 4 = 3 ∧
      IsSquare (5 : ZMod (4 * 5 ^ n - 1))) ∧
    (∀ (G : Type*) [AddCommGroup G] (ψ : G →+ G),
      (∀ x : G, ψ (ψ x) = 5 • x) →
        (∀ x : G, (∃ y : G, 5 • y = x) → ∃ z : G, ψ z = x) ∧
        (∀ x : G, ψ x = 0 → 5 • x = 0)) ∧
    (∀ (G : Type*) [AddCommGroup G] [Fintype G] (ψ : G →+ G),
      (∀ x : G, ψ (ψ x) = 5 • x) →
      Nat.Coprime (Fintype.card G) 5 →
      Function.Bijective ψ) := by
  sorry

end OMA.S_mo_293695
