import Mathlib

/-!
# Thue equations F(x, y) = h with h dividing the discriminant: Eisenstein forms

Source: https://mathoverflow.net/questions/289460

The post asks about the Thue equation F(x, y) = h for a binary form F of degree n ≥ 3 with integer
coefficients and nonzero discriminant, in the special situation where h divides the discriminant
of F, and asks what is known beyond one case treated by Bennett and Dahmen.

`main` does not survey the literature. It proves a family of results in exactly this situation,
for forms that are Eisenstein at a prime p (leading coefficient prime to p, all other coefficients
divisible by p, last coefficient not divisible by p ^ 2):
* cubic case: p ^ 2 divides the discriminant, and the Thue equation F(x, y) = h has no integer
  solution whenever h is divisible by p ^ 2 but not by p ^ 3. In particular the two divisors
  h = p ^ 2 and h = - p ^ 2 of the discriminant are never represented;
* any degree n ≥ 2: the exact power of p dividing a value F(x, y) has exponent congruent to
  0 or 1 modulo n, so F(x, y) = h is insoluble as soon as the exponent of p in h is not of
  this shape;
* a worked example: for the irreducible cubic x ^ 3 - 3 x y ^ 2 + y ^ 3 of discriminant 81 (it is
  Eisenstein at 3 after the substitution y = z - x), the equation F(x, y) = h with h a divisor
  of 81 is soluble exactly when h is neither 9 nor -9.

Conventions. `cubicForm a b c d x y` is a x ^ 3 + b x ^ 2 y + c x y ^ 2 + d y ^ 3, and its
discriminant is Mathlib's `Cubic.discr` of the cubic with the same coefficients, which is
b ^ 2 c ^ 2 - 4 a c ^ 3 - 4 b ^ 3 d - 27 a ^ 2 d ^ 2 + 18 a b c d. `form n a x y` is the binary
form of degree n with coefficients a 0, ..., a n, namely the sum of a i x ^ (n - i) y ^ i.
-/

namespace OMA.S_mo_289460

/-- The binary cubic form with coefficients `a, b, c, d`. -/
def cubicForm (a b c d x y : ℤ) : ℤ :=
  a * x ^ 3 + b * x ^ 2 * y + c * x * y ^ 2 + d * y ^ 3

/-- The binary form of degree `n` with coefficients `a 0, ..., a n`. -/
def form (n : ℕ) (a : ℕ → ℤ) (x y : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), a i * x ^ (n - i) * y ^ i

theorem main :
    (∀ p a b c d : ℤ, Prime p → ¬ p ∣ a → p ∣ b → p ∣ c → p ∣ d → ¬ p ^ 2 ∣ d →
      p ^ 2 ∣ (Cubic.mk a b c d).discr ∧
      (∀ h x y : ℤ, cubicForm a b c d x y = h → p ^ 2 ∣ h → p ^ 3 ∣ h) ∧
      (∀ x y : ℤ, cubicForm a b c d x y ≠ p ^ 2 ∧ cubicForm a b c d x y ≠ -p ^ 2)) ∧
    (∀ (n : ℕ) (p : ℤ) (a : ℕ → ℤ), 2 ≤ n → Prime p → ¬ p ∣ a 0 →
      (∀ i, 1 ≤ i → i ≤ n → p ∣ a i) → ¬ p ^ 2 ∣ a n →
      ∀ (j : ℕ) (x y : ℤ), p ^ j ∣ form n a x y → ¬ p ^ (j + 1) ∣ form n a x y →
        j % n = 0 ∨ j % n = 1) ∧
    ((Cubic.mk (1 : ℤ) 0 (-3) 1).discr = 81 ∧
      ∀ h : ℤ, h ∣ 81 → ((∃ x y : ℤ, cubicForm 1 0 (-3) 1 x y = h) ↔ (h ≠ 9 ∧ h ≠ -9))) := by
  sorry

end OMA.S_mo_289460
