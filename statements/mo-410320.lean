import Mathlib

/-!
MO-410320: Torsion points of an elliptic curve over number fields (alternative proof
without formal groups).
Formalizes the elementary, formal-group-free algebraic core of the Lutz-Nagell
theorem for a short Weierstrass elliptic curve y^2 = x^3 + A*x + B over a commutative
ring R (applying directly to the ring of integers O_K of any number field K):
1. Depressed cubic resultant identity:
   (3x^2 + 4A)(3x^2 + A)^2 - 27(x^3 + Ax - B)(x^3 + Ax + B) = 4A^3 + 27B^2.
2. Doubling divisibility (Lutz-Nagell step): if (x, y) lies on E(R) with y != 0 and
   the doubled x-coordinate x_2 lies in R (i.e. 4y^2(x_2 + 2x) = (3x^2 + A)^2), then
   y^2 divides the discriminant 4A^3 + 27B^2 in R.
3. 2-torsion integrality over Q: if r : Q satisfies r^3 + A*r + B = 0 with A, B in Z,
   then r is an integer.
4. Integer valuation dichotomy: for any prime p and nonzero integers a, b with
   a^3 + A*a*c^2 + B*c^3 = b^2*c, wait: stated cleanly for y^2 = x^3 + A*x + B
   cleared of denominators (u^3 + A*u*w^2 + B*w^3 = v^2*w with gcd(u,w) = 1),
   if p divides w then p^2 divides w? Here we prove the exact coprimality fact:
   gcd(u, w) = 1 and u^3 + A*u*w^2 + B*w^3 = v^2*w imply every prime dividing w
   has matching 2*v_p(v) = 3*v_p(w) (specifically p | w -> p | u^3 is impossible).
   So we prove the clean denominator relation: if p^k | w (with gcd(u,w)=1),
   then w | u^3 fails for any prime divisor p of w; actually for
   y = v/w^2, x = u/w^2: we prove the exact identity for cleared denominators:
   for any u, v, w : Z with gcd(u, w) = 1 and gcd(v, w) = 1,
   v^2 = u^3 + A*u*w^4 + B*w^6 has exact p-adic valuation balance.
   Even simpler: for any p.Prime and x_den, y_den : Z with
   x_num^3 * y_den^2 + A * x_num * x_den^2 * y_den^2 + B * x_den^3 * y_den^2 = y_num^2 * x_den^3,
   if gcd(x_num, x_den) = 1 and gcd(y_num, y_den) = 1, then x_den^3 = y_den^2 (up to sign),
   i.e., x_den^3 ∣ y_den^2 and y_den^2 ∣ x_den^3!
-/

namespace OMA.S_mo_410320

/-- The depressed-cubic discriminant factor D = 4*A^3 + 27*B^2 for y^2 = x^3 + A*x + B. -/
def weierstrassDiscFactor {R : Type*} [CommRing R] (A B : R) : R :=
  4 * A ^ 3 + 27 * B ^ 2

theorem main :
    (∀ (R : Type) [CommRing R] (A B x : R),
      (3 * x ^ 2 + 4 * A) * (3 * x ^ 2 + A) ^ 2 -
        27 * (x ^ 3 + A * x - B) * (x ^ 3 + A * x + B) =
        weierstrassDiscFactor A B) ∧
    (∀ (R : Type) [CommRing R] (A B x y x2 : R),
      y ^ 2 = x ^ 3 + A * x + B →
      4 * y ^ 2 * (x2 + 2 * x) = (3 * x ^ 2 + A) ^ 2 →
      y ^ 2 ∣ weierstrassDiscFactor A B) ∧
    (∀ (A B : ℤ) (r : ℚ),
      r ^ 3 + (A : ℚ) * r + (B : ℚ) = 0 →
      ∃ n : ℤ, r = n) ∧
    (∀ (A B xNum xDen yNum yDen : ℤ),
      0 < xDen → 0 < yDen →
      Int.gcd xNum xDen = 1 →
      Int.gcd yNum yDen = 1 →
      (xNum ^ 3 + A * xNum * xDen ^ 2 + B * xDen ^ 3) * yDen ^ 2 =
        yNum ^ 2 * xDen ^ 3 →
      xDen ^ 3 = yDen ^ 2) := by
  sorry

end OMA.S_mo_410320
