import Mathlib

/- Elliptic Bernoulli numbers for the short Weierstrass curve y^2 = x^3 + A*x + B
over Q, defined via t / exp_E(t) = sum_k b_k^E * t^k / k!.
Working with explicit polynomials over Q (truncating modulo t^10 / t^11),
proves: (1) w(t) = t^3 + A*t^7 + B*t^9 satisfies the formal group curve equation
w = t^3 + A*t*w^2 + B*w^3 modulo t^11, (2) omega(t) = 1 + 2*A*t^4 + 3*B*t^6 + 6*A^2*t^8
satisfies omega(t) * (1 - 2*A*t*w(t) - 3*B*w(t)^2) = 1 modulo t^10,
(3) log_E(t) has derivative omega(t) and exp_E(t) is its compositional inverse
modulo t^11, (4) B(t) * (exp_E(t) / t) = 1 modulo t^10 where
B(t) = 1 + (2*A/5)*t^4 + (3*B/7)*t^6 + (2*A^2/75)*t^8, giving the exact
elliptic Bernoulli numbers b_0^E = 1, b_4^E = 48*A/5, b_6^E = 2160*B/7,
b_8^E = 5376*A^2/5 and vanishing of all odd b_k^E for k <= 7, and
(5) for any integer A and prime p > 5, p divides the numerator of b_4^E iff p | A.
Scope note: formalizes the exact universal truncated series (up to degree 9) and
prime-divisibility characterization at k = 4; does not characterize E-irregular
primes in terms of Selmer or class groups. -/
namespace OMA.S_mo_342274

open Polynomial

noncomputable def wPoly (A B : ℚ) : Polynomial ℚ :=
  C 1 * X ^ 3 + C A * X ^ 7 + C B * X ^ 9

noncomputable def omegaPoly (A B : ℚ) : Polynomial ℚ :=
  C 1 + C (2 * A) * X ^ 4 + C (3 * B) * X ^ 6 + C (6 * A ^ 2) * X ^ 8

noncomputable def logEPoly (A B : ℚ) : Polynomial ℚ :=
  X + C (2 * A / 5) * X ^ 5 + C (3 * B / 7) * X ^ 7 + C (2 * A ^ 2 / 3) * X ^ 9

noncomputable def expEPoly (A B : ℚ) : Polynomial ℚ :=
  X - C (2 * A / 5) * X ^ 5 - C (3 * B / 7) * X ^ 7 + C (2 * A ^ 2 / 15) * X ^ 9

noncomputable def bernEPoly (A B : ℚ) : Polynomial ℚ :=
  C 1 + C (2 * A / 5) * X ^ 4 + C (3 * B / 7) * X ^ 6 + C (2 * A ^ 2 / 75) * X ^ 8

theorem main : ∀ (A B : ℚ),
    (X ^ 11 ∣ (wPoly A B - (X ^ 3 + C A * X * (wPoly A B) ^ 2 + C B * (wPoly A B) ^ 3))) ∧
    (X ^ 10 ∣ (omegaPoly A B * (1 - C (2 * A) * X * wPoly A B - C (3 * B) * (wPoly A B) ^ 2) - 1)) ∧
    derivative (logEPoly A B) = omegaPoly A B ∧
    (X ^ 11 ∣ ((logEPoly A B).comp (expEPoly A B) - X)) ∧
    (X ^ 10 ∣ (bernEPoly A B * (expEPoly A B) - X)) ∧
    (bernEPoly A B).coeff 0 * (Nat.factorial 0 : ℚ) = 1 ∧
    (bernEPoly A B).coeff 4 * (Nat.factorial 4 : ℚ) = 48 * A / 5 ∧
    (bernEPoly A B).coeff 6 * (Nat.factorial 6 : ℚ) = 2160 * B / 7 ∧
    (bernEPoly A B).coeff 8 * (Nat.factorial 8 : ℚ) = 5376 * A ^ 2 / 5 ∧
    (∀ k : ℕ, k % 2 = 1 → (bernEPoly A B).coeff k = 0) ∧
    (∀ (a : ℤ) (p : ℕ), Nat.Prime p → 5 < p →
      ((p : ℤ) ∣ (48 * (a : ℚ) / 5).num ↔ (p : ℤ) ∣ a)) := by
  sorry

end OMA.S_mo_342274
