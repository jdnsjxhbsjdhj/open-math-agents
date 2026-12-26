import Mathlib

/-!
Source: https://mathoverflow.net/questions/459269
Credit: @Kay0k1

Exact arithmetic and group-theoretic identities connecting the 3-dimensional
framed/string bordism group Omega_3^{fr} = Omega_3^{string} = Z/24Z with
topological modular forms (tmf) and the modular discriminant Delta.

Proved scope:
- (1) Bernoulli / J-homomorphism denominator in dimension 3:
  bernoulli 2 = 1/6, so bernoulli 2 / 4 = 1/24 (whose denominator is 24 = |Omega_3^{fr}|).
- (2) Modular Eisenstein and discriminant coefficients modulo 24:
  for E_4 = 1 + 240 q + ..., E_6 = 1 - 504 q + ..., we have 24 | 240, 24 | 504,
  and the leading q-coefficient of E_4^3 - E_6^2 is 3*240 - 2*(-504) = 1728 = 12^3 = 24*72,
  matching Delta = (E_4^3 - E_6^2) / 1728 = q * prod(1 - q^n)^24.
- (3) Congruence behind 24-torsion of pi_3(tmf) and Adams operations:
  for every integer n coprime to 6, 24 | (n^2 - 1) and 24 | (n^4 - 1).
- (4) Primary decomposition of pi_3(tmf) = Z/24Z:
  ZMod 24 is additively isomorphic to ZMod 8 x ZMod 3 (splitting into the
  2-primary and 3-primary localizations of tmf), and the element 12 (image of
  eta^3) has exact additive order 2 in ZMod 24 while 8 has exact additive order 3.

Caveat: The homotopy-theoretic construction of the spectrum tmf, its unit map
S -> tmf, and the geometric isomorphism Omega_3^{fr} = Omega_3^{string} = Z/24Z
are outside Mathlib; this statement formalizes the concrete derivable identities
and group splitting linking the number 24 across J_3, Delta, E_4, E_6, and Z/24Z.
-/

namespace OMA.S_mo_459269

theorem main :
  -- (1) Bernoulli J-homomorphism denominator in dimension 3
  (bernoulli 2 / 4 = (1 : ℚ) / 24 ∧ ((1 : ℚ) / 24).den = 24) ∧
  -- (2) Eisenstein E_4, E_6 congruences mod 24 and Delta normalization 1728
  ((24 : ℤ) ∣ 240 ∧ (24 : ℤ) ∣ 504 ∧
    3 * (240 : ℤ) - 2 * (-504) = 1728 ∧
    (1728 : ℤ) = 12 ^ 3 ∧ (1728 : ℤ) = 24 * 72) ∧
  -- (3) Adams operation divisibility: 24 | (n^2 - 1) and 24 | (n^4 - 1) for gcd(n, 6) = 1
  (∀ n : ℤ, Int.gcd n 6 = 1 → (24 : ℤ) ∣ (n ^ 2 - 1) ∧ (24 : ℤ) ∣ (n ^ 4 - 1)) ∧
  -- (4) Primary decomposition Z/24Z = Z/8Z x Z/3Z and orders of eta^3 = 12 and 8
  (Nonempty (ZMod 24 ≃+ ZMod 8 × ZMod 3) ∧
    addOrderOf (12 : ZMod 24) = 2 ∧
    addOrderOf (8 : ZMod 24) = 3) := by
  sorry

end OMA.S_mo_459269
