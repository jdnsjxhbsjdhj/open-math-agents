import Mathlib

/-!
# Periodicity of the mod l K-groups of a finite field

Source: https://mathoverflow.net/questions/402431
Credit: @Kay0k1

Explicit example where the periodicity is visible: by Quillen, K_(2i-1)(F_q) is cyclic of order
q^i - 1 and K_(2i)(F_q) = 0 for i > 0, so K_(2i-1)(F_q, Z/l) and K_(2i)(F_q, Z/l) are cyclic
of order gcd(l, q^i - 1). Proved, for l > 1 prime to q:
(1) gcd(l, q^(i + phi(l)) - 1) = gcd(l, q^i - 1) for all i, so the mod l groups repeat with
the even period 2 phi(l) in K-theoretic degree, from degree 1 on;
(2) l divides q^i - 1 iff the multiplicative order of q modulo l divides i, so (for prime l)
the groups are nonzero exactly in degrees 2i - 1 and 2i with i a multiple of that order,
which is the exact period.
Scope and caveat (partial fit): the arithmetic of the orders is formalized, with the Quillen
computation of K_*(F_q) taken as input; K-theory, etale K-theory, Bott inversion and the
general statement for smooth varieties are not formalized.
-/

namespace OMA.S_mo_402431

theorem main :
    ∀ (l q : ℕ), 1 < l → 0 < q → Nat.Coprime q l →
      ((∀ i : ℕ, Nat.gcd l (q ^ (i + Nat.totient l) - 1) = Nat.gcd l (q ^ i - 1)) ∧
        (∀ i : ℕ, l ∣ q ^ i - 1 ↔ orderOf (q : ZMod l) ∣ i)) := by
  sorry

end OMA.S_mo_402431
