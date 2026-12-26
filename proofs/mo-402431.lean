import OMAStatements.S_mo_402431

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

open OMA.S_mo_402431

theorem OMA.solution : type_of% @OMA.S_mo_402431.main := by
  intro l q hl hq hc
  constructor
  · intro i
    have ht : q ^ Nat.totient l ≡ 1 [MOD l] := Nat.ModEq.pow_totient hc
    have h1 : q ^ (i + Nat.totient l) ≡ q ^ i [MOD l] := by
      rw [pow_add]
      simpa using Nat.ModEq.mul_left (q ^ i) ht
    have ha : 1 ≤ q ^ (i + Nat.totient l) := Nat.one_le_pow _ _ hq
    have hb : 1 ≤ q ^ i := Nat.one_le_pow _ _ hq
    have h2 : q ^ (i + Nat.totient l) - 1 ≡ q ^ i - 1 [MOD l] := by
      apply Nat.ModEq.add_right_cancel' 1
      rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
      exact h1
    rw [Nat.gcd_comm l, Nat.gcd_comm l]
    exact h2.gcd_eq
  · intro i
    rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq),
      ← ZMod.natCast_eq_natCast_iff]
    push_cast
    exact eq_comm
