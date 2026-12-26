import Mathlib

/-!
# Shioda supersingularity density 1 - 2^(-nu_2(q - 1)) for Fermat surfaces

Source: https://mathoverflow.net/questions/383089
Credit: @Kay0k1

For a Fermat surface x_0^q + x_1^q + x_2^q + x_3^q = 0 of odd prime degree q, Shioda's
criterion says the reduction mod p (p != q) is unirational over F_p^bar iff there exists
r >= 1 with p^r = -1 mod q. We formalize the exact multiplicative-group theorem underlying
the density formula 1 - 2^(-nu_2(q - 1)) quoted in the post:
1. For any odd prime q and any unit a in (ZMod q)ˣ,
     (∃ r : ℕ, a ^ r = -1) ↔ Even (orderOf a).
2. In any finite cyclic group G, the exact number of elements of odd order is
   |G| / 2^(nu_2 |G|), where nu_2 |G| = padicValNat 2 |G|.
3. For every odd prime q, the number of units a in (ZMod q)ˣ satisfying ∃ r, a ^ r = -1 is
   exactly (q - 1) - (q - 1) / 2^(padicValNat 2 (q - 1)), so the exact rational proportion is
   1 - (2 : ℚ)⁻¹ ^ (padicValNat 2 (q - 1)).
4. Density approaches 1 along primes with high 2-adic valuation of q - 1: for every ε > 0,
   there exists m >= 1 such that every odd prime q with 2^m ∣ q - 1 has proportion > 1 - ε.

Scope: proves the exact algebraic criterion and exact unit-group proportion 1 - 2^(-nu_2(q-1))
for every odd prime q, plus the asymptotic approach to 1 when nu_2(q-1) grows. Does not
formalize Shioda's geometric theorem identifying unirationality of Fermat surfaces over F_p^bar
with the existence of r such that p^r = -1 mod q, nor Dirichlet's theorem on primes in
arithmetic progressions converting the unit-group proportion into a natural/Dirichlet density.
-/

namespace OMA.S_mo_383089

open scoped Classical

theorem main :
    -- (1) Shioda congruence criterion in (ZMod q)ˣ for odd prime q
    (∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 →
      ∀ (a : (ZMod q)ˣ), (∃ r : ℕ, a ^ r = -1) ↔ Even (orderOf a)) ∧
    -- (2) Exact count of units satisfying ∃ r, a ^ r = -1
    (∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 →
      (Finset.univ.filter (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)).card =
        (q - 1) - (q - 1) / 2 ^ padicValNat 2 (q - 1)) ∧
    -- (3) Exact proportion formula 1 - 2^(-nu_2(q - 1))
    (∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 →
      ((Finset.univ.filter (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)).card : ℚ) / (q - 1 : ℚ) =
        1 - (2 : ℚ)⁻¹ ^ padicValNat 2 (q - 1)) ∧
    -- (4) Density arbitrarily close to 1 when nu_2(q - 1) is large
    (∀ ε : ℚ, 0 < ε →
      ∃ m : ℕ, 1 ≤ m ∧ ∀ (q : ℕ) [Fact (Nat.Prime q)], q ≠ 2 → 2 ^ m ∣ (q - 1) →
        1 - ε < ((Finset.univ.filter (fun a : (ZMod q)ˣ => ∃ r : ℕ, a ^ r = -1)).card : ℚ) /
          (q - 1 : ℚ)) := by
  sorry

end OMA.S_mo_383089
