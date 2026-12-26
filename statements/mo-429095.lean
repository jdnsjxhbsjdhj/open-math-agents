import Mathlib

/-!
Source: https://mathoverflow.net/questions/429095
Credit: @Kay0k1

Exact relation between the narrow class number h^+ and ordinary class number h
of the maximal totally real cyclotomic subfield Q(ζ_p + ζ_p^{-1}) (p an odd prime),
which has n = (p - 1) / 2 real embeddings.
Given the exact sequence relating the narrow class group Cl+, the ordinary class
group Cl, and the cokernel of the totally real unit signature map
sgn : U → (Fin ((p - 1) / 2) → ZMod 2):
1. h^+ * |sgn(U)| = h * 2^((p - 1) / 2).
2. h^+ is odd if and only if h is odd AND sgn is surjective (units realize all
   2^((p - 1) / 2) sign patterns).
Scope: exact algebraic/group-theoretic index theorem from the narrow/ordinary
class group exact sequence for degree (p - 1) / 2, not a proof of the parity of
h^+ for specific large primes p.
-/

namespace OMA.S_mo_429095

theorem main :
  ∀ (p : ℕ) (_hp : Nat.Prime p) (_hodd : Odd p)
    {Cl ClPlus U : Type*} [CommGroup Cl] [CommGroup ClPlus] [CommGroup U]
    [Fintype Cl] [Fintype ClPlus]
    (π : ClPlus →* Cl) (_hπ : Function.Surjective π)
    (sgn : U →* (Fin ((p - 1) / 2) → Multiplicative (ZMod 2)))
    (_hker : Nonempty (π.ker ≃* ((Fin ((p - 1) / 2) → Multiplicative (ZMod 2)) ⧸ sgn.range))),
    Nat.card ClPlus * Nat.card sgn.range = Nat.card Cl * 2 ^ ((p - 1) / 2) ∧
    (Odd (Nat.card ClPlus) ↔ Odd (Nat.card Cl) ∧ Function.Surjective sgn) := by
  sorry

end OMA.S_mo_429095
