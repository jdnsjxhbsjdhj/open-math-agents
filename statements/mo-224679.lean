import Mathlib

/-!
# Witt Vector Frobenius, Verschiebung, Projection Formula, and Teichmüller Lifts

Source: https://mathoverflow.net/questions/224679 (question body contrasting
`p`-typical Witt vectors with Frobenius and Verschiebung operations against
Teichmüller expansions `∑ [a_q] p^q` with rational exponents).

For any prime `p : ℕ` (`[Fact p.Prime]`) and commutative ring `R`, this
statement formalizes the core structural identities on `WittVector p R`:
1. **`F ∘ V = p`:** `WittVector.frobenius (WittVector.verschiebung x) = x * p`.
2. **Projection formula:** `WittVector.verschiebung (x * WittVector.frobenius y) = WittVector.verschiebung x * y`.
3. **Ghost components of `F`, `V`, and Teichmüller lifts:** for all `n : ℕ`,
   `x : WittVector p R`, and `r : R`,
   `WittVector.ghostComponent n (WittVector.frobenius x) = WittVector.ghostComponent (n + 1) x`,
   `WittVector.ghostComponent 0 (WittVector.verschiebung x) = 0`,
   `WittVector.ghostComponent (n + 1) (WittVector.verschiebung x) = (p : R) * WittVector.ghostComponent n x`,
   and `WittVector.ghostComponent n (WittVector.teichmuller p r) = r ^ (p ^ n)`.
4. **Teichmüller multiples of `p^k`:** for all `k n : ℕ` and `r : R`,
   `WittVector.ghostComponent n (WittVector.teichmuller p r * (p : WittVector p R) ^ k) = r ^ (p ^ n) * (p : R) ^ k`.

What is not formalized: universal (big) Witt vectors, Malcev–Neumann series
with rational `p`-exponents (Poonen's spherical completion `Ω`), or
non-existence of `F`/`V` on `Ω`.

Credit: @yhay81
-/

namespace OMA.S_mo_224679

theorem main : ∀ (p : ℕ) [Fact (Nat.Prime p)] (R : Type) [CommRing R], (∀ x : WittVector p R, WittVector.frobenius (WittVector.verschiebung x) = x * p) ∧ (∀ x y : WittVector p R, WittVector.verschiebung (x * WittVector.frobenius y) = WittVector.verschiebung x * y) ∧ (∀ (n : ℕ) (x : WittVector p R), WittVector.ghostComponent n (WittVector.frobenius x) = WittVector.ghostComponent (n + 1) x) ∧ (∀ x : WittVector p R, WittVector.ghostComponent 0 (WittVector.verschiebung x) = 0) ∧ (∀ (n : ℕ) (x : WittVector p R), WittVector.ghostComponent (n + 1) (WittVector.verschiebung x) = (p : R) * WittVector.ghostComponent n x) ∧ (∀ (n : ℕ) (r : R), WittVector.ghostComponent n (WittVector.teichmuller p r) = r ^ (p ^ n)) ∧ (∀ (k n : ℕ) (r : R), WittVector.ghostComponent n (WittVector.teichmuller p r * (p : WittVector p R) ^ k) = r ^ (p ^ n) * (p : R) ^ k) := by sorry

end OMA.S_mo_224679
