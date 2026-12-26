import Mathlib

/-!
# Small-Prime Orders (`GL₂(𝔽₃)`, `PSL₂(𝔽₃)` vs `PSL₂(𝔽₅)`) and `p`-Primary Torsion

Source: https://mathoverflow.net/questions/72236 (question body recalling
Wiles's use of the small prime `p = 3` and the `3`-`5` trick, and asking about
`p`-primary parts of Tate–Shafarevich groups).

This statement formalizes two exact group-theoretic facts underlying Wiles's
small-prime stepping stones:
1. **Finite linear group orders at `p = 3` vs `p = 5`:** for `q : ℕ`,
   `q * (q - 1) * (q ^ 2 - 1)` gives `|GL₂(𝔽₃)| = 48`, `|SL₂(𝔽₃)| = 24`,
   `|PGL₂(𝔽₃)| = 24`, `|PSL₂(𝔽₃)| = 12`, and `Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48`;
   in contrast `|PSL₂(𝔽₅)| = 5 * (5 ^ 2 - 1) / 2 = 60` (`= Nat.factorial 5 / 2`).
2. **`p`-primary torsion subgroups:** for any additive commutative group `A`
   and prime `p : ℕ`, the `p`-primary torsion `A[p^∞] := {a : A | ∃ k : ℕ, p ^ k • a = 0}`
   is an `AddSubgroup A`; and for distinct primes `p ≠ q`,
   `A[p^∞] ∩ A[q^∞] = {0}` (so distinct primary parts intersect trivially).

What is not formalized: Langlands–Tunnell modularity, Wiles's `3`-`5` trick,
finiteness of `Sha(E)[p^∞]`, or `p`-adic regulators.

Credit: @yhay81
-/

namespace OMA.S_mo_72236

theorem main : (Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 48 ∧ 3 * (3 ^ 2 - 1) = 24 ∧ 3 * (3 ^ 2 - 1) / 2 = 12 ∧ 5 * (5 ^ 2 - 1) / 2 = 60 ∧ Nat.factorial 4 = 24 ∧ Nat.factorial 5 / 2 = 60) ∧ (∀ (A : Type) [AddCommGroup A] (p : ℕ), let Ap : Set A := {a | ∃ k : ℕ, p ^ k • a = 0}; (0 : A) ∈ Ap ∧ (∀ a ∈ Ap, ∀ b ∈ Ap, a + b ∈ Ap) ∧ (∀ a ∈ Ap, -a ∈ Ap)) ∧ (∀ (A : Type) [AddCommGroup A] (p q : ℕ), Nat.Prime p → Nat.Prime q → p ≠ q → ∀ a : A, (∃ k : ℕ, p ^ k • a = 0) → (∃ m : ℕ, q ^ m • a = 0) → a = 0) := by sorry

end OMA.S_mo_72236
