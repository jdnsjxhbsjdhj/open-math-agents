import Mathlib

/-!
# Noetherian Ring Characterizations: Finite Generation, ACC, and Maximal Elements

Source: https://mathoverflow.net/questions/433213 (question body noting that
Noetherianity splits into distinct constructive definitions that are classically
equivalent).

For any commutative ring `R` satisfying `IsNoetherianRing R`:
1. Every ideal `I : Ideal R` is finitely generated (`I.FG`).
2. Ascending chain condition: every monotone chain `I : ℕ →o Ideal R`
   stabilizes (`∃ n : ℕ, ∀ m ≥ n, I m = I n`).
3. Maximal element property: every nonempty set `S : Set (Ideal R)` has a
   maximal element `M ∈ S` (`∀ J ∈ S, M ≤ J → J = M`).
4. Quotient closure: for every ideal `I : Ideal R`, `IsNoetherianRing (R ⧸ I)`.

What is not formalized: giving a constructive definition of quasi-excellent
rings in the internal language of a topos `Sh(S)`.

Credit: @yhay81
-/

namespace OMA.S_mo_433213

theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R], (∀ I : Ideal R, I.FG) ∧ (∀ I : ℕ →o Ideal R, ∃ n : ℕ, ∀ m : ℕ, n ≤ m → I m = I n) ∧ (∀ S : Set (Ideal R), S.Nonempty → ∃ M ∈ S, ∀ J ∈ S, M ≤ J → J = M) ∧ (∀ I : Ideal R, IsNoetherianRing (R ⧸ I)) := by sorry

end OMA.S_mo_433213
