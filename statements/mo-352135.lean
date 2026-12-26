import Mathlib

/-!
# Prime-to-`ℓ` Alteration Degree GCD Detection Theorem

Source: https://mathoverflow.net/questions/352135 (question body discussing
families of regular alterations `X'_i → X` with small `gcd` of degrees and
Gabber's prime-to-`ℓ` alterations).

Let `S : Finset ℕ` be a finite set of alteration degrees and `ℓ` a prime:
1. There exists `d ∈ S` with `¬ (ℓ ∣ d)` if and only if `¬ (ℓ ∣ S.gcd id)`.
2. Detection via projection formulas: if `A` is an abelian group (modeling
   `H^*(X, ℤ/ℓ^k)` or `CH^*(X)_{(ℓ)}`) and for each `d ∈ S` there exist an
   abelian group `B_d` and maps `pull : A →+ B_d`, `push : B_d →+ A` with
   `push (pull x) = d • x`, then any `x : A` killed by every `pull` satisfies
   `(S.gcd id) • x = 0`.
3. Consequently, if `¬ (ℓ ∣ S.gcd id)` and `x : A` is `ℓ`-power torsion
   (`∃ k : ℕ, ℓ ^ k • x = 0`), then `x = 0`.

What is not formalized: de Jong's or Gabber's alteration theorems or unramified
cohomology of algebraic varieties.

Credit: @yhay81
-/

namespace OMA.S_mo_352135

theorem main : ∀ (S : Finset ℕ) (ℓ : ℕ), Nat.Prime ℓ → ((∃ d ∈ S, ¬ ℓ ∣ d) ↔ ¬ ℓ ∣ S.gcd id) ∧ (∀ (A : Type) [AddCommGroup A] (x : A), (∀ d ∈ S, d • x = 0) → (S.gcd id) • x = 0) ∧ (∀ (A : Type) [AddCommGroup A] (x : A), ¬ ℓ ∣ S.gcd id → (∃ k : ℕ, ℓ ^ k • x = 0) → (∀ d ∈ S, d • x = 0) → x = 0) := by sorry

end OMA.S_mo_352135
