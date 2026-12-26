import Mathlib

/-!
# Primary Decomposition of Torsion Abelian Groups and Higher Brauer Vanishing Bounds

Source: https://mathoverflow.net/questions/359738 (question body on vanishing
of the higher Brauer group `Br^r(k) := H^{2r+1}_{ét}(Spec k, ℤ(r))` via its
`ℓ`-primary torsion subgroups `H^{2r}_{ét}(Spec k, ℚ_ℓ/ℤ_ℓ(r))` and the
cohomological dimension bounds `2r > cd(k)` for `ℓ ≠ char k` and `r + 1 > 1`
for `ℓ = char k`).

This statement formalizes two exact algebraic pillars:
1. **Primary-part vanishing principle:** for any torsion additive commutative
   group `A` (`∀ a : A, ∃ n : ℕ, 1 ≤ n ∧ n • a = 0`), we have `∀ a : A, a = 0`
   if and only if every `p`-primary torsion subgroup vanishes
   (`∀ p : ℕ, Nat.Prime p → ∀ a : A, (∃ k : ℕ, p ^ k • a = 0) → a = 0`).
2. **Cohomological-dimension vanishing bounds:** for all `r, cd : ℕ`,
   `(cd < 2 * r ↔ (cd + 1) / 2 < r)` (if `cd = 2` then `2 * r > cd ↔ 2 ≤ r`),
   and for `ℓ = char k` where `cd_p(k) ≤ 1`, every positive degree `r ≥ 1`
   strictly satisfies `1 < r + 1` (and `r = 0` fails `1 < r + 1`!).

What is not formalized: étale motivic cohomology `H^{2r+1}_{ét}(Spec k, ℤ(r))`,
Milnor `K`-theory, or Kahn's complex `ν_n(r)[-r]`.

Credit: @yhay81
-/

namespace OMA.S_mo_359738

theorem main : (∀ (A : Type) [AddCommGroup A], (∀ a : A, ∃ n : ℕ, 1 ≤ n ∧ n • a = 0) → ((∀ a : A, a = 0) ↔ ∀ p : ℕ, Nat.Prime p → ∀ a : A, (∃ k : ℕ, p ^ k • a = 0) → a = 0)) ∧ (∀ cd r : ℕ, (cd < 2 * r ↔ (cd + 1) / 2 ≤ r ∧ (Even cd → cd / 2 < r)) ∧ (cd = 2 → (cd < 2 * r ↔ 2 ≤ r))) ∧ (∀ r : ℕ, 1 < r + 1 ↔ 1 ≤ r) := by sorry

end OMA.S_mo_359738
