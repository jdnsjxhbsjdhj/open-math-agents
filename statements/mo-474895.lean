import Mathlib

/-!
# Torsion Criterion for Homologically and Numerically Trivial Cycles

Source: https://mathoverflow.net/questions/474895 (question body and comments
relating Beilinson's conjecture `CH^i(X) ⊗ ℚ ≃ (CH^i(X) / ~_num) ⊗ ℚ` to
torsionness of homologically trivial cycles, plus the elementary cases `i = 0`
and `i = 1`).

For an abelian group `A` (modeling `CH^i(X)`) with subgroups `H ≤ N ≤ A`
(homologically and numerically trivial cycles):
1. `H` is torsion (`∀ x ∈ H, ∃ n : ℕ, 0 < n ∧ n • x = 0`) if and only if every
   `a : A` having a positive multiple in `H` is itself torsion (equivalently,
   the kernel of the quotient map `A ⧸ H` modulo torsion matches `A`).
2. `H` is torsion if and only if every homomorphism `φ : A →+ V` into a
   `ℚ`-vector space `V` vanishes on `H`.
3. If `N` is torsion, then `H` is torsion (and every `φ : A →+ V` into a
   `ℚ`-vector space vanishes on both `H` and `N`).
4. Special cases: (`i = 0`) if `deg : A →+ ℤ` is injective, then `deg.ker` is
   trivial hence torsion; (`i = 1`) if `H` is finite, then every element of `H`
   is torsion.

What is not formalized: Chow groups of smooth projective varieties over `𝔽_q`,
`ℓ`-adic cycle class maps, or the conjecture itself for `i ≥ 2`.

Credit: @yhay81
-/

namespace OMA.S_mo_474895

theorem main : (∀ (A : Type) [AddCommGroup A] (H N : AddSubgroup A), H ≤ N → ((∀ x ∈ H, ∃ n : ℕ, 0 < n ∧ n • x = 0) ↔ (∀ a : A, (∃ n : ℕ, 0 < n ∧ n • a ∈ H) → ∃ m : ℕ, 0 < m ∧ m • a = 0)) ∧ ((∀ x ∈ H, ∃ n : ℕ, 0 < n ∧ n • x = 0) → ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (φ : A →+ V), ∀ x ∈ H, φ x = 0) ∧ ((∀ x ∈ N, ∃ n : ℕ, 0 < n ∧ n • x = 0) → ∀ x ∈ H, ∃ n : ℕ, 0 < n ∧ n • x = 0)) ∧ (∀ (A : Type) [AddCommGroup A] (deg : A →+ ℤ), Function.Injective deg → ∀ x ∈ deg.ker, ∃ n : ℕ, 0 < n ∧ n • x = 0) ∧ (∀ (A : Type) [AddCommGroup A] (H : AddSubgroup A), Finite H → ∀ x ∈ H, ∃ n : ℕ, 0 < n ∧ n • x = 0) := by sorry

end OMA.S_mo_474895
