import Mathlib

/-!
# Projective Bundle Formula: Rank and Graded Poincaré Polynomial of `ℙ^n × ℙ^m`-Bundles

Source: https://mathoverflow.net/questions/403068 (question body on whether a
Zariski-locally trivial `ℙ^n`- or `ℙ^n × ℙ^m`-bundle over a smooth projective
variety with a Tate motive has a Tate motive).

For any field `K` and integers `n m : ℕ`, modeling the cohomology/Chow-motive
ring of a split `ℙ^n`-bundle over a base with ring `H` as
`H[h] / (h^{n+1})` and of `ℙ^n × ℙ^m` via the tensor product / product of
Poincaré polynomials `P_n(t) := ∑ i ∈ Finset.range (n + 1), t ^ i`, this
statement formalizes:
1. **Projective-bundle rank multiplication:** for any commutative ring `R`,
   free module `M` of finite rank over a field `K` (modeling `H*(X)`), the
   product space `Fin (n + 1) → M` (modeling `⨁_{i=0}^n H*(X)(-i)`) has exact
   dimension `(n + 1) * Module.finrank K M`.
2. **Poincaré polynomial factorization:** for every `n m : ℕ` and `t : ℂ`,
   `(∑ i ∈ Finset.range (n + 1), t ^ i) * (∑ j ∈ Finset.range (m + 1), t ^ j) = ∑ k ∈ Finset.range (n + m + 1), (Nat.card {p : Fin (n + 1) × Fin (m + 1) // p.1.val + p.2.val = k} : ℂ) * t ^ k`
   and at `t = 1` the total Betti/Tate-summand count equals `(n + 1) * (m + 1)`.
3. **Closed-form geometric sum:** for every `t : ℂ` with `t ≠ 1`,
   `∑ i ∈ Finset.range (n + 1), t ^ i = (t ^ (n + 1) - 1) / (t - 1)`.

What is not formalized: integral Chow motives over imperfect/non-algebraically
closed fields or non-vector-bundle Brauer–Severi fibrations.

Credit: @yhay81
-/

namespace OMA.S_mo_403068

theorem main : (∀ (K M : Type) [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M] (n : ℕ), Module.finrank K (Fin (n + 1) → M) = (n + 1) * Module.finrank K M) ∧ (∀ (n m : ℕ) (t : ℂ), (∑ i ∈ Finset.range (n + 1), t ^ i) * (∑ j ∈ Finset.range (m + 1), t ^ j) = ∑ k ∈ Finset.range (n + m + 1), (Nat.card {p : Fin (n + 1) × Fin (m + 1) // p.1.val + p.2.val = k} : ℂ) * t ^ k) ∧ (∀ (n m : ℕ), (∑ k ∈ Finset.range (n + m + 1), Nat.card {p : Fin (n + 1) × Fin (m + 1) // p.1.val + p.2.val = k}) = (n + 1) * (m + 1)) ∧ (∀ (n : ℕ) (t : ℂ), t ≠ 1 → (∑ i ∈ Finset.range (n + 1), t ^ i) = (t ^ (n + 1) - 1) / (t - 1)) := by sorry

end OMA.S_mo_403068
