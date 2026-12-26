import Mathlib

/-!
# Canonical-Bundle Degree and Hodge/Betti Numerics of Abelian Surface Fibrations

Source: https://mathoverflow.net/questions/75965 (question body comparing
Kodaira's canonical bundle formula for elliptic surfaces to a canonical bundle
formula for abelian surface fibrations over a smooth projective curve).

For a smooth abelian variety `A` of dimension `g : ℕ`, its Hodge numbers are
`h^{p,q}(A) = C(g, p) * C(g, q)`, its Betti numbers are `b_k(A) = C(2g, k)`,
its canonical bundle is trivial (`K_A = 0`, `h^{g,0} = 1`), and for `g ≥ 1` its
topological Euler characteristic and holomorphic Euler characteristic both
vanish! This statement formalizes:
1. **Vanishing Euler characteristics for `g ≥ 1`:** for every `g : ℕ` with
   `1 ≤ g`, `∑ k ∈ Finset.range (2 * g + 1), (-1 : ℤ) ^ k * (Nat.choose (2 * g) k : ℤ) = 0`
   (topological `e(A) = 0`) and
   `∑ q ∈ Finset.range (g + 1), (-1 : ℤ) ^ q * (Nat.choose g q : ℤ) = 0`
   (holomorphic `χ(𝒪_A) = 0`).
2. **Abelian surface (`g = 2`) Hodge/Betti table:** `b_0 = 1, b_1 = 4, b_2 = 6, b_3 = 4, b_4 = 1`,
   total cohomology dimension `2 ^ (2 * 2) = 16`, `h^{2,0} = 1` (trivial `ω_A`),
   and `h^{1,1} = 4`.
3. **Relative canonical bundle formula arithmetic:** for a fibration `f : X → B`
   over a smooth curve `B` of genus `b : ℕ` with `K_X = f^*(K_B + L)`
   (`deg K_B = 2b - 2`) and `deg L ≥ 0` (by semipositivity of `f_* ω_{X/B}`),
   `deg(K_B + L) = 2b - 2 + deg L ≥ 2b - 2`, and for `b ≥ 2` strictly `> 0`.

What is not formalized: Ueno's classification of singular fibers of abelian
surface fibrations or the explicit correction terms in `K_X = f^*(K_B + L) + ∑`.

Credit: @yhay81
-/

namespace OMA.S_mo_75965

theorem main : (∀ g : ℕ, 1 ≤ g → (∑ k ∈ Finset.range (2 * g + 1), (-1 : ℤ) ^ k * (Nat.choose (2 * g) k : ℤ)) = 0 ∧ (∑ q ∈ Finset.range (g + 1), (-1 : ℤ) ^ q * (Nat.choose g q : ℤ)) = 0) ∧ (Nat.choose 4 0 = 1 ∧ Nat.choose 4 1 = 4 ∧ Nat.choose 4 2 = 6 ∧ Nat.choose 4 3 = 4 ∧ Nat.choose 4 4 = 1 ∧ Nat.choose 2 2 * Nat.choose 2 0 = 1 ∧ Nat.choose 2 1 * Nat.choose 2 1 = 4 ∧ 1 + 4 + 6 + 4 + 1 = 16) ∧ (∀ (b : ℕ) (dL : ℤ), 0 ≤ dL → (2 * (b : ℤ) - 2) ≤ (2 * (b : ℤ) - 2) + dL ∧ (2 ≤ b → 0 < (2 * (b : ℤ) - 2) + dL)) := by sorry

end OMA.S_mo_75965
