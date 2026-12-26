import Mathlib

/-!
# Verma modules of the mixed quantum sl_2 at a root of unity: singular vectors, linkage by the affine Weyl group, simple quotients

Source: https://arxiv.org/abs/1810.09054
Credit: @Kay0k1

The article proposes that Iwahori-integrable modules over the affine algebra at a negative level correspond to a category Rep^mxd_q(G) of
modules over a mixed quantum group: the positive half is the one of Lusztig, with divided powers E^(n), and the negative half is the one of
De Concini and Kac, with the plain generators F.

main treats this category for G = SL_2 when q^2 is a root of unity of order l ≥ 2.  The object M(lam) has the basis v_k = F^k v_0, k ≥ 0,
with v_k of weight lam - 2 k.  The statement checks the relations of the mixed algebra on M(lam) and then says the following.

1. v_k is a singular vector (killed by all divided powers E^(n), n ≥ 1) if and only if l divides k or l divides lam + 1 - k.  So the weights
   of singular vectors are the numbers lam - 2 l m and - lam - 2 - 2 l m which are at most lam, that is, the part below lam of the orbit
   of lam under the dot action of the affine Weyl group.
2. M(lam) has a largest proper weight-graded submodule, spanned by the v_k with k > r, where r is the residue of lam modulo l.  So the
   simple quotient has dimension r + 1 ≤ l.
-/

namespace OMA.S_arxiv_1810_09054

/-- The quantum integer [n] = (q^n - q^(-n)) / (q - q^(-1)). -/
noncomputable def qn (q : ℂ) (n : ℤ) : ℂ := (q ^ n - q ^ (-n)) / (q - q⁻¹)

/-- The symmetric Gauss binomial coefficient, defined for all q ≠ 0 by the Pascal rule. -/
noncomputable def gb (q : ℂ) : ℕ → ℕ → ℂ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, n + 1 => q ^ ((n : ℤ) + 1) * gb q k (n + 1) + q ^ ((n : ℤ) - k) * gb q k n

/-- The space of the module M(lam); the basis vector v_k = F^k v_0 is Finsupp.single k 1. -/
abbrev M := ℕ →₀ ℂ

/-- The basis. -/
noncomputable def v (k : ℕ) : M := Finsupp.single k 1

/-- The linear operator with given values on the basis. -/
noncomputable def op (f : ℕ → M) : M →ₗ[ℂ] M := Finsupp.lsum ℂ fun k => LinearMap.toSpanSingleton ℂ M (f k)

/-- The generator F. -/
noncomputable def F : M →ₗ[ℂ] M := op fun k => v (k + 1)

/-- The generator K; the weight of v_k is lam - 2 k. -/
noncomputable def K (q : ℂ) (lam : ℤ) : M →ₗ[ℂ] M := op fun k => q ^ (lam - 2 * k) • v k

/-- The divided power E^(n). -/
noncomputable def E (q : ℂ) (lam : ℤ) (n : ℕ) : M →ₗ[ℂ] M :=
  op fun k => if n ≤ k then (gb q k n * ∏ j ∈ Finset.range n, qn q (lam - k + n - j)) • v (k - n) else 0

/-- The Cartan element [K; n], which acts on weight mu by [mu + n]. -/
noncomputable def B (q : ℂ) (lam : ℤ) (n : ℕ) : M →ₗ[ℂ] M := op fun k => qn q (lam - 2 * k + n) • v k

/-- Weight-graded submodules: subspaces stable under F, all E^(n) and the projections to the weight spaces. -/
def IsSub (q : ℂ) (lam : ℤ) (W : Submodule ℂ M) : Prop :=
  (∀ x ∈ W, F x ∈ W) ∧ (∀ n, ∀ x ∈ W, E q lam n x ∈ W) ∧ ∀ x ∈ W, ∀ k, Finsupp.single k (x k) ∈ W

theorem main : ∀ (q : ℂ) (l : ℕ), q ≠ 0 → orderOf (q ^ 2) = l → 2 ≤ l → ∀ lam : ℤ,
    -- the relations of the mixed algebra
    (E q lam 0 = 1 ∧ (∀ k, v k = (F ^ k) (v 0)) ∧ K q lam ∘ₗ F = q ^ (-2 : ℤ) • (F ∘ₗ K q lam) ∧
      (∀ n, K q lam ∘ₗ E q lam n = q ^ (2 * n) • (E q lam n ∘ₗ K q lam)) ∧
      (∀ n m, E q lam n ∘ₗ E q lam m = gb q (n + m) n • E q lam (n + m)) ∧
      ∀ n, E q lam (n + 1) ∘ₗ F - F ∘ₗ E q lam (n + 1) = E q lam n ∘ₗ B q lam n) ∧
    -- singular vectors
    (∀ k : ℕ, (∀ n, 1 ≤ n → E q lam n (v k) = 0) ↔ (l : ℤ) ∣ k ∨ (l : ℤ) ∣ lam + 1 - k) ∧
    -- the largest proper submodule
    ∃ N : Submodule ℂ M, (∀ x, x ∈ N ↔ ∀ k : ℕ, (k : ℤ) ≤ lam % l → x k = 0) ∧ IsSub q lam N ∧ N ≠ ⊤ ∧
      ∀ W, IsSub q lam W → W ≠ ⊤ → W ≤ N := by
  sorry

end OMA.S_arxiv_1810_09054
