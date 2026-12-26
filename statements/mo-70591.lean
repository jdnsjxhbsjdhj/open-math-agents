import Mathlib

/-!
# Truncated Dieudonné Modules: `F V = V F = p` and `BT₁` Kernel-Image Inclusions

Source: https://mathoverflow.net/questions/70591 (question body on the
Dieudonné functor between truncated Barsotti–Tate groups and truncated
Dieudonné crystals).

For any commutative ring `R`, `R`-module `M`, scalar `p : R`, and `R`-linear
operators `F, V : Module.End R M` satisfying `F * V = p • 1` and `V * F = p • 1`,
this statement formalizes:
1. **Power commutation:** for every `k : ℕ`,
   `F ^ k * V ^ k = p ^ k • 1` and `V ^ k * F ^ k = p ^ k • 1`.
2. **Level-`n` truncation annihilation:** if `p ^ n • (1 : Module.End R M) = 0`
   (i.e., `M` is killed by `p ^ n`), then `F ^ n * V ^ n = 0` and
   `V ^ n * F ^ n = 0` (and `F * V` is nilpotent of index dividing `n`).
3. **`BT₁` exactness direction (`n = 1`, `p • 1 = 0`):** whenever
   `(p : R) = 0` (or `p • (1 : Module.End R M) = 0`), we have
   `LinearMap.range V ≤ LinearMap.ker F` and `LinearMap.range F ≤ LinearMap.ker V`,
   and when `M` is finite-dimensional over a field `K` with `LinearMap.range V = LinearMap.ker F`,
   `Module.finrank K (LinearMap.range F) + Module.finrank K (LinearMap.range V) = Module.finrank K M`.

What is not formalized: truncated Barsotti–Tate groups `BT_n` over smooth
schemes, de Jong's Dieudonné crystals, or equivalence of categories.

Credit: @yhay81
-/

namespace OMA.S_mo_70591

theorem main : (∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (p : R) (F V : Module.End R M), F * V = p • 1 → V * F = p • 1 → (∀ k : ℕ, F ^ k * V ^ k = p ^ k • 1 ∧ V ^ k * F ^ k = p ^ k • 1) ∧ (∀ n : ℕ, p ^ n • (1 : Module.End R M) = 0 → F ^ n * V ^ n = 0 ∧ V ^ n * F ^ n = 0 ∧ (F * V) ^ n = 0) ∧ (p • (1 : Module.End R M) = 0 → LinearMap.range V ≤ LinearMap.ker F ∧ LinearMap.range F ≤ LinearMap.ker V)) ∧ (∀ (K M : Type) [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M] (F V : Module.End K M), LinearMap.range V = LinearMap.ker F → Module.finrank K (LinearMap.range F) + Module.finrank K (LinearMap.range V) = Module.finrank K M) := by sorry

end OMA.S_mo_70591
