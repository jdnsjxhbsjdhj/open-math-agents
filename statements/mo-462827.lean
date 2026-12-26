import Mathlib

/-!
# Algebraic Connections: Leibniz Rule, Difference Tensor, and `R`-Linearity of Curvature

Source: https://mathoverflow.net/questions/462827 (question body asking for a
flat connection on `π_* TP(C / 𝕊[ℕ])` over `ℤ_p[[z]]` analogous to the
Getzler/Gauss–Manin connection).

For a commutative ring `R`, additive derivation `D : R →+ R`
(`D (a * b) = D a * b + a * D b`, modeling `∂ / ∂z` on `ℤ_p[[z]]`), and `R`-module `M`, define a connection along `D` as an additive
map `∇ : M →+ M` satisfying `∇ (r • m) = D r • m + r • ∇ m`. This statement
formalizes:
1. **Connections form an affine space over `Module.End R M`:** the difference
   `∇₁ - ∇₂` of any two connections along the same derivation `D` is `R`-linear
   (and adding any `A : Module.End R M` to `∇` yields another connection).
2. **`R`-linearity of the curvature commutator:** given two commuting
   derivations `D₁, D₂` (`∀ r, D₁ (D₂ r) = D₂ (D₁ r)`) and connections `∇₁, ∇₂`
   along `D₁, D₂`, the curvature operator `F(m) := ∇₁ (∇₂ m) - ∇₂ (∇₁ m)` is
   strictly `R`-linear (`F (r • m) = r • F m` for all `r : R`, `m : M`)!
3. **Higher Leibniz rule (for `D = ∂/∂z`):** for every connection `∇` along
   `D` and `n : ℕ`, `∇ (r ^ n • m) = (n : R) * r ^ (n - 1) * D r • m + r ^ n • ∇ m`.

What is not formalized: relative topological periodic cyclic homology
`TP(C / 𝕊[ℕ])`, the Getzler connection, or Bhatt–Morrow–Scholze.

Credit: @yhay81
-/

namespace OMA.S_mo_462827

theorem main : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (D₁ D₂ : R →+ R), (∀ a b : R, D₁ (a * b) = D₁ a * b + a * D₁ b) → (∀ a b : R, D₂ (a * b) = D₂ a * b + a * D₂ b) → (∀ (n₁ n₂ : M →+ M), (∀ (r : R) (m : M), n₁ (r • m) = D₁ r • m + r • n₁ m) → (∀ (r : R) (m : M), n₂ (r • m) = D₁ r • m + r • n₂ m) → ∀ (r : R) (m : M), (n₁ - n₂) (r • m) = r • (n₁ - n₂) m) ∧ (∀ (n₁ n₂ : M →+ M), (∀ r : R, D₁ (D₂ r) = D₂ (D₁ r)) → (∀ (r : R) (m : M), n₁ (r • m) = D₁ r • m + r • n₁ m) → (∀ (r : R) (m : M), n₂ (r • m) = D₂ r • m + r • n₂ m) → ∀ (r : R) (m : M), (n₁ (n₂ (r • m)) - n₂ (n₁ (r • m))) = r • (n₁ (n₂ m) - n₂ (n₁ m))) ∧ (∀ (n₁ : M →+ M), (∀ (r : R) (m : M), n₁ (r • m) = D₁ r • m + r • n₁ m) → ∀ (k : ℕ) (r : R) (m : M), n₁ (r ^ k • m) = ((k : R) * r ^ (k - 1) * D₁ r) • m + r ^ k • n₁ m) := by sorry

end OMA.S_mo_462827
