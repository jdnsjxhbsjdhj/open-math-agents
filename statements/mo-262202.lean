import Mathlib

/-!
# Geometric vs. Algebraic Multiplicity of Frobenius Eigenvalues

Source: https://mathoverflow.net/questions/262202 (question body on independence
of `ℓ` of `dim H^2_et(X̄, ℚ_ℓ(1))^Γ`, and comment by David Loeffler noting that
semisimplicity of Frobenius equates the dimension of the invariants with the
multiplicity of `1 - X` in the characteristic polynomial of Frobenius, plus
comment noting `LHS ≤ RHS` in general).

This statement formalizes both exact linear-algebraic facts over any field `K`:
1. **General upper bound (`LHS ≤ RHS`):** for any finite-dimensional `K`-vector
   space `V`, any linear endomorphism `F : V →ₗ[K] V`, and any `c : K`,
   `Module.finrank K (LinearMap.ker (F - c • LinearMap.id)) ≤ F.charpoly.rootMultiplicity c`.
2. **Equality for semisimple/diagonalizable operators:** if `F` admits a basis
   `b : Basis (Fin n) K V` of eigenvectors with eigenvalues `μ : Fin n → K`
   (`∀ i, F (b i) = μ i • b i`), then
   `F.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i))` and
   `Module.finrank K (LinearMap.ker (F - c • LinearMap.id)) = F.charpoly.rootMultiplicity c`
   (in particular for `c = 1`, the dimension of `F`-fixed vectors equals the
   multiplicity of `1` as a root of `F.charpoly`).

What is not formalized: étale, crystalline, or fppf cohomology, the Katz–Messing
theorem, or the Tate conjecture.

Credit: @yhay81
-/

namespace OMA.S_mo_262202

theorem main : (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] (F : V →ₗ[K] V) (c : K), Module.finrank K (LinearMap.ker (F - c • LinearMap.id)) ≤ F.charpoly.rootMultiplicity c) ∧ (∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V] (n : ℕ) (b : Module.Basis (Fin n) K V) (μ : Fin n → K) (F : V →ₗ[K] V) (c : K), (∀ i : Fin n, F (b i) = μ i • b i) → F.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (μ i)) ∧ Module.finrank K (LinearMap.ker (F - c • LinearMap.id)) = F.charpoly.rootMultiplicity c) := by sorry

end OMA.S_mo_262202
