import Mathlib

/-!
# The `ℓ`-Adic Tate Module `T_ℓ A = lim A[ℓ^n]` and Bilinear Period Pairings

Source: https://mathoverflow.net/questions/433367 (question body on duality
between differentials on a curve `X` and the `ℓ`-adic Tate module `T_ℓ J` of
its Jacobian `J`, generalizing the classical period integral pairing).

For any prime `ℓ : ℕ` (`[Fact ℓ.Prime]`) and additive commutative group `A`,
define the `ℓ`-adic Tate module as the set of multiplication-by-`ℓ` compatible
sequences in `A[ℓ^n]`:
`Tℓ := {x : ℕ → A | (∀ n : ℕ, ℓ ^ n • x n = 0) ∧ (∀ n : ℕ, ℓ • x (n + 1) = x n)}`.
This statement formalizes:
1. **`T_ℓ A` is an additive subgroup of `ℕ → A`** with `x 0 = 0` for every
   `x ∈ Tℓ` and `ℓ ^ k • x (n + k) = x n` for all `n, k : ℕ`.
2. **Exactness of the multiplication-by-`ℓ` action on `T_ℓ A`:** for every
   `x ∈ Tℓ`, `ℓ • x = 0 → x = 0` (`T_ℓ A` is always `ℓ`-torsion-free!).
3. **Bilinear period pairing induced map:** for any commutative ring `R`,
   finite-dimensional `R`-modules `Ω, T` (over a field `K`), and bilinear
   pairing `P : Ω →ₗ[K] T →ₗ[K] K`, if `P` is left- and right-nondegenerate,
   then `Ω ≃ₗ[K] Module.Dual K T` and `Module.finrank K Ω = Module.finrank K T`
   (matching `dim H⁰(X, Ω¹) = g` and `rk T_ℓ J = 2g` with `H¹_{dR}`).

What is not formalized: Fontaine's `p`-adic period ring `B_{dR}`, the
Coleman/Fontaine integration pairing `Ω¹(X) × T_p J → ℂ_p`, or Jacobians of
curves.

Credit: @yhay81
-/

namespace OMA.S_mo_433367

theorem main : (∀ (ℓ : ℕ) (A : Type) [AddCommGroup A], let Tℓ : Set (ℕ → A) := {x | (∀ n : ℕ, ℓ ^ n • x n = 0) ∧ (∀ n : ℕ, ℓ • x (n + 1) = x n)}; (0 : ℕ → A) ∈ Tℓ ∧ (∀ x ∈ Tℓ, ∀ y ∈ Tℓ, x + y ∈ Tℓ) ∧ (∀ x ∈ Tℓ, -x ∈ Tℓ) ∧ (∀ x ∈ Tℓ, x 0 = 0) ∧ (∀ x ∈ Tℓ, ∀ n k : ℕ, ℓ ^ k • x (n + k) = x n) ∧ (∀ x ∈ Tℓ, ℓ • x = 0 → x = 0)) ∧ (∀ (K Ω T : Type) [Field K] [AddCommGroup Ω] [Module K Ω] [Module.Finite K Ω] [AddCommGroup T] [Module K T] [Module.Finite K T] (P : Ω →ₗ[K] T →ₗ[K] K), (∀ ω : Ω, (∀ t : T, P ω t = 0) → ω = 0) → (∀ t : T, (∀ ω : Ω, P ω t = 0) → t = 0) → Nonempty (Ω ≃ₗ[K] Module.Dual K T) ∧ Module.finrank K Ω = Module.finrank K T) := by sorry

end OMA.S_mo_433367
