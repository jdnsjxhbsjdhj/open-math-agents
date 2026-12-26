import Mathlib

/-!
# Hecke-Spectral Compatibility: Intertwining Actions, Eigenspaces, and Kernels

Source: https://mathoverflow.net/questions/488165 (question body recalling
that local Langlands intertwines the Hecke action on the automorphic side
with the spectral action on the Galois side).

Let `R` be a commutative ring, `A` a ring (modeling the Hecke algebra `ℋ`),
`V, W` left `R`-modules equipped with `R`-linear `A`-actions
`ρ : A →+* Module.End R V` and `σ : A →+* Module.End R W`, and
`Φ : V →ₗ[R] W` an intertwining map (`∀ a : A, Φ.comp (ρ a) = (σ a).comp Φ`).
This statement formalizes:
1. **Eigenspace preservation:** for every eigenvalue character `χ : A → R`,
   `Φ` maps the joint Hecke eigenspace `{v : V | ∀ a : A, ρ a v = χ a • v}`
   into the joint spectral eigenspace `{w : W | ∀ a : A, σ a w = χ a • w}`.
2. **Kernel and image stability:** `LinearMap.ker Φ` is `A`-invariant under
   `ρ`, and `LinearMap.range Φ` is `A`-invariant under `σ`.
3. **Annihilator inclusion:** if `Φ` is injective, then `∀ a : A, σ a = 0 → ρ a = 0`;
   if `Φ` is surjective, then `∀ a : A, ρ a = 0 → σ a = 0` (so an equivalence
   gives exact equality of Hecke and spectral kernels!).

What is not formalized: Fargues–Scholze geometrization on `Bun_G`, geometric
Satake, or `p`-adic local Langlands (EGH).

Credit: @yhay81
-/

namespace OMA.S_mo_488165

theorem main : ∀ (R A V W : Type) [CommRing R] [Ring A] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] (ρ : A →+* Module.End R V) (σ : A →+* Module.End R W) (Φ : V →ₗ[R] W), (∀ a : A, Φ.comp (ρ a) = (σ a).comp Φ) → (∀ (χ : A → R) (v : V), (∀ a : A, ρ a v = χ a • v) → ∀ a : A, σ a (Φ v) = χ a • Φ v) ∧ (∀ (a : A) (v : V), v ∈ LinearMap.ker Φ → ρ a v ∈ LinearMap.ker Φ) ∧ (∀ (a : A) (w : W), w ∈ LinearMap.range Φ → σ a w ∈ LinearMap.range Φ) ∧ (Function.Injective Φ → ∀ a : A, σ a = 0 → ρ a = 0) ∧ (Function.Surjective Φ → ∀ a : A, ρ a = 0 → σ a = 0) := by sorry

end OMA.S_mo_488165
