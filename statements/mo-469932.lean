import Mathlib

/-!
# Bloch–Kato Selmer Subspaces `H¹_f ≤ H¹_g ≤ H¹` and Local-Condition Exactness

Source: https://mathoverflow.net/questions/469932 (question body on the
Bloch–Kato subspace `H¹_g(K; H^{i-1}(X_{K̄}; ℤ_p)(n)) ⊆ H¹(K; H^{i-1}(X_{K̄}; ℤ_p)(n))`
and an absolute Bloch–Kato cohomology theory).

Abstracting global cohomology as a `K`-vector space `H`, local cohomology at
places `v : ι` as `K`-vector spaces `L v` with localization maps
`loc v : H →ₗ[K] L v`, and local conditions as submodules
`Sf v ≤ Sg v ≤ ⊤` of `L v`, define the global Selmer subspaces
`Self := ⨅ v : ι, (Sf v).comap (loc v)` and
`Selg := ⨅ v : ι, (Sg v).comap (loc v)`. This statement formalizes:
1. **Inclusion `H¹_f ≤ H¹_g`:** `Self ≤ Selg`, and if `∀ v, Sf v = Sg v` then
   `Self = Selg`.
2. **Kernel description:** `Selg` equals the kernel of the global-to-local
   quotient map `q : H →ₗ[K] (∀ v : ι, L v ⧸ Sg v)` defined by
   `q h v := Submodule.Quotient.mk (loc v h)`.
3. **Rank-nullity dimension bound:** for finite-dimensional `H` and finite `ι`
   with finite-dimensional `L v`,
   `Module.finrank K Selg + Module.finrank K (LinearMap.range q) = Module.finrank K H`
   and `Module.finrank K H ≤ Module.finrank K Selg + ∑ v : ι, (Module.finrank K (L v) - Module.finrank K (Sg v))`.

What is not formalized: Galois cohomology `H¹(K, V)`, Fontaine's rings `B_{dR}`
and `B_{cris}`, or the Hochschild–Serre spectral sequence for absolute
Bloch–Kato cohomology.

Credit: @yhay81
-/

namespace OMA.S_mo_469932

theorem main : ∀ (K H ι : Type) [Field K] [AddCommGroup H] [Module K H] (L : ι → Type) [∀ v, AddCommGroup (L v)] [∀ v, Module K (L v)] (loc : ∀ v, H →ₗ[K] L v) (Sf Sg : ∀ v, Submodule K (L v)), (∀ v, Sf v ≤ Sg v) → let Self : Submodule K H := ⨅ v : ι, (Sf v).comap (loc v); let Selg : Submodule K H := ⨅ v : ι, (Sg v).comap (loc v); let q : H →ₗ[K] (∀ v : ι, L v ⧸ Sg v) := { toFun := fun h v ↦ Submodule.Quotient.mk (loc v h), map_add' := fun x y ↦ by funext v; simp, map_smul' := fun c x ↦ by funext v; simp }; Self ≤ Selg ∧ ((∀ v, Sf v = Sg v) → Self = Selg) ∧ Selg = LinearMap.ker q ∧ (∀ [Fintype ι] [Module.Finite K H] [∀ v, Module.Finite K (L v)], Module.finrank K Selg + Module.finrank K (LinearMap.range q) = Module.finrank K H ∧ Module.finrank K H ≤ Module.finrank K Selg + ∑ v : ι, (Module.finrank K (L v) - Module.finrank K (Sg v))) := by sorry

end OMA.S_mo_469932
