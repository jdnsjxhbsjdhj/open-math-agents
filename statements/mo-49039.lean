import Mathlib

/-!
# Flat Extensions of a Family over a Punctured Smooth Curve

Source: https://mathoverflow.net/questions/49039 (question body asking when a
family over a punctured curve `C \ {p}` extends to a flat family over `C`).

Modeling the affine neighborhood of `p` on a smooth curve `C` by a Dedekind
domain `R` with uniformizer/function `t : R` (so `C \ {p}` corresponds to
inverting `t`, i.e. localizing at `Submonoid.powers t`):
1. For any flat `R`-module `M` (in particular, the coordinate module of a flat
   family or generic fiber), every `R`-submodule `N : Submodule R M` is again
   flat over `R` (torsion-free implies flat over a Dedekind domain).
2. For any `R`-module `M`, the kernel of the restriction map
   `M →ₗ[R] LocalizedModule (Submonoid.powers t) M` is precisely the
   `t`-power torsion `{m | ∃ k, t ^ k • m = 0}`.
3. When `M` is flat and `t ≠ 0`, the restriction map `M →ₗ[R] M[1/t]` is
   injective (no loss of sections upon restricting to the punctured curve).
4. Every element of `M[1/t]` clears denominators by a power of `t` into `M`.

What is not formalized: extending arbitrary étale-locally trivial bundles with
smooth affine fibers over a relative punctured curve `C_T \ {p} × T` over a
general Noetherian base `Spec R`.

Credit: @yhay81
-/

namespace OMA.S_mo_49039

theorem main : ∀ (R : Type) [CommRing R] [IsDedekindDomain R] (M : Type) [AddCommGroup M] [Module R M] [Module.Flat R M] (N : Submodule R M) (t : R), Module.Flat R N ∧ (∀ m : M, LocalizedModule.mkLinearMap (Submonoid.powers t) M m = 0 ↔ ∃ k : ℕ, t ^ k • m = 0) ∧ (t ≠ 0 → Function.Injective (LocalizedModule.mkLinearMap (Submonoid.powers t) M)) ∧ (∀ x : LocalizedModule (Submonoid.powers t) M, ∃ (m : M) (k : ℕ), t ^ k • x = LocalizedModule.mkLinearMap (Submonoid.powers t) M m) := by sorry

end OMA.S_mo_49039
