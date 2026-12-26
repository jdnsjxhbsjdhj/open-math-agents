import Mathlib

/-!
# Reynolds Projection onto `W`-Invariants When `char K ∤ |W|`

Source: https://mathoverflow.net/questions/452175 (question body asking when
`H^*_G(pt; k) = k[X^*(T)]^W` holds in positive characteristic `ℓ`, expecting
`ℓ ∤ |W|` to suffice).

For a finite group `W` acting `K`-linearly on a `K`-vector space `M` via
`ρ : W →* Module.End K M`:
1. If `(Fintype.card W : K) ≠ 0` (i.e., `char K ∤ |W|`), the Reynolds operator
   `R := (Fintype.card W : K)⁻¹ • ∑ w : W, ρ w` satisfies:
   - `R` lands in the invariant subspace `M^W := {x | ∀ w, ρ w x = x}`,
   - `R` fixes every element of `M^W`,
   - `R` is an idempotent projection (`R.comp R = R`) with `range R = M^W`,
   - `M` decomposes as a direct sum `IsCompl M^W (ker R)`.
2. In characteristic `2`, with `W = Multiplicative (ZMod 2)` acting on
   `ZMod 2 × ZMod 2` by swapping coordinates, there is NO `W`-equivariant
   `ZMod 2`-linear projection onto the invariant diagonal `{(a, a)}`.

What is not formalized: classifying-space cohomology `H^*_G(pt; k)`,
equivariant Künneth theorems, or sharper torsion-prime bounds for specific
reductive groups.

Credit: @yhay81
-/

namespace OMA.S_mo_452175

theorem main : (∀ (K W M : Type) [Field K] [Group W] [Fintype W] [AddCommGroup M] [Module K M] (ρ : W →* Module.End K M), (Fintype.card W : K) ≠ 0 → let invSub : Submodule K M := { carrier := {x | ∀ w : W, ρ w x = x}, add_mem' := fun hx hy w ↦ by rw [map_add, hx w, hy w], zero_mem' := fun w ↦ map_zero (ρ w), smul_mem' := fun r _ hx w ↦ by rw [map_smul, hx w] }; let R : Module.End K M := (Fintype.card W : K)⁻¹ • ∑ w : W, ρ w; (∀ (w : W) (x : M), ρ w (R x) = R x) ∧ (∀ x : M, x ∈ invSub → R x = x) ∧ R.comp R = R ∧ LinearMap.range R = invSub ∧ IsCompl invSub (LinearMap.ker R)) ∧ (¬ ∃ (R : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2)), (∀ p : ZMod 2 × ZMod 2, R (p.2, p.1) = ((R p).2, (R p).1)) ∧ (∀ p : ZMod 2 × ZMod 2, (R p).1 = (R p).2) ∧ (∀ a : ZMod 2, R (a, a) = (a, a))) := by sorry

end OMA.S_mo_452175
