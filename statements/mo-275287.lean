import Mathlib

/-!
# Frobenius fixed points and exterior powers, for the cohomology of an abelian variety at `p`

Source: https://mathoverflow.net/questions/275287
Credit: @Kay0k1

For an abelian variety `A` over an algebraically closed field `K` one has `Hʳ(A, R) = ⋀ʳ H¹(A, R)` for
étale cohomology with coefficients `R = 𝔽_ℓ`, `ℤ_ℓ`, `ℚ_ℓ`, `ℓ ≠ char K`. The post asks for a similar
isomorphism at the characteristic `p`, in flat or crystalline cohomology.

For `R = 𝔽_p` the flat and the étale cohomology agree, and by Artin-Schreier theory `Hʳ(A, 𝔽_p)` is the
group of fixed points of Frobenius on `Hʳ(A, 𝒪) = ⋀ʳ H¹(A, 𝒪)`. The theorem is the algebra which turns
this into the desired isomorphism. Let `V` be a finite-dimensional vector space over `K` with a
Frobenius-semilinear map `F`. There is a unique semilinear map on `⋀ʳ V` which extends `F`, and the
exterior power over `𝔽_p` of the fixed points of `F` is isomorphic, by the natural map, to the group of
its fixed points. The dimension of the space of fixed points of `F` is at most the dimension of `V`.
-/

namespace OMA.S_mo_275287

open Module exteriorPower

section

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {W : Type} [AddCommGroup W]
  [Module K W]

/-- The group of fixed points of a Frobenius-semilinear map. -/
def fixed (F : W →ₛₗ[frobenius K p] W) : AddSubgroup W where
  carrier := {x | F x = x}
  zero_mem' := map_zero F
  add_mem' {a b} ha hb := (map_add F a b).trans (congrArg₂ (· + ·) ha hb)
  neg_mem' {a} ha := (map_neg F a).trans (congrArg _ ha)

/-- The fixed points form a vector space over the field with `p` elements. -/
noncomputable instance (F : W →ₛₗ[frobenius K p] W) : Module (ZMod p) (fixed F) :=
  AddCommGroup.zmodModule fun x => Subtype.ext <| by
    rw [AddSubgroup.coe_nsmul, ← Nat.cast_smul_eq_nsmul K, CharP.cast_eq_zero, zero_smul,
      AddSubgroup.coe_zero]

end

theorem main : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
    (V : Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (F : V →ₛₗ[frobenius K p] V),
    finrank (ZMod p) (fixed F) ≤ finrank K V ∧
    ∀ r : ℕ, ∃ Φ : ⋀[K]^r V →ₛₗ[frobenius K p] ⋀[K]^r V,
      (∀ v : Fin r → V, Φ (ιMulti K r v) = ιMulti K r fun i => F (v i)) ∧
      (∀ Φ' : ⋀[K]^r V →ₛₗ[frobenius K p] ⋀[K]^r V,
        (∀ v : Fin r → V, Φ' (ιMulti K r v) = ιMulti K r fun i => F (v i)) → Φ' = Φ) ∧
      ∃ e : ⋀[ZMod p]^r (fixed F) ≃ₗ[ZMod p] fixed Φ,
        ∀ v : Fin r → fixed F, (e (ιMulti (ZMod p) r v) : ⋀[K]^r V) = ιMulti K r fun i => (v i : V) := by
  sorry

end OMA.S_mo_275287
