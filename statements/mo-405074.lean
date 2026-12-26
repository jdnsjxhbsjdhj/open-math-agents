import Mathlib

/-!
# Categories of Realizations, Period Isomorphisms, and Künneth Failure for Absolute Cohomology (MO 405074)

Source: https://mathoverflow.net/q/405074
Claims live in Comments C[0] and C[7]:
- Comment C[0] (David Loeffler) notes that "absolute" cohomology theories (such as syntomic or
  Deligne cohomology) fail the Künneth formula (morally realizing `Ext`-groups rather than objects
  in the category of mixed motives).
- Comment C[7] (François Brunault) describes a realization as a `⊗`-functor (not merely additive)
  and describes a category of realizations such as Betti + de Rham + period isomorphism
  `(V_B, V_{dR}, φ)`.

Conventions mapped to Mathlib:
- Given a field extension `K ↪ L` (`[Field K] [Field L] [Algebra K L]`) and finite-dimensional
  `K`-vector spaces `VB, VdR : Type u`, define `RealObj K L VB VdR` as a period comparison
  isomorphism `period : L ⊗[K] VB ≃ₗ[L] L ⊗[K] VdR`.
- Morphisms `RealHom X Y` between `(VB₁, VdR₁, X)` and `(VB₂, VdR₂, Y)` are pairs
  `(fB : VB₁ →ₗ[K] VB₂, fDR : VdR₁ →ₗ[K] VdR₂)` commuting with the period isomorphisms after base
  change to `L`.
- We prove:
  1. Dimension equality: `Module.finrank K VB = Module.finrank K VdR`.
  2. Faithfulness of both fiber functors: `f.fB = g.fB ↔ f.fDR = g.fDR`.
  3. Exactness equivalence: for any composable morphisms `X —f→ Y —g→ Z`,
     `Function.Exact f.fB g.fB ↔ Function.Exact f.fDR g.fDR`.
  4. Non-triviality of the period datum over `ℚ ↪ ℂ`: there exist two period structures on
     `(ℚ, ℚ)` (identity and multiplication by `Complex.I`) that are NOT isomorphic in the glued
     realization category, because no nonzero rational numbers satisfy `I * q₁ = q₂` in `ℂ`.
  5. Künneth failure witness (C[0]): there exists a nonzero additive `ℚ`-valued cohomology functor
     on finite types (`E X := (X → ℚ) × (X → ℚ)`, modeling `H⁰_abs = ℚ, H¹_abs = ℚ` on a point)
     preserving finite coproducts (`E (X ⊕ Y) ≃ₗ[ℚ] E X × E Y`), yet failing the Künneth dimension
     formula on `PUnit × PUnit` (`finrank ℚ (E (PUnit × PUnit)) = 2 ≠ 4 = (finrank ℚ (E PUnit)) ^ 2`).

What is not stated: the full symmetric monoidal / Tannakian structure on glued realizations,
Grothendieck's period conjecture, prismatic / syntomic / Deligne cohomology constructions, or
motivic `Ext`-groups.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_405074

/-- A period comparison isomorphism between finite-dimensional `K`-vector spaces after base change to `L`. -/
structure RealObj (K L : Type u) [Field K] [Field L] [Algebra K L]
    (VB VdR : Type u) [AddCommGroup VB] [Module K VB] [FiniteDimensional K VB]
    [AddCommGroup VdR] [Module K VdR] [FiniteDimensional K VdR] : Type u where
  period : TensorProduct K L VB ≃ₗ[L] TensorProduct K L VdR

/-- A morphism in the glued Betti-de Rham realization category compatible with period isomorphisms. -/
structure RealHom {K L : Type u} [Field K] [Field L] [Algebra K L]
    {VB₁ VdR₁ VB₂ VdR₂ : Type u}
    [AddCommGroup VB₁] [Module K VB₁] [FiniteDimensional K VB₁]
    [AddCommGroup VdR₁] [Module K VdR₁] [FiniteDimensional K VdR₁]
    [AddCommGroup VB₂] [Module K VB₂] [FiniteDimensional K VB₂]
    [AddCommGroup VdR₂] [Module K VdR₂] [FiniteDimensional K VdR₂]
    (X : RealObj K L VB₁ VdR₁) (Y : RealObj K L VB₂ VdR₂) : Type u where
  fB : VB₁ →ₗ[K] VB₂
  fDR : VdR₁ →ₗ[K] VdR₂
  comm : Y.period.toLinearMap.comp (fB.baseChange L) =
    (fDR.baseChange L).comp X.period.toLinearMap

/-- Equality of Betti and de Rham dimensions, faithfulness and exactness equivalence of both
fiber functors, non-isomorphic period structures on `(ℚ, ℚ)` over `ℚ ↪ ℂ`, and an additive
cohomology functor failing the Künneth formula on `PUnit × PUnit`. -/
theorem main : (∀ (K L : Type u) [Field K] [Field L] [Algebra K L] (VB₁ VdR₁ VB₂ VdR₂ VB₃ VdR₃ : Type u) [AddCommGroup VB₁] [Module K VB₁] [FiniteDimensional K VB₁] [AddCommGroup VdR₁] [Module K VdR₁] [FiniteDimensional K VdR₁] [AddCommGroup VB₂] [Module K VB₂] [FiniteDimensional K VB₂] [AddCommGroup VdR₂] [Module K VdR₂] [FiniteDimensional K VdR₂] [AddCommGroup VB₃] [Module K VB₃] [FiniteDimensional K VB₃] [AddCommGroup VdR₃] [Module K VdR₃] [FiniteDimensional K VdR₃] (X : RealObj K L VB₁ VdR₁) (Y : RealObj K L VB₂ VdR₂) (Z : RealObj K L VB₃ VdR₃), Module.finrank K VB₁ = Module.finrank K VdR₁ ∧ (∀ f g : RealHom X Y, f.fB = g.fB ↔ f.fDR = g.fDR) ∧ (∀ f : RealHom X Y, ∀ g : RealHom Y Z, Function.Exact f.fB g.fB ↔ Function.Exact f.fDR g.fDR)) ∧ (∃ X Y : RealObj ℚ ℂ ℚ ℚ, ¬ ∃ (f : RealHom X Y) (g : RealHom Y X), f.fB.comp g.fB = LinearMap.id ∧ g.fB.comp f.fB = LinearMap.id) ∧ (∃ (E : Type → Type) (_ : ∀ X : Type, AddCommGroup (E X)) (_ : ∀ X : Type, Module ℚ (E X)), (∀ X Y : Type, Nonempty (E (X ⊕ Y) ≃ₗ[ℚ] E X × E Y)) ∧ Module.finrank ℚ (E (PUnit × PUnit)) ≠ Module.finrank ℚ (E PUnit) * Module.finrank ℚ (E PUnit)) := by sorry

end OMA.S_mo_405074
