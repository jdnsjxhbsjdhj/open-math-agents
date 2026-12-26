import Mathlib

/-!
# Linearized Waldhausen `K`-Theory: `R[G]`-Modules as Families over `BG` and Induction–Restriction

Source: https://mathoverflow.net/questions/195649

This file formalizes the categorical equivalences and adjunctions highlighted in the answer and
comment `[0]` on MathOverflow 195649 (*Linearized Waldhausen K-Theory*):
1. **`R[G]`-modules as local systems / families over `BG` (answer):**
   For any commutative ring `R` and any group `G`, prove that the category
   `ModuleCat.{u} (MonoidAlgebra R G)` of left `R[G]`-modules is equivalent to the functor
   category `CategoryTheory.SingleObj G ⥤ ModuleCat.{u} R` (families of `R`-modules over the
   classifying groupoid `BG` with `G`-monodromy).
2. **Fibered / equivariant family equivalence for a `G`-torsor (comment `[0]`):**
   For any group `G`, any additive group `M` with a `G`-action (`DistribMulAction G M`), and
   any `G`-torsor `E` (nonempty with free and transitive `G`-action, modeling the universal cover
   `E → E / G`), evaluation at any basepoint `e₀ : E` gives an additive isomorphism between the
   group of `G`-equivariant sections `{ f : E → M // ∀ (g : G) (e : E), f (g • e) = g • f e }`
   and `M`. Moreover, for any commutative ring `R`, group `G`, `R`-module `M`, and `R[G]`-module
   `N`, prove the induction–restriction (Frobenius reciprocity) adjunction giving a natural
   bijection `((MonoidAlgebra R G) ⊗[R] M →ₗ[MonoidAlgebra R G] N) ≃ (M →ₗ[R] N)` defined by
   `f ↦ (m ↦ f (1 ⊗ₜ m))`.
3. **Specialization to `ℤ[G]` (abelian groups with `G`-action, comment `[0]`):**
   Specializing `R = ℤ`, the category `ModuleCat.{u} (MonoidAlgebra ℤ G)` is equivalent to
   `CategoryTheory.SingleObj G ⥤ AddCommGrpCat.{u}`, matching Waldhausen's passage from the
   sphere spectrum `𝕊[ΩX]` to `ℤ[ΩX]` (abelian groups with `ΩX`-action).

Conventions:
- Uses `CategoryTheory.SingleObj`, `ModuleCat`, `AddCommGrpCat`, `MonoidAlgebra`,
  `TensorProduct`, and `DistribMulAction` from Mathlib.

What is not stated:
- Sphere spectra `𝕊[ΩX]`, topological loop spaces `ΩX`, Waldhausen `S_•`-construction,
  Dold–Kan equivalence for simplicial abelian groups, and higher algebraic `K`-groups `K_i`
  (`i ≥ 1`) are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_195649

universe u

open CategoryTheory

/-- The additive subgroup of `G`-equivariant maps `E → M`. -/
def EquivariantMaps (G E M : Type u) [Group G] [AddCommGroup M] [DistribMulAction G M]
    [MulAction G E] : AddSubgroup (E → M) where
  carrier := { f : E → M | ∀ (g : G) (e : E), f (g • e) = g • f e }
  add_mem' := fun hf hg g e => by simp [hf g e, hg g e, smul_add]
  zero_mem' := fun _ _ => by simp
  neg_mem' := fun hf g e => by simp [hf g e, smul_neg]

/-- Equivalence between `R[G]`-modules and functors `SingleObj G ⥤ ModuleCat R` (families over `BG`). -/
theorem main : (∀ (R G : Type u) [CommRing R] [Group G], Nonempty (ModuleCat.{u} (MonoidAlgebra R G) ≌ (SingleObj G ⥤ ModuleCat.{u} R))) ∧ (∀ (G : Type u) [Group G], Nonempty (ModuleCat.{u} (MonoidAlgebra ℤ G) ≌ (SingleObj G ⥤ AddCommGrpCat.{u}))) ∧ (∀ (R G M N : Type u) [CommRing R] [Group G] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module (MonoidAlgebra R G) N], letI : Module R N := Module.compHom N (algebraMap R (MonoidAlgebra R G)); ∃ e : (TensorProduct R (MonoidAlgebra R G) M →ₗ[MonoidAlgebra R G] N) ≃ (M →ₗ[R] N), ∀ f m, e f m = f (TensorProduct.tmul R (1 : MonoidAlgebra R G) m)) ∧ (∀ (G E M : Type u) [Group G] [AddCommGroup M] [DistribMulAction G M] [MulAction G E] (e₀ : E), (∀ e : E, ∃! g : G, g • e₀ = e) → Nonempty (EquivariantMaps G E M ≃+ M)) := by sorry

end OMA.S_mo_195649
