import Mathlib

/-!
# Full-Faithfulness Criterion for $D(\mathrm{Mod}_A) \to D(\mathrm{Mod}_{A^\triangleright})$ (MO 498370)

Source: https://mathoverflow.net/q/498370
Claim location: Question body (asking when the functor $D(\mathrm{Mod}_A) \to D(A)$ induced by
the fully faithful exact inclusion $i : \mathrm{Mod}_A \hookrightarrow \mathrm{Mod}_{A^\triangleright}$
with left adjoint $L : \mathrm{Mod}_{A^\triangleright} \to \mathrm{Mod}_A$ is an equivalence,
noting that the critical condition is full faithfulness on `Ext` / derived categories).

Let $\mathcal{A}, \mathcal{B}$ be abelian categories with enough projectives and small `Ext`
groups (`[HasExt.{v₁} 𝒜] [HasExt.{v₂} ℬ]`, `[EnoughProjectives 𝒜] [EnoughProjectives ℬ]`),
and let $i : \mathcal{A} \⥤ \mathcal{B}$ be a fully faithful exact additive functor admitting
a left adjoint $L : \mathcal{B} \⥤ \mathcal{A}$ (`adj : L ⊣ i`). Since `i` is exact, `L`
preserves projective objects; since `i` is fully faithful, `L ∘ i ≅ 1_𝒜`.

This formalizes:
1. **Exact three-way `iff` criterion for `Ext`-full-faithfulness (the abelian heart of
   $D(\mathrm{Mod}_A) \hookrightarrow D(\mathrm{Mod}_{A^\triangleright})$ being fully faithful):**
   The following are equivalent:
   (a) For all `X, Y : 𝒜` and all `n : ℕ`, `i.mapExtAddHom X Y n : Ext X Y n →+ Ext (i.obj X) (i.obj Y) n`
       is bijective.
   (b) For every projective object `P : 𝒜`, every `Y : 𝒜`, and every `k : ℕ`,
       `Subsingleton (Ext (i.obj P) (i.obj Y) (k + 1))`.
   (c) For every projective object `P : 𝒜`, every projective resolution `Q : ProjectiveResolution (i.obj P)`
       in `ℬ`, and every `k : ℕ`, the `(k + 1)`-st homology of `L(Q)` vanishes
       (`IsZero (((L.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex).homology (k + 1))`),
       i.e. all higher left derived functors $L_{k+1}(i(P))$ vanish.
   *(Proof of `(b) → (c)` applies the Yoneda test object `Y := cokernel (d_{k+2})` directly
   to the projective chain complex `L(Q)`.)*
2. **Failure of full faithfulness in general:**
   For `𝒜 = ModuleCat.{0} (ZMod 2)`, `ℬ = ModuleCat.{0} ℤ`, and
   `i = ModuleCat.restrictScalars (Int.castRingHom (ZMod 2))` (fully faithful and exact),
   `ZMod 2` is projective in `𝒜`, yet for every projective resolution `Q` of `i(ZMod 2)` in `ℬ`,
   the first homology `H₁(Q ⊗_ℤ ZMod 2) = Tor₁^ℤ(ZMod 2, ZMod 2)` is nontrivial (and hence
   `Ext¹_ℬ(i(ZMod 2), i(ZMod 2))` is nontrivial while `Ext¹_𝒜(ZMod 2, ZMod 2) = 0`).

Note: This formalizes the exact abelian/derived-functor full-faithfulness criterion underlying
MO 498370 and an abelian counterexample; it does not formalize light condensed mathematics,
gaseous rings, or unbounded derived categories of analytic rings.

Credit: @yhay81
-/

universe v₁ v₂ u₁ u₂

namespace OMA.S_mo_498370

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

theorem main : (∀ (A : Type u₁) [Category.{v₁} A] [Abelian A] [EnoughProjectives A] [HasExt.{v₁} A] (B : Type u₂) [Category.{v₂} B] [Abelian B] [EnoughProjectives B] [HasExt.{v₂} B] (i : A ⥤ B) [i.Additive] [i.Full] [i.Faithful] [PreservesFiniteLimits i] [PreservesFiniteColimits i] (L : B ⥤ A) [L.PreservesZeroMorphisms] (adj : L ⊣ i), ((∀ (X Y : A) (n : ℕ), Function.Bijective (i.mapExtAddHom X Y n)) ↔ (∀ (P : A) [Projective P] (Y : A) (k : ℕ), Subsingleton (Ext (i.obj P) (i.obj Y) (k + 1)))) ∧ ((∀ (P : A) [Projective P] (Y : A) (k : ℕ), Subsingleton (Ext (i.obj P) (i.obj Y) (k + 1))) ↔ (∀ (P : A) [Projective P] (Q : ProjectiveResolution (i.obj P)) (k : ℕ), IsZero (((L.mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex).homology (k + 1))))) ∧ (let M : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ZMod 2); ∀ (Q : ProjectiveResolution M), ¬ IsZero ((((ModuleCat.extendScalars (Int.castRingHom (ZMod 2))).mapHomologicalComplex (ComplexShape.down ℕ)).obj Q.complex).homology 1)) := by sorry

end OMA.S_mo_498370
