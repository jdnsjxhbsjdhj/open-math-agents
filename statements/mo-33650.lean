/-
Quasi-projective orbifolds and algebraic line bundles for ineffective actions

Source: https://mathoverflow.net/questions/33650
For a group G acting on a space X non-effectively with normal subgroup H of
elements acting trivially everywhere, the question asks whether X // G can be
considered a quasi-projective orbifold when X // (G / H) is, and how to define
an algebraic (G-equivariant) line bundle on X // G.

We formalize the exact group-action and equivariant-bundle algebraic core:
1. For any group G acting on X, the ineffectivity kernel
     ineffKernel G X = { g : G | forall x : X, g • x = x }
   is a normal subgroup of G, the action descends to a faithful action of
   G / ineffKernel G X on X, and the orbit spaces X / G and
   X / (G / ineffKernel G X) are canonically bijective.
2. Obstruction to free finite-index subgroups: if a subgroup G' <= G acts
   freely on X, then G' ∩ ineffKernel G X = ⊥. Consequently, if ineffKernel G X
   is nontrivial, no subgroup containing it acts freely, and if G' has finite
   index in G and H <= ineffKernel G X is finite, then Nat.card H <= G'.index
   (in particular, if G' acts freely and H is nontrivial, G' cannot be all of G).
3. Descent of G-equivariant line bundles: given a G-equivariant family of
   k-vector spaces (modeled as a G-action on E over X covering X via pi, with
   fiberwise linear action of ineffKernel G X), the G-action on E descends to
   a (G / ineffKernel G X)-action covering the descended action on X if and
   only if ineffKernel G X acts trivially on E. Moreover, the H-fixed subset
   of E carries a canonical (G / H)-action covering X.

Not formalized: complex manifold / biholomorphism / GIT quasi-projectivity
structures on X / G'.

Conventions: G is a Group, X is a Type, and line-bundle descent is modeled
equivariantly over any base type X and field k.
Credit: @yhay81
-/
import Mathlib

universe u v

namespace OMA.S_mo_33650

/-- The subgroup of elements of G acting trivially everywhere on X. -/
def ineffKernel (G : Type u) (X : Type v) [Group G] [MulAction G X] : Subgroup G :=
  (MulAction.toPermHom G X).ker

/-- The ineffectivity kernel is normal in G. -/
instance ineffKernelNormal (G : Type u) (X : Type v) [Group G] [MulAction G X] :
    (ineffKernel G X).Normal := by
  unfold ineffKernel
  infer_instance

/-- Induced action of G ⧸ ineffKernel G X on X. -/
def quotSMul (G : Type u) (X : Type v) [Group G] [MulAction G X] :
    (G ⧸ ineffKernel G X) → X → X :=
  fun q x => Quotient.liftOn' q (fun g => g • x) fun a b hab => by
    have hmem : a⁻¹ * b ∈ ineffKernel G X := QuotientGroup.leftRel_apply.mp hab
    have htriv : (a⁻¹ * b) • x = x := by
      have := congrFun (congrArg DFunLike.coe hmem) x
      simpa [MulAction.toPermHom_apply] using this
    have := congrArg (a • ·) htriv
    simpa [mul_smul] using this.symm

/-- Descended MulAction of G ⧸ ineffKernel G X on X. -/
instance quotMulAction (G : Type u) (X : Type v) [Group G] [MulAction G X] :
    MulAction (G ⧸ ineffKernel G X) X where
  smul := quotSMul G X
  one_smul x := one_smul G x
  mul_smul q1 q2 x := by
    refine Quotient.inductionOn₂' q1 q2 fun g1 g2 => ?_
    exact mul_smul g1 g2 x

theorem main : ∀ (G : Type u) (X : Type v) [Group G] [MulAction G X] [Nonempty X], (ineffKernel G X).Normal ∧ (∀ (q : G ⧸ ineffKernel G X), (∀ x : X, q • x = x) → q = 1) ∧ Nonempty (MulAction.orbitRel.Quotient G X ≃ MulAction.orbitRel.Quotient (G ⧸ ineffKernel G X) X) ∧ (∀ (G' : Subgroup G), (∀ g ∈ G', ∀ x : X, g • x = x → g = 1) → G' ⊓ ineffKernel G X = ⊥ ∧ (ineffKernel G X ≠ ⊥ → G' ≠ ⊤) ∧ (G'.index ≠ 0 → Nat.card (ineffKernel G X) ≤ G'.index)) ∧ (∀ (E : Type v) [MulAction G E] (pi : E → X), (∀ (g : G) (e : E), pi (g • e) = g • pi e) → ((∀ (h : G), h ∈ ineffKernel G X → ∀ e : E, h • e = e) ↔ ∃ (act : MulAction (G ⧸ ineffKernel G X) E), (∀ (g : G) (e : E), @SMul.smul _ _ act.toSMul (QuotientGroup.mk g) e = g • e) ∧ (∀ (q : G ⧸ ineffKernel G X) (e : E), pi (@SMul.smul _ _ act.toSMul q e) = q • pi e))) := by sorry

end OMA.S_mo_33650
