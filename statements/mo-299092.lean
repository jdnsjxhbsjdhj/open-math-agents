/-
Finite-group averaging idempotent, rational invariant/coinvariant splitting, and char-p failure

Source: https://mathoverflow.net/questions/299092
The question asks whether for a finite group G acting on a smooth scheme X
over k (with categorical quotient X/G), the canonical map M(X)_G -> M(X/G)
in Voevodsky's triangulated category of motives DM(k, Lambda) is an isomorphism.
A comment notes that this requires Lambda to contain Q (e.g., for X = pt,
the cohomology of BG differs from the cohomology of pt when |G| is not invertible
in Lambda).

We formalize the exact representation-theoretic mechanism governing rational vs
positive-characteristic group quotients:
1. Rational splitting (universal for finite groups G and Q-representations):
   For any finite group G acting Q-linearly on a Q-vector space V, the Reynolds
   averaging operator e_G(v) = (|G|⁻¹ : Q) • ∑ g : G, g • v satisfies:
   - G-equivariance: e_G(h • v) = e_G(v) and h • e_G(v) = e_G(v);
   - idempotence: e_G(e_G(v)) = e_G(v);
   - image equals invariants V^G = {v | ∀ g : G, g • v = v};
   - kernel equals the augmentation/coinvariant relation submodule
     span_Q {g • v - v | g : G, v : V};
   - canonical direct-sum splitting V ≃ₗ[Q] V^G × ker(e_G) and hence
     canonical isomorphism V_G := V / span_Q {g • v - v} ≃ₗ[Q] V^G
     (coinvariants isomorphic to invariants, the algebraic core of M(X)_G ≅ M(X/G)
     with Q-coefficients).
2. Characteristic-p failure (explicit counterexample for G = Z/2Z over F_2):
   Let G = ZMod 2 act on V = ZMod 2 × ZMod 2 by swapping coordinates
   (0 acts as id, 1 acts as Prod.swap). Then:
   - the action is genuinely nontrivial (1 • (1, 0) = (0, 1) ≠ (1, 0));
   - the invariant subspace V^G is the 1-dimensional diagonal {(a, a)};
   - the coinvariant relation submodule I = span {g • v - v} equals V^G
     (unlike char 0 where V^G ∩ I = 0!), so the canonical map
     V^G -> V_G = V / I is NOT injective (its image is 0, while V^G ≠ 0);
   - V^G admits NO G-invariant linear complement in V (Maschke's theorem fails
     for p = |G| = 2).

Not formalized: constructing Voevodsky's triangulated category DM(k, Lambda)
or the homotopy quotient M(X)_G of a scheme motive.

Conventions: Explicit universes u, v; linear group actions via DistribMulAction
and SMulCommClass over a field.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_299092

universe u v w

/-- The fixed-point (invariant) submodule V^G of a linear G-action over k. -/
def invSubmodule (k : Type u) (G : Type v) (V : Type w) [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V] : Submodule k V where
  carrier := {v : V | ∀ g : G, g • v = v}
  zero_mem' g := smul_zero g
  add_mem' ha hb g := by rw [smul_add, ha g, hb g]
  smul_mem' c _ ha g := by rw [smul_comm, ha g]

/-- The augmentation relation submodule span_k {g • v - v} defining coinvariants V_G = V / I. -/
def augSubmodule (k : Type u) (G : Type v) (V : Type w) [CommRing k] [Group G]
    [AddCommGroup V] [Module k V] [DistribMulAction G V] : Submodule k V :=
  Submodule.span k {w : V | ∃ (g : G) (v : V), w = g • v - v}

/-- The Reynolds averaging operator e_G(v) = |G|⁻¹ • ∑ g, g • v over Q. -/
noncomputable def reynolds (G : Type v) (V : Type w) [Group G] [Fintype G]
    [AddCommGroup V] [Module ℚ V] [DistribMulAction G V] [SMulCommClass G ℚ V] : V →ₗ[ℚ] V where
  toFun v := ((Fintype.card G : ℚ)⁻¹) • ∑ g : G, g • v
  map_add' u v := by
    simp only [smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply]
    have h : ∑ g : G, g • (c • v) = c • ∑ g : G, g • v := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl; intro g _
      exact smul_comm g c v
    rw [h, smul_comm]

/-- Swap action of additive ZMod 2 (as Multiplicative (ZMod 2)) on ZMod 2 × ZMod 2. -/
def swapAct (g : Multiplicative (ZMod 2)) (v : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if Multiplicative.toAdd g = 0 then v else (v.2, v.1)

theorem main : (∀ (G : Type v) (V : Type w) [Group G] [Fintype G] [AddCommGroup V] [Module ℚ V] [DistribMulAction G V] [SMulCommClass G ℚ V], (∀ (h : G) (v : V), reynolds G V (h • v) = reynolds G V v) ∧ (∀ (h : G) (v : V), h • reynolds G V v = reynolds G V v) ∧ (∀ v : V, reynolds G V (reynolds G V v) = reynolds G V v) ∧ LinearMap.range (reynolds G V) = invSubmodule ℚ G V ∧ LinearMap.ker (reynolds G V) = augSubmodule ℚ G V ∧ Nonempty (V ≃ₗ[ℚ] (invSubmodule ℚ G V × LinearMap.ker (reynolds G V))) ∧ Nonempty ((V ⧸ augSubmodule ℚ G V) ≃ₗ[ℚ] invSubmodule ℚ G V) ∧ invSubmodule ℚ G V ⊓ augSubmodule ℚ G V = ⊥) ∧ (∃ inst : DistribMulAction (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2), ∃ hcomm : @SMulCommClass (Multiplicative (ZMod 2)) (ZMod 2) (ZMod 2 × ZMod 2) inst.toSMul _, (∀ g v, inst.smul g v = swapAct g v) ∧ swapAct (Multiplicative.ofAdd 1) (1, 0) = (0, 1) ∧ @invSubmodule (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2) _ _ _ _ inst hcomm = @augSubmodule (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2) _ _ _ _ inst ∧ @invSubmodule (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2) _ _ _ _ inst hcomm ≠ ⊥ ∧ ¬ Function.Injective ((Submodule.mkQ (@augSubmodule (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2) _ _ _ _ inst)).comp (@invSubmodule (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2) _ _ _ _ inst hcomm).subtype) ∧ ¬ ∃ W : Submodule (ZMod 2) (ZMod 2 × ZMod 2), (∀ g : Multiplicative (ZMod 2), ∀ w ∈ W, inst.smul g w ∈ W) ∧ IsCompl (@invSubmodule (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2 × ZMod 2) _ _ _ _ inst hcomm) W) := by sorry

end OMA.S_mo_299092
