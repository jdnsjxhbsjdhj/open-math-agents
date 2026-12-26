/-
Intersection homology of orbifolds in char 0: Reynolds projector and exactness of (-)^G

Source: https://mathoverflow.net/questions/410253
The question asks about intersection homology of orbifolds. A comment notes
that with characteristic-0 coefficients, intersection homology of orbifolds
agrees with ordinary cohomology (reflecting the fact that finite quotient
singularities are rational homology manifolds via G-invariant averaging).

We formalize the exact representation-theoretic and homological theorem
behind characteristic-0 orbifold cohomology H^*(U/G, k) ≅ H^*(U, k)^G and
its failure in positive characteristic dividing |G|:
1. Reynolds averaging projector (whenever (|G| : k) ≠ 0, e.g. char k = 0):
   For any finite group G acting k-linearly on a module V, define
   reynolds G V v = (|G| : k)⁻¹ • ∑ g : G, g • v.
   Prove:
   - reynolds maps V into the invariant submodule V^G = {v | ∀ g, g • v = v};
   - reynolds fixes every invariant element (left inverse to inclusion ι : V^G ↪ V);
   - reynolds is an idempotent projector (reynolds ∘ reynolds = reynolds);
   - Direct-sum splitting: V ≃ₗ[k] (V^G × ker reynolds)!
2. Exactness of taking G-invariants when (|G| : k) ≠ 0 (Maschke/averaging):
   For any G-equivariant surjective k-linear map f : V ->ₗ[k] W, the induced
   map on invariants f|_{V^G} : V^G ->ₗ[k] W^G is STILL surjective!
   (Hence (-)^G preserves cohomology: H^*(C^•)^G ≅ H^*((C^•)^G)!)
3. Sharpness counterexample in characteristic 2 (|G| = 2 = 0 in F_2):
   Let G = Multiplicative (ZMod 2) act on V = F_2 × F_2 by swapping coordinates
   and trivially on W = F_2. The G-equivariant sum map s(a, b) = a + b is
   surjective, yet vanishes identically on V^G = {(a, a)}, so V^G -> W^G is
   NOT surjective!

Not formalized: constructing perverse sheaves or proving Goresky-MacPherson
axioms for IC on general quotient varieties U/G.

Conventions: Explicit universes u, v; invariants via Submodule k V;
char-0/coprime condition via (Fintype.card G : k) ≠ 0.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_410253

universe u v

/-- Submodule of G-invariant elements V^G = {v ∈ V | ∀ g : G, g • v = v}. -/
def invSub (k : Type u) [Field k] (G : Type u) [Group G]
    (V : Type v) [AddCommGroup V] [Module k V] [DistribMulAction G V]
    [SMulCommClass G k V] : Submodule k V where
  carrier := {v | ∀ g : G, g • v = v}
  zero_mem' g := smul_zero g
  add_mem' ha hb g := by rw [smul_add, ha g, hb g]
  smul_mem' c v hv g := by rw [smul_comm, hv g]

/-- Reynolds averaging operator R(v) = |G|⁻¹ • ∑_{g ∈ G} g • v. -/
noncomputable def reynolds (k : Type u) [Field k] (G : Type u) [Group G] [Fintype G]
    (V : Type v) [AddCommGroup V] [Module k V] [DistribMulAction G V]
    [SMulCommClass G k V] : V →ₗ[k] V where
  toFun v := (Fintype.card G : k)⁻¹ • ∑ g : G, g • v
  map_add' u v := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_comm _ c v, ← Finset.smul_sum, smul_comm _ c]

/-- Swap action of Multiplicative (ZMod 2) on ZMod 2 × ZMod 2. -/
def swapF2 (g : Multiplicative (ZMod 2)) (p : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  if Multiplicative.toAdd g = 0 then p else (p.2, p.1)

/-- G-equivariant sum map (a, b) ↦ a + b from ZMod 2 × ZMod 2 to ZMod 2. -/
def sumF2 (p : ZMod 2 × ZMod 2) : ZMod 2 := p.1 + p.2

theorem main : (∀ (k : Type u) [Field k] (G : Type u) [Group G] [Fintype G] (V : Type v) [AddCommGroup V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V], (Fintype.card G : k) ≠ 0 → (∀ v : V, reynolds k G V v ∈ invSub k G V) ∧ (∀ v ∈ invSub k G V, reynolds k G V v = v) ∧ (reynolds k G V).comp (reynolds k G V) = reynolds k G V ∧ Nonempty (V ≃ₗ[k] (invSub k G V × LinearMap.ker (reynolds k G V)))) ∧ (∀ (k : Type u) [Field k] (G : Type u) [Group G] [Fintype G] (V W : Type v) [AddCommGroup V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V] [AddCommGroup W] [Module k W] [DistribMulAction G W] [SMulCommClass G k W] (f : V →ₗ[k] W), (Fintype.card G : k) ≠ 0 → (∀ (g : G) (v : V), f (g • v) = g • f v) → Function.Surjective f → ∀ w ∈ invSub k G W, ∃ v ∈ invSub k G V, f v = w) ∧ ((∀ (g : Multiplicative (ZMod 2)) (p : ZMod 2 × ZMod 2), sumF2 (swapF2 g p) = sumF2 p) ∧ Function.Surjective sumF2 ∧ (∀ p : ZMod 2 × ZMod 2, (∀ g : Multiplicative (ZMod 2), swapF2 g p = p) → sumF2 p = 0) ∧ ¬ (∃ p : ZMod 2 × ZMod 2, (∀ g : Multiplicative (ZMod 2), swapF2 g p = p) ∧ sumF2 p = 1)) := by sorry

end OMA.S_mo_410253
