import Mathlib

/-!
# Higher Holonomies for Higher Local Systems

Source: https://mathoverflow.net/questions/106896

Formalization of the equivariant frame-bundle descent and the direct (cobordism-
hypothesis-free) 1-dimensional holonomy construction for `O(1)`-equivariant
`Vect_k`-valued local systems on `S¹`:
1. Frame-bundle trivialization & equivariant pullback: for any group `G` (e.g.
   `O(n)`), any `G`-action on `Y` (modeling `C^~`), and any base `M`, evaluation
   at `1 ∈ G` gives a canonical bijection `Hom_G(M × G, Y) ≃ (M → Y)` which is
   natural with respect to `G`-equivariant bundle maps `(f, α) : M × G → X × G`.
2. Direct 1-dimensional holonomy `hol(V, ρ) = tr(ρ) ∈ k = Ω¹(Vect_k)`:
   - Gauge invariance under isomorphism of local systems `e : V ≃ₗ[k] W`;
   - Invariance under the `O(1)` duality involution `(V, ρ) ↦ (V*, ρ*)`;
   - `O(1)`-equivariant orientation-reversal invariance: if `ρ ∈ GL(V)` preserves
     a nondegenerate bilinear form `B : V →ₗ[k] V →ₗ[k] k`, then
     `hol(V, ρ⁻¹) = hol(V, ρ)`;
   - Symmetric monoidal TQFT functoriality: multiplicativity under tensor
     product, additivity under direct sum, and `hol(V, id_V) = finrank k V`.
-/

namespace OMA.S_mo_106896

open scoped TensorProduct

/-- The type of `G`-equivariant maps from a trivial principal `G`-bundle `M × G`
    (with right/left `G`-action on the fiber) to a `G`-set `Y`. -/
structure EquivBundleMap (G M Y : Type*) [Group G] [MulAction G Y] where
  toFun : M × G → Y
  map_smul' : ∀ (g h : G) (m : M), toFun (m, g * h) = g • toFun (m, h)

/-- A `G`-equivariant bundle morphism `M × G → X × G` covering `f : M → X`
    with gauge transition `α : M → G`. -/
def bundleMorphism {G M X : Type*} [Group G] (f : M → X) (α : M → G) : M × G → X × G :=
  fun p => (f p.1, p.2 * α p.1)

/-- Pullback of an equivariant map along a `G`-equivariant bundle morphism `(f, α)`. -/
def pullbackEquivMap {G M X Y : Type*} [Group G] [MulAction G Y]
    (f : M → X) (α : M → G) (E : EquivBundleMap G X Y) : EquivBundleMap G M Y where
  toFun p := E.toFun (bundleMorphism f α p)
  map_smul' g h m := by
    dsimp only [bundleMorphism]
    rw [mul_assoc]
    exact E.map_smul' g (h * α m) (f m)

/-- Evaluation at the canonical identity section `m ↦ (m, 1)`. -/
def evalAtOne {G M Y : Type*} [Group G] [MulAction G Y]
    (E : EquivBundleMap G M Y) : M → Y :=
  fun m => E.toFun (m, 1)

/-- Direct 1-dimensional holonomy `hol_{S¹}(V, ρ) ∈ k = Ω¹(Vect_k)` of a local system
    `(V, ρ)` on `S¹` via the categorical trace. -/
noncomputable def holS1 (k : Type*) [Field k] (V : Type*) [AddCommGroup V] [Module k V]
    (ρ : V →ₗ[k] V) : k :=
  LinearMap.trace k V ρ

theorem main :
    -- (1) Canonical bijection Hom_G(M × G, Y) ≃ (M → Y) and naturality under (f, α)-pullback.
    (∀ {G M Y : Type*} [Group G] [MulAction G Y],
      Function.Bijective (evalAtOne (G := G) (M := M) (Y := Y))) ∧
    (∀ {G M X Y : Type*} [Group G] [MulAction G Y]
      (f : M → X) (α : M → G) (E : EquivBundleMap G X Y) (m : M),
      evalAtOne (pullbackEquivMap f α E) m = α m • evalAtOne E (f m)) ∧
    -- (2) Gauge invariance of 1D holonomy under local-system isomorphisms.
    (∀ {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      (e : V ≃ₗ[k] W) (ρ : V →ₗ[k] V),
      holS1 k W (e.toLinearMap.comp (ρ.comp e.symm.toLinearMap)) = holS1 k V ρ) ∧
    -- (3) Duality invariance under the O(1)-action (V, ρ) ↦ (V*, ρ*).
    (∀ {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (ρ : V →ₗ[k] V),
      holS1 k (Module.Dual k V) ρ.dualMap = holS1 k V ρ) ∧
    -- (4) O(1)-equivariant orientation-reversal invariance: preserving a nondegenerate
    --     bilinear form B forces hol(V, ρ⁻¹) = hol(V, ρ).
    (∀ {k V : Type*} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (B : V →ₗ[k] Module.Dual k V) (_hB : Function.Bijective B)
      (ρ : V ≃ₗ[k] V) (_hpres : ∀ u v : V, B (ρ u) (ρ v) = B u v),
      holS1 k V ρ.symm.toLinearMap = holS1 k V ρ.toLinearMap) ∧
    -- (5) Monoidal TQFT properties: tensor multiplicativity, direct-sum additivity, and dimension.
    (∀ {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
      [FiniteDimensional k V] [FiniteDimensional k W]
      (ρV : V →ₗ[k] V) (ρW : W →ₗ[k] W),
      holS1 k (V ⊗[k] W) (TensorProduct.map ρV ρW) = holS1 k V ρV * holS1 k W ρW ∧
      holS1 k (V × W) (ρV.prodMap ρW) = holS1 k V ρV + holS1 k W ρW ∧
      holS1 k V LinearMap.id = (Module.finrank k V : k)) := by
  sorry

end OMA.S_mo_106896
