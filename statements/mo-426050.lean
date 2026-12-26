import Mathlib

/-!
# Topological group rings: compactness, augmentation ideals, units and normalizers

Source: https://mathoverflow.net/questions/426050
Credit: @Kay0k1

The post asks what is known if the coefficient ring R of a group ring R[G] is a topological ring: what happens to the augmentation
ideal and to the group of units, and what can be said about compactness.  main settles the basic case.

R is a nontrivial Hausdorff topological ring and G is a group without topology.  The coefficient topology on R[G] is the topology of
convergence of each coefficient.  It is the topology induced from the product topology on functions from G to R.
1. R[G] with the coefficient topology is a topological ring if and only if G is finite.
2. The augmentation ideal is closed in the coefficient topology if and only if G is finite.  If G is infinite it is dense.
3. Let τ be any topology on R[G] for which all coefficients are continuous functions.  If R[G] is compact for τ, then R is compact and
   G is finite.  So compact group rings exist only for finite groups, for all reasonable topologies.
4. If R is compact and G is finite, then R[G] is compact, the group of units U of R[G] is compact, and the normalizer of G in U,
   the group which occurs in the normalizer problem, is compact.
-/

namespace OMA.S_mo_426050

/-- The topology of convergence of each coefficient. -/
def coeffTopology (R G : Type) [Ring R] [TopologicalSpace R] : TopologicalSpace (MonoidAlgebra R G) :=
  TopologicalSpace.induced (fun (x : MonoidAlgebra R G) (g : G) => x.coeff g) inferInstance

/-- The augmentation ideal: the sum of the coefficients is 0. -/
def augmentationIdeal (R G : Type) [Ring R] : Set (MonoidAlgebra R G) :=
  {x | (x.coeff.sum fun _ r => r) = 0}

/-- The normalizer of G in the group of units of R[G]. -/
def unitNormalizer (R G : Type) [Ring R] [Group G] : Set (MonoidAlgebra R G)ˣ :=
  {u | ∀ g : G, (∃ h : G, (u : MonoidAlgebra R G) * MonoidAlgebra.of R G g * ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G) =
      MonoidAlgebra.of R G h) ∧
    ∃ h : G, ((u⁻¹ : (MonoidAlgebra R G)ˣ) : MonoidAlgebra R G) * MonoidAlgebra.of R G g * (u : MonoidAlgebra R G) =
      MonoidAlgebra.of R G h}

theorem main :
    ∀ (R G : Type) [Ring R] [Nontrivial R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] [Group G],
      (@IsTopologicalRing (MonoidAlgebra R G) (coeffTopology R G) _ ↔ Finite G) ∧
      (@IsClosed _ (coeffTopology R G) (augmentationIdeal R G) ↔ Finite G) ∧
      (Infinite G → @Dense _ (coeffTopology R G) (augmentationIdeal R G)) ∧
      (∀ τ : TopologicalSpace (MonoidAlgebra R G), (∀ g : G, @Continuous _ _ τ _ fun x : MonoidAlgebra R G => x.coeff g) →
        @CompactSpace _ τ → CompactSpace R ∧ Finite G) ∧
      (CompactSpace R → Finite G → letI := coeffTopology R G
        CompactSpace (MonoidAlgebra R G) ∧ CompactSpace (MonoidAlgebra R G)ˣ ∧ IsCompact (unitNormalizer R G)) := by
  sorry

end OMA.S_mo_426050
