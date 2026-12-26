import Mathlib

/- Gromov-Hausdorff compactifications of moduli of Kaehler manifolds of negative constant scalar curvature. The theorem treats the closure of the moduli space inside the Gromov-Hausdorff space of compact metric spaces and gives two obstructions to its being a compact complex (Moishezon) space. First, a family with compact closure has bounded diameter. Second, for a compact hyperbolic surface S the products of S with the flat tori of periods a and 1/a form a family of compact Kaehler surfaces of constant negative scalar curvature and constant volume (locally isometric to the product of the hyperbolic plane and the flat plane, with torus factor of area one) that lies in no compact subset. Third, the Gromov-Hausdorff class forgets the complex structure: there is an elliptic curve that is not isomorphic to its complex conjugate although the two flat tori, and their products with any S, are isometric. So noncollapsed or pointed limits that remember the complex structure are needed. The scalar curvature family has Kodaira dimension one; Kaehler-Einstein manifolds of general type are covered only by the first clause. -/
namespace OMA.S_mo_275930

open GromovHausdorff

/-- Every point x of X has a ball that some map f carries isometrically onto a ball of Y. -/
def LocallyIsometric (X Y : Type) [MetricSpace X] [MetricSpace Y] : Prop :=
  ∀ x : X, ∃ (r : ℝ) (f : X → Y), 0 < r ∧
    (∀ p ∈ Metric.ball x r, ∀ q ∈ Metric.ball x r, dist (f p) (f q) = dist p q) ∧
    Metric.ball (f x) r ⊆ f '' Metric.ball x r

/-- Riemannian product metric on a product. -/
abbrev RProd (X Y : Type) : Type := WithLp 2 (X × Y)

instance (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y] :
    CompactSpace (RProd X Y) := (WithLp.homeomorphProd 2 X Y).symm.compactSpace

instance (X Y : Type) [Nonempty X] [Nonempty Y] : Nonempty (RProd X Y) :=
  ⟨WithLp.toLp 2 (Classical.arbitrary X, Classical.arbitrary Y)⟩

/-- The flat torus with periods a and 1/a. -/
abbrev Torus (a : ℝ) : Type := RProd (AddCircle a) (AddCircle a⁻¹)

/-- The complex conjugate of a lattice in the complex plane. -/
def conjLattice (L : AddSubgroup ℂ) : AddSubgroup ℂ :=
  L.map (starRingEnd ℂ).toAddMonoidHom

theorem main :
    (∀ M : Set GHSpace, IsCompact (closure M) → ∃ D : ℝ, ∀ (X : Type) [MetricSpace X] [CompactSpace X]
      [Nonempty X], toGHSpace X ∈ M → Metric.diam (Set.univ : Set X) ≤ D) ∧
    (∀ (S : Type) [MetricSpace S] [CompactSpace S] [Nonempty S], LocallyIsometric S UpperHalfPlane →
      (∀ (a : ℝ) [Fact (0 < a)] [Fact (0 < a⁻¹)],
        LocallyIsometric (RProd S (Torus a)) (RProd UpperHalfPlane (RProd ℝ ℝ)) ∧
        MeasureTheory.volume (Set.univ : Set (AddCircle a × AddCircle a⁻¹)) = 1) ∧
      ¬ ∃ K : Set GHSpace, IsCompact K ∧ ∀ (a : ℝ) [Fact (0 < a)] [Fact (0 < a⁻¹)],
        toGHSpace (RProd S (Torus a)) ∈ K) ∧
    (∃ t : ℂ, 0 < t.im ∧ ∃ L : AddSubgroup ℂ, L = AddSubgroup.closure {1, t} ∧
      (¬ ∃ c : ℂ, c ≠ 0 ∧ ∀ z, z ∈ L ↔ c * z ∈ conjLattice L) ∧
      Nonempty ((ℂ ⧸ L) ≃ᵢ (ℂ ⧸ conjLattice L)) ∧
      ∀ (S : Type) [MetricSpace S], Nonempty (RProd S (ℂ ⧸ L) ≃ᵢ RProd S (ℂ ⧸ conjLattice L))) := by
  sorry

end OMA.S_mo_275930
