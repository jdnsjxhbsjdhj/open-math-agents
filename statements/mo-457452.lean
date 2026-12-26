import Mathlib

/-!
# A sharp bound for an area-bisecting Cheeger minimizer on a two-sphere

Source: https://mathoverflow.net/questions/457452
Credit: @bUbUsHeD
-/

noncomputable section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace OMA.S_mo_457452

abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

abbrev SmoothMetric := ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
  (fun x : Sphere ↦ TangentSpace (𝓡 2) x)

/-- Equip the sphere with the intrinsic path distance of the given metric tensor. -/
abbrev intrinsicMetric (g : SmoothMetric) : PseudoEMetricSpace Sphere :=
  letI : RiemannianBundle (fun x : Sphere ↦ TangentSpace (𝓡 2) x) :=
    ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
  PseudoEMetricSpace.ofRiemannianMetric (𝓡 2) Sphere

/-- The two regions are exactly the connected components of the complement of
a closed curve. Recording them in either order gives the same ratio. -/
structure Cut where
  curve : C(unitInterval, Sphere)
  closed : curve 0 = curve 1
  left : Set Sphere
  right : Set Sphere
  left_open : IsOpen left
  right_open : IsOpen right
  left_connected : IsConnected left
  right_connected : IsConnected right
  disjoint : Disjoint left right
  cover : left ∪ right = (Set.range curve)ᶜ

/-- Length counts all traversals of the parametrized closed curve. -/
def length (g : SmoothMetric) (c : Cut) : ℝ≥0∞ :=
  letI : PseudoEMetricSpace Sphere := intrinsicMetric g
  eVariationOn (fun t ↦ c.curve t) Set.univ

/-- Riemannian surface area is normalized two-dimensional Hausdorff measure
for the intrinsic distance. Mathlib uses diameter squared as its covering cost,
so the normalization for area is the area of a Euclidean disk of diameter one. -/
def area (g : SmoothMetric) (s : Set Sphere) : ℝ≥0∞ :=
  letI : PseudoEMetricSpace Sphere := intrinsicMetric g
  letI : MeasurableSpace Sphere := borel Sphere
  letI : BorelSpace Sphere := ⟨rfl⟩
  ENNReal.ofReal (Real.pi / 4) * Measure.hausdorffMeasure 2 s

def ratio (g : SmoothMetric) (c : Cut) : ℝ≥0∞ :=
  length g c / min (area g c.left) (area g c.right)

def cheeger (g : SmoothMetric) : ℝ≥0∞ := ⨅ c : Cut, ratio g c

/-- The explicitly labelled conjecture assumes an equal-area curve attaining
the Cheeger infimum. Its conclusion uses the total area of the metric sphere. -/
theorem main : ∀ (g : SmoothMetric) (c : Cut),
    ratio g c = cheeger g → area g c.left = area g c.right →
    cheeger g ≤ ENNReal.ofReal (2 * Real.sqrt (Real.pi / (area g Set.univ).toReal)) := by
  sorry

end OMA.S_mo_457452
