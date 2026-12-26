import Mathlib

/-!
# Which flat projective manifolds are metrizable: the Hopf manifold is not, flat tori are, by every norm

Source: https://mathoverflow.net/questions/395288

The Hopf manifold is the quotient of the punctured space of dimension n + 1 by multiplication by 2. Straight lines give it a flat
projective structure. Part 1: it is compact, and no length metric inducing its topology has the property that all of its
minimizing geodesics are lines of this structure.
Part 2: for a discrete subgroup L of a finite dimensional normed space E, the quotient metric on E/L has the lines as geodesics:
any two points are joined by a minimizing straight segment, and short straight segments are minimizing with their length in E.
-/

namespace OMA.S_mo_395288

/-- The punctured space of dimension n + 1. -/
abbrev Punct (n : ℕ) : Type := {v : EuclideanSpace ℝ (Fin (n + 1)) // v ≠ 0}

/-- Two nonzero vectors are equivalent if they differ by an integer power of 2. -/
def hopfSetoid (n : ℕ) : Setoid (Punct n) where
  r v w := ∃ k : ℤ, (w : EuclideanSpace ℝ (Fin (n + 1))) = (2 : ℝ) ^ k • (v : EuclideanSpace ℝ (Fin (n + 1)))
  iseqv :=
    { refl := fun v => ⟨0, by simp⟩
      symm := fun {v w} ⟨k, h⟩ => ⟨-k, by rw [h, smul_smul, ← zpow_add₀ two_ne_zero]; simp⟩
      trans := fun {u v w} ⟨k, h⟩ ⟨l, h'⟩ => ⟨l + k, by rw [h', h, smul_smul, ← zpow_add₀ two_ne_zero]⟩ }

/-- The Hopf manifold with its quotient topology. -/
def Hopf (n : ℕ) : Type := Quotient (hopfSetoid n)

instance (n : ℕ) : TopologicalSpace (Hopf n) := inferInstanceAs (TopologicalSpace (Quotient (hopfSetoid n)))

def proj {n : ℕ} (v : Punct n) : Hopf n := Quotient.mk (hopfSetoid n) v

/-- A curve in the Hopf manifold is a line if it lifts to a continuous curve of the punctured space inside a straight line. -/
def IsLine {n : ℕ} (c : unitInterval → Hopf n) : Prop :=
  ∃ s : unitInterval → Punct n, Continuous s ∧ (∀ t, c t = proj (s t)) ∧
    ∃ p d : EuclideanSpace ℝ (Fin (n + 1)), ∀ t, ∃ a : ℝ, (s t : EuclideanSpace ℝ (Fin (n + 1))) = p + a • d

/-- Minimizing geodesic, parametrized proportionally to arc length. -/
def IsMinGeodesic {X : Type} [MetricSpace X] (c : unitInterval → X) : Prop :=
  ∀ s t : unitInterval, dist (c s) (c t) = |(s : ℝ) - t| * dist (c 0) (c 1)

/-- Length metric, through approximate midpoints. -/
def IsLengthMetric (X : Type) [MetricSpace X] : Prop :=
  ∀ (p q : X) (e : ℝ), 0 < e → ∃ m : X, dist p m ≤ dist p q / 2 + e ∧ dist m q ≤ dist p q / 2 + e

theorem main :
    (∀ n : ℕ, CompactSpace (Hopf n) ∧
      ¬ ∃ d : MetricSpace (Hopf n), d.toUniformSpace.toTopologicalSpace = instTopologicalSpaceHopf n ∧
        @IsLengthMetric (Hopf n) d ∧ ∀ c : unitInterval → Hopf n, @IsMinGeodesic (Hopf n) d c → IsLine c) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : AddSubgroup E) [DiscreteTopology L],
      (∀ p q : E ⧸ L, ∃ x v : E, (QuotientAddGroup.mk x : E ⧸ L) = p ∧ (QuotientAddGroup.mk (x + v) : E ⧸ L) = q ∧
        ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 →
          dist (QuotientAddGroup.mk (x + s • v) : E ⧸ L) (QuotientAddGroup.mk (x + t • v)) = |s - t| * dist p q) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ x y : E, ‖x - y‖ ≤ r →
        dist (QuotientAddGroup.mk x : E ⧸ L) (QuotientAddGroup.mk y) = ‖x - y‖) := by
  sorry

end OMA.S_mo_395288
