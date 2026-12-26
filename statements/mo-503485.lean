import Mathlib

/-!
Source: https://mathoverflow.net/questions/503485

Measurability of boldface Sigma-1-2 sets: the two ZFC ingredients behind the usual consistency
proof, in one statement.

A set S in a Polish space X is Sigma-1-2 if it is the projection of a coanalytic subset of the
product of X with Baire space.
Part 1 (no extra hypothesis): each such set, and each analytic and each coanalytic set, is a union
of Borel sets indexed by the countable ordinals.
Part 2: let mu be a sigma-finite Borel measure for which the union of any family of null sets indexed by
the countable ordinals is null (this is what Martin's axiom at the first uncountable cardinal gives).
Then each Sigma-1-2 set is measurable for the completion of mu.
-/

namespace OMA.S_mo_503485

open MeasureTheory Set

/-- Boldface Sigma-1-2 sets: projections of complements of analytic sets. -/
def IsSigma12 {X : Type} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ C : Set (X × (ℕ → ℕ)), AnalyticSet Cᶜ ∧ S = Prod.fst '' C

/-- S is a union of Borel sets indexed by the countable ordinals. -/
def UnionOfAleph1Borel {X : Type} [MeasurableSpace X] (S : Set X) : Prop :=
  ∃ B : Set.Iio (Ordinal.omega.{0} 1) → Set X, (∀ a, MeasurableSet (B a)) ∧ S = ⋃ a, B a

/-- The null ideal of mu is closed under unions of length omega-one. -/
def Aleph1Additive {X : Type} [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ N : Set.Iio (Ordinal.omega.{0} 1) → Set X, (∀ a, μ (N a) = 0) → μ (⋃ a, N a) = 0

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X],
      (∀ S : Set X, AnalyticSet S → UnionOfAleph1Borel S ∧ UnionOfAleph1Borel Sᶜ) ∧
      (∀ S : Set X, IsSigma12 S → UnionOfAleph1Borel S) ∧
      (∀ (μ : Measure X) [SigmaFinite μ], Aleph1Additive μ →
        ∀ S : Set X, IsSigma12 S → NullMeasurableSet S μ) := by
  sorry

end OMA.S_mo_503485
