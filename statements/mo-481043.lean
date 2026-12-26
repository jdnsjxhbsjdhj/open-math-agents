import Mathlib

/-!
# Total measures extending Lebesgue measure: the countably additive variant fails under CH

Source: https://mathoverflow.net/questions/481043

The post asks whether a total finitely additive measure on the reals extending Lebesgue measure
can be symmetric under all Borel measure preserving bijections up to elementary equivalence. In
its Extensions paragraph it notes that under the Continuum Hypothesis such a measure cannot be
countably additive, and that without CH the same question can be asked for countably additive
measures. A total countably additive measure is a measure for the sigma-algebra of all subsets,
written here as the top measurable space.

main, first part (Ulam): on a set of cardinality at most aleph one, every finite measure defined
on all subsets and vanishing on singletons is zero.
main, second part: if the continuum equals aleph one, then no measure defined on all subsets of
the reals agrees with Lebesgue measure on the Borel sets. So the countably additive variant of the
question has a negative answer under CH, whatever symmetry is demanded.
-/

namespace OMA.S_mo_481043

theorem main :
    (∀ (X : Type), Cardinal.mk X ≤ Cardinal.aleph 1 →
      ∀ μ : @MeasureTheory.Measure X ⊤, (∀ x : X, μ {x} = 0) → μ Set.univ ≠ ⊤ →
        μ Set.univ = 0) ∧
    ((Cardinal.continuum : Cardinal.{0}) = Cardinal.aleph 1 →
      ¬ ∃ μ : @MeasureTheory.Measure ℝ ⊤,
        ∀ s : Set ℝ, MeasurableSet s → μ s = MeasureTheory.volume s) := by
  sorry

end OMA.S_mo_481043
