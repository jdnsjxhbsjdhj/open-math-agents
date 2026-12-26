import Mathlib

/-!
# Invariant transverse measures vanish on wandering (Denjoy) regions

Source: https://mathoverflow.net/questions/294117
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question asks whether a singular surface foliation carries an invariant transverse measure
after removing disks such as Denjoy blow-up bigons. Scope formalized here: the measure-theoretic
reason the Denjoy regions must be removed. Through a first return map f of a transversal, an
invariant transverse measure is a finite f-invariant measure mu. main proves: if a measurable set
I is wandering (the preimages of I under the iterates of f are pairwise disjoint), then mu I = 0.
So no invariant transverse measure charges a Denjoy gap, and any such measure lives on the
complement F_0. Existence of the subsurface F_0 and the topology of F - F_0 are not formalized.
-/

namespace OMA.S_mo_294117

open MeasureTheory in
theorem main :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] (f : X → X),
      MeasurePreserving f μ μ → ∀ I : Set X, MeasurableSet I →
      (∀ m n : ℕ, m ≠ n → Disjoint (f^[m] ⁻¹' I) (f^[n] ⁻¹' I)) → μ I = 0 := by
  sorry

end OMA.S_mo_294117
