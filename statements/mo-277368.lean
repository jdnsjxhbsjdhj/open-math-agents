import Mathlib

/-!
Source: https://mathoverflow.net/questions/277368
Credit: @Kay0k1

Concordance obstruction for the knot input. From two topologically slice classes with linearly independent pairs of integer invariants, construct infinitely many distinct topologically slice classes with nonzero invariant pair. Smooth slice represents zero in the model. Distinct inputs need not give distinct exotic spaces.
-/

namespace OMA.S_mo_277368

theorem main :
  ∀ {C : Type} [AddCommGroup C] (T : AddSubgroup C) (t s : C →+ ℤ)
    (x y : C), x ∈ T → y ∈ T → t x * s y ≠ t y * s x →
    ∃ f : ℤ → C, Function.Injective f ∧
      ∀ n, f n ∈ T ∧ (t (f n) ≠ 0 ∨ s (f n) ≠ 0) := by
  sorry

end OMA.S_mo_277368
