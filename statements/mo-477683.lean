import Mathlib

/-!
# Endomorphisms in the slice of the isometry category over R^n

Source: https://mathoverflow.net/questions/477683
Credit: @Kay0k1

J k n is the space of linear isometric embeddings R^k -> R^n. For an object f : J k n of the slice
over R^n, the endomorphism space is the homotopy fibre of h |-> f h over f, namely pairs (h, path
from f h to f). We show that there are uncountably many objects, and that for 0 < k < n this
endomorphism space is not path connected.
-/

namespace OMA.S_mo_477683

abbrev J (k n : ℕ) : Type :=
  {A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin n) // ∀ x, ‖A x‖ = ‖x‖}

def comp {k n : ℕ} (f : J k n) (h : J k k) : J k n :=
  ⟨f.1.comp h.1, fun x => (f.2 (h.1 x)).trans (h.2 x)⟩

abbrev SliceEnd {k n : ℕ} (f : J k n) : Type :=
  {p : J k k × C(unitInterval, J k n) // p.2 0 = comp f p.1 ∧ p.2 1 = f}

theorem main :
    ∀ k n : ℕ, 0 < k → k < n →
      Uncountable (J k n) ∧ ∀ f : J k n, ∃ p q : SliceEnd f, ¬ Joined p q := by
  sorry

end OMA.S_mo_477683
