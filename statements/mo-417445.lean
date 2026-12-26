import Mathlib

/- The basic fact of obstruction theory behind the local Euler obstruction. The space B is
   obtained from the closed subspace A by attaching finitely many cells through characteristic
   maps from the closed unit ball. A section s over A with values in a fibre Y (for a frame, a
   space such as a vector space minus zero) extends over B exactly when, on every cell, the
   composite of s with the attaching map on the boundary sphere is null homotopic. The classes of
   these composites in the homotopy group of Y form the obstruction cochain in degree equal to the
   cell dimension, relative to A. -/
namespace OMA.S_mo_417445

open Metric

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] (B : Type) [TopologicalSpace B] [CompactSpace B] [T2Space B]
    (A : Set B), IsClosed A → ∀ (J : Type) [Finite J]
    (Φ : J → C(closedBall (0 : E) 1, B)),
    (∀ b, b ∈ A ∨ ∃ j d, Φ j d = b) →
    (∀ j (d : closedBall (0 : E) 1), ‖(d : E)‖ = 1 → Φ j d ∈ A) →
    (∀ j (d : closedBall (0 : E) 1), ‖(d : E)‖ < 1 → Φ j d ∉ A) →
    (∀ j j' (d d' : closedBall (0 : E) 1), ‖(d : E)‖ < 1 → ‖(d' : E)‖ < 1 →
      Φ j d = Φ j' d' → j = j' ∧ d = d') →
    ∀ (Y : Type) [TopologicalSpace Y] (s : C(A, Y))
      (att : J → C(sphere (0 : E) 1, A)),
      (∀ j (x : sphere (0 : E) 1), (att j x : B) = Φ j ⟨x, sphere_subset_closedBall x.2⟩) →
      ((∃ t : C(B, Y), ∀ a : A, t a = s a) ↔ ∀ j, (s.comp (att j)).Nullhomotopic) := by
  sorry

end OMA.S_mo_417445
