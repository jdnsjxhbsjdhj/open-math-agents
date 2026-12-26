import Mathlib

/-!
# Simply connected implies orientable, and the E8 form is even, unimodular, positive definite

Source: https://mathoverflow.net/questions/339886

The post asks whether the (non-triangulable, spin) 4-dimensional E8 manifold is orientable,
and why. It is: the E8 manifold is simply connected, and a simply connected manifold is
orientable because its orientation double cover, like every covering of a simply connected
and locally path connected space, is trivial. The first conjunct of main is exactly this
covering statement: through every point of the total space of a covering of such a space
there is a unique continuous global section, and two global sections that agree at one
point are equal (so the total space is a disjoint union of sheets, each a section).
A global section of the orientation double cover is an orientation.

The remaining conjuncts record the algebra behind the E8 manifold: its intersection form
(the E8 Cartan matrix, Bourbaki numbering) is symmetric, even, unimodular and positive
definite. Hence the signature is 8, which is not divisible by 16, so by the theorem of
Rokhlin the E8 manifold carries no smooth (or piecewise linear) structure.

Scope: the E8 manifold itself (Freedman), the orientation double cover of a manifold,
intersection forms of 4-manifolds and the Rokhlin theorem are not formalized, and the survey
part of the post (lists of orientable and non-orientable non-triangulable examples) is not
addressed.
-/

namespace OMA.S_mo_339886

/-- The E8 form: the Cartan matrix of the E8 Dynkin diagram in Bourbaki numbering, which is
the intersection form of the E8 manifold. -/
def E8 : Matrix (Fin 8) (Fin 8) ℤ :=
  !![2, 0, -1, 0, 0, 0, 0, 0;
     0, 2, 0, -1, 0, 0, 0, 0;
     -1, 0, 2, -1, 0, 0, 0, 0;
     0, -1, -1, 2, -1, 0, 0, 0;
     0, 0, 0, -1, 2, -1, 0, 0;
     0, 0, 0, 0, -1, 2, -1, 0;
     0, 0, 0, 0, 0, -1, 2, -1;
     0, 0, 0, 0, 0, 0, -1, 2]

theorem main :
    (∀ (X E : Type) [TopologicalSpace X] [TopologicalSpace E] [SimplyConnectedSpace X]
        [LocallyPathConnectedSpace X] (p : E → X), IsCoveringMap p →
        (∀ e₀ : E, ∃! s : C(X, E), s (p e₀) = e₀ ∧ ∀ x, p (s x) = x) ∧
        (∀ s t : C(X, E), (∀ x, p (s x) = x) → (∀ x, p (t x) = x) →
          (∃ x, s x = t x) → s = t)) ∧
    E8.transpose = E8 ∧
    (∀ x : Fin 8 → ℤ, Even (dotProduct x (E8.mulVec x))) ∧
    E8.det = 1 ∧
    (∀ x : Fin 8 → ℝ, x ≠ 0 →
      0 < dotProduct x ((E8.map (Int.cast : ℤ → ℝ)).mulVec x)) := by
  sorry

end OMA.S_mo_339886
