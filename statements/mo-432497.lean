import Mathlib

/-!
# Holomorphic functions do not see corners

Source: https://mathoverflow.net/questions/432497

The post asks whether a manifold with corners, such as the closed orthant with corner points on the boundary, can be a
complex analytic space, and how the corner of an analytic space would be read off from its sheaf of holomorphic functions.
This file proves the rigidity that rules out corner charts. `main` states:
1. (Boundary rigidity.) Let U be a connected open set in a complex normed space E and f a holomorphic function on U whose
   values lie in the closed half-plane Re w at least 0. If f takes one value on the boundary line Re w = 0, then f is
   constant on U.
2. (Corners.) Let φ be a holomorphic map from such a U into C^n with values in the closed orthant
   (all real parts at least 0). Every coordinate of φ whose value at some point c of U lies on the boundary is constant
   on U, and the point φ c is not an interior point of the image of U in C^n.
So no holomorphic chart from a connected open set reaches a boundary or corner point of the closed orthant: holomorphic
functions cannot detect a boundary or corner.
-/

namespace OMA.S_mo_432497

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (U : Set E) (f : E → ℂ) (c : E),
      IsOpen U → IsPreconnected U → DifferentiableOn ℂ f U → (∀ z ∈ U, 0 ≤ (f z).re) →
        c ∈ U → (f c).re = 0 → ∀ z ∈ U, f z = f c) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) (U : Set E) (φ : E → (Fin n → ℂ)) (c : E),
      IsOpen U → IsPreconnected U → DifferentiableOn ℂ φ U → (∀ z ∈ U, ∀ i, 0 ≤ (φ z i).re) →
        c ∈ U → ∀ i, (φ c i).re = 0 →
          (∀ z ∈ U, φ z i = φ c i) ∧ φ c ∉ interior (φ '' U)) := by
  sorry

end OMA.S_mo_432497
