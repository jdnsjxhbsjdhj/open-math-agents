import Mathlib

namespace OMA.S_mo_39700

/-- Positive real parameter space `ℝ_{>0}` used for geodesic lengths and Penner lambda-lengths. -/
abbrev PosReal : Type := {x : ℝ // 0 < x}

/-- The Fenchel-Nielsen coordinate space for the Teichmüller space of a bordered hyperbolic
    surface of genus `g` with `s` labelled punctures and `r` labelled boundary components,
    each boundary component carrying one marked point:
    `3g - 3 + s + r` interior pants curves (each with positive length and real twist) and
    `r` labelled boundary components (each with positive geodesic length and real boundary
    marked-point twist). -/
abbrev BorderedTeichmullerSpace (g s r : ℕ) : Type :=
  (Fin (3 * g + s + r - 3) → PosReal × ℝ) × (Fin r → PosReal × ℝ)

/-- Penner's decorated coordinate space of positive lambda-lengths on the `6g - 6 + 3s + 4r`
    interior ideal arcs of an ideal triangulation of a bordered surface of genus `g` with `s`
    punctures and `r` boundary components (one marked point on each boundary component). -/
abbrev PennerDecoratedSpace (g s r : ℕ) : Type :=
  Fin (6 * g + 3 * s + 4 * r - 6) → PosReal

/-- Dimension and homeomorphism theorem for Penner's Teichmüller space of a bordered surface
    of genus `g` with `s` labelled punctures and `r` labelled boundary components (each with
    one marked point), for any hyperbolic signature `2g + s + r ≥ 3`:
    1. Any pants decomposition with `P = 2g + s + r - 2` pairs of pants and `C` interior cuffs
       satisfying `2C + s + r = 3P` has `C = 3g + s + r - 3` and `2C + 2r = 6g - 6 + 2s + 4r`.
    2. Any ideal triangulation with `V = s + r` vertices, `r` boundary edges, `E_int` interior
       arcs, and `F` triangles satisfying `3F = 2E_int + r` and Euler's formula
       `V - (E_int + r) + F = 2 - 2g - r` has `F = 4g - 4 + 2s + 3r`,
       `E_int = 6g - 6 + 3s + 4r`, and `E_int - s = 6g - 6 + 2s + 4r`.
    3. `BorderedTeichmullerSpace g s r` is homeomorphic to the open unit ball in Euclidean space
       of dimension `6g - 6 + 2s + 4r`.
    4. `PennerDecoratedSpace g s r` is homeomorphic to the product of the open unit ball of
       dimension `6g - 6 + 2s + 4r` with the `s`-dimensional puncture horocycle space
       `Fin s → PosReal`, and to the open unit ball of dimension `6g - 6 + 3s + 4r`. -/
theorem main :
    ∀ g s r : ℕ, 3 ≤ 2 * g + s + r →
      let d := 6 * g + 2 * s + 4 * r - 6
      (∀ C : ℕ, 2 * C + s + r = 3 * (2 * g + s + r - 2) →
        C = 3 * g + s + r - 3 ∧ 2 * C + 2 * r = d) ∧
      (∀ E_int F : ℕ,
        3 * F = 2 * E_int + r →
        ((s + r : ℤ) - ((E_int + r : ℕ) : ℤ) + (F : ℤ) = 2 - 2 * (g : ℤ) - (r : ℤ)) →
        F = 4 * g + 2 * s + 3 * r - 4 ∧
        E_int = 6 * g + 3 * s + 4 * r - 6 ∧
        E_int - s = d) ∧
      Nonempty (BorderedTeichmullerSpace g s r ≃ₜ
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
      Nonempty (PennerDecoratedSpace g s r ≃ₜ
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 × (Fin s → PosReal)) ∧
      Nonempty (PennerDecoratedSpace g s r ≃ₜ
        Metric.ball (0 : EuclideanSpace ℝ (Fin (d + s))) 1) := by
  sorry

end OMA.S_mo_39700
