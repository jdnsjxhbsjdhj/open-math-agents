import Mathlib

/-! The almost complex structure J(0) on the six sphere from the octonion cross product on R^7,
and its non integrability. J acts on a vector field X by (J X)(x) = x times X(x). Brackets of
vector fields on R^7 are taken with directional derivatives; for fields tangent to the sphere they
restrict to the Lie bracket on the sphere, so nijenhuis X Y at a point of the sphere is the
Nijenhuis tensor of J(0). -/

namespace OMA.S_mo_288180

def cross (x y : Fin 7 → ℝ) : Fin 7 → ℝ := fun i =>
  x (i + 1) * y (i + 3) - x (i + 3) * y (i + 1) + x (i + 2) * y (i + 6) - x (i + 6) * y (i + 2)
    + x (i + 4) * y (i + 5) - x (i + 5) * y (i + 4)

def dot (x y : Fin 7 → ℝ) : ℝ := ∑ i, x i * y i

def Jf (X : (Fin 7 → ℝ) → (Fin 7 → ℝ)) (x : Fin 7 → ℝ) : Fin 7 → ℝ := cross x (X x)

noncomputable def bracket (X Y : (Fin 7 → ℝ) → (Fin 7 → ℝ)) (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  lineDeriv ℝ Y x (X x) - lineDeriv ℝ X x (Y x)

noncomputable def nijenhuis (X Y : (Fin 7 → ℝ) → (Fin 7 → ℝ)) (x : Fin 7 → ℝ) : Fin 7 → ℝ :=
  bracket (Jf X) (Jf Y) x - cross x (bracket (Jf X) Y x) - cross x (bracket X (Jf Y) x)
    - bracket X Y x

theorem main :
    (∀ x v : Fin 7 → ℝ, dot x (cross x v) = 0 ∧ cross x (cross x v) = dot x v • x - dot x x • v ∧
      dot (cross x v) (cross x v) = dot x x * dot v v - dot x v ^ 2) ∧
    ∃ X Y : (Fin 7 → ℝ) → (Fin 7 → ℝ),
      (∀ x, dot x (X x) = 0) ∧ (∀ x, dot x (Y x) = 0) ∧
      X (Pi.single 0 1) = Pi.single 1 1 ∧ Y (Pi.single 0 1) = Pi.single 2 1 ∧
      nijenhuis X Y (Pi.single 0 1) = (-4 : ℝ) • Pi.single 5 1 := by
  sorry

end OMA.S_mo_288180
