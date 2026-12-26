import Mathlib

/-!
Source: https://mathoverflow.net/questions/361619
Credit: @Kay0k1

Graph disks in standard contact space with form dz + x dy - y dx.
For any smooth height, the explicit quadratic perturbation fixes the unit
circle and preserves its contact evaluation. Vertical translation preserves
the form and its generator has determinant one against the graph tangent
frame everywhere. This proves convexity in this graph chart only.
-/

namespace OMA.S_mo_361619

theorem main :
  ∀ (f : ℝ × ℝ → ℝ) (ε : ℝ),
    let g := fun x y : ℝ => f (x,y) + ε * (1 - x^2 - y^2)
    let α := fun x y u v w : ℝ => w + x*v - y*u
    (∀ x y : ℝ, x^2 + y^2 = 1 → g x y = f (x,y) ∧
      ∀ a b : ℝ, α x y (-y) x ((a-2*ε*x)*(-y)+(b-2*ε*y)*x) =
        1 - a*y + b*x) ∧
    (∀ x y t u v w : ℝ, deriv (fun s => g x y + s) t = 1 ∧
      α x y u v (deriv (fun s : ℝ => w*s + t) 0) = α x y u v w) ∧
    (∀ a b : ℝ, (!![1, 0, 0; 0, 1, 0; a, b, 1] : Matrix (Fin 3) (Fin 3) ℝ).det = 1) := by
  sorry

end OMA.S_mo_361619
