import Mathlib

/- Stability of pseudoconvexity for the deformation question of Hutchings about three spheres. At a point the data are the holomorphic gradient g of a defining function and its complex Hessian H, and the Levi form is evaluated on the complex tangent vector. Over a compact parameter space strict pseudoconvexity survives all uniformly small changes of the data, a point of strictly negative Levi form also survives, and the round sphere has Levi form one with the outer side and minus one with the inner side. So a small change of second order data can neither create nor destroy strict pseudoconvexity. Smooth manifolds, isotopies, Stein fillings and the Schoenflies conjecture are not formalized. -/
namespace OMA.S_mo_201155

open ComplexConjugate

def levi (g : ℂ × ℂ) (H : Fin 2 → Fin 2 → ℂ) : ℝ :=
  (∑ i, ∑ j, H i j * ![g.2, -g.1] i * conj (![g.2, -g.1] j)).re

theorem main :
    (∀ (K : Type) [TopologicalSpace K] [CompactSpace K]
      (g : K → ℂ × ℂ) (H : K → Fin 2 → Fin 2 → ℂ), Continuous g → Continuous H →
      (∀ x, 0 < levi (g x) (H x)) →
      ∃ δ > 0, ∀ (g' : K → ℂ × ℂ) (H' : K → Fin 2 → Fin 2 → ℂ),
        (∀ x, dist (g' x) (g x) < δ) → (∀ x, dist (H' x) (H x) < δ) →
        ∀ x, 0 < levi (g' x) (H' x)) ∧
    (∀ (g : ℂ × ℂ) (H : Fin 2 → Fin 2 → ℂ), levi g H < 0 →
      ∃ δ > 0, ∀ g' H', dist g' g < δ → dist H' H < δ → levi g' H' < 0) ∧
    (∀ z w : ℂ, Complex.normSq z + Complex.normSq w = 1 →
      levi (conj z, conj w) (fun i j => if i = j then 1 else 0) = 1 ∧
      levi (-conj z, -conj w) (fun i j => if i = j then -1 else 0) = -1) := by
  sorry

end OMA.S_mo_201155
