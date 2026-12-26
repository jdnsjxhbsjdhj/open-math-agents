import Mathlib

/- Gauss Bonnet with boundary on rotationally symmetric metrics and on their quotients. For the metric dr^2 + f(r)^2 g on a cone over the unit 3 sphere modulo a group of order n, the sectional curvatures are -f''/f and (1 - f'^2)/f^2, the Euler density is 3/(4 pi^2) times their product and the volume element is f^3 times 2 pi^2 / n. The integral of the Euler form equals a pure boundary expression. With a product collar (f' = 0 at the boundary) and an orbifold point at the centre (f' = 1) it equals 1/n, the orbifold Euler number, not the topological Euler characteristic 1 of the cone. On the flat cone f(r) = r it vanishes, so without the collar a boundary term 1/n is needed. The surface case is analogous with cone angle 2 pi times f'(0). The curvature formulas of a warped product are taken as the definition of the densities. -/
namespace OMA.S_mo_490448

open Real MeasureTheory intervalIntegral

noncomputable def euler4 (f f1 f2 : ℝ → ℝ) (n R : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..R,
    3 / (4 * π ^ 2) * (-(f2 r) / f r) * ((1 - f1 r ^ 2) / f r ^ 2) * (f r ^ 3 * (2 * π ^ 2 / n))

noncomputable def euler2 (f f2 : ℝ → ℝ) (R : ℝ) : ℝ :=
  1 / (2 * π) * ∫ r in (0 : ℝ)..R, (-(f2 r) / f r) * (f r * (2 * π))

theorem main :
    (∀ (f f1 f2 : ℝ → ℝ) (n R : ℝ), 0 < R → n ≠ 0 →
      (∀ r, HasDerivAt f (f1 r) r) → (∀ r, HasDerivAt f1 (f2 r) r) → Continuous f2 →
      (∀ r, r ∈ Set.Ioo 0 R → f r ≠ 0) →
        euler4 f f1 f2 n R =
          1 / (2 * n) * ((3 * f1 0 - f1 0 ^ 3) - (3 * f1 R - f1 R ^ 3)) ∧
        (f1 0 = 1 → f1 R = 0 → euler4 f f1 f2 n R = 1 / n) ∧
        euler2 f f2 R = f1 0 - f1 R ∧
        (f1 0 = 1 / n → f1 R = 0 → euler2 f f2 R = 1 / n)) ∧
    (∀ n R : ℝ, euler4 id (fun _ => 1) (fun _ => 0) n R = 0) ∧
    (∀ n : ℝ, n ≠ 0 → euler4 sin cos (fun r => -sin r) n (π / 2) = 1 / n) ∧
    euler4 sin cos (fun r => -sin r) 1 π = 2 ∧
    (∀ n : ℕ, 1 < n → (1 / (n : ℝ)) ≠ 1 ∧ ∀ z : ℤ, (1 / (n : ℝ)) ≠ z) := by
  sorry

end OMA.S_mo_490448
