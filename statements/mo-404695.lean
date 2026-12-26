import Mathlib

/- The equality 1_{u>v} (dd^c u)^n = 1_{u>v} (dd^c max(u,v))^n and unbounded plurisubharmonic functions.

   Why is the non-pluripolar mass defined through max(u, -j) and not through 1_{u>-j} (dd^c u)^n?
   Because (dd^c u)^n need not exist as a measure when u is unbounded. The example is
       u(z, w) = - (-log|z|)^(1/2) (1 - |w|^2)     on 0 < |z| < 1, |w|^2 < 1/2,   n = 2.
   The theorem proves that u is smooth and plurisubharmonic there (positive semidefinite Levi matrix) and
   tends to -infinity along {z = 0}, so it extends to a plurisubharmonic function with pole set {z = 0};
   that its Monge-Ampere density is (1 - 2|w|^2) / (16 |z|^2 (-log|z|)); that 1_{u>-j} (dd^c u)^2, which
   near {u > -j} is the measure 1_{u>-j} (dd^c max(u,-j))^2, has finite mass for each j on every polydisc
   |z| < r, |w| < s, but that these masses tend to infinity with j. Hence no locally finite measure on
   C^2 restricts to (dd^c u)^2 outside {z = 0}: the right hand side in the last formula of the question
   has no meaning for this u, and the limit in the definition with max(u,-j) is not locally finite either.

   The equality itself has no pointwise obstruction: for arbitrary u and v that are continuous at a point
   of {u > v}, finite there and otherwise unrestricted, the densities of u and max(u,v) agree at that point.

   `ma` is the determinant of the matrix of second derivatives d/dz_j d/dzbar_k, that is (dd^c u)^2 up to
   a positive constant factor and the volume form.
   Scope: the smooth locus and dimension two. Currents and the Bedford-Taylor product of bounded functions
   are not constructed, and no counterexample to the equality is claimed when (dd^c u)^n is defined. -/
namespace OMA.S_mo_404695

open MeasureTheory Filter
open scoped ComplexOrder

/-- The Wirtinger derivative in the direction `e`. -/
noncomputable def dz (e : ℂ × ℂ) (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  (fderiv ℝ F p e - Complex.I * fderiv ℝ F p (Complex.I • e)) / 2

/-- The conjugate Wirtinger derivative in the direction `e`. -/
noncomputable def dzbar (e : ℂ × ℂ) (F : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  (fderiv ℝ F p e + Complex.I * fderiv ℝ F p (Complex.I • e)) / 2

/-- The coordinate directions of `ℂ²`. -/
def dir : Fin 2 → ℂ × ℂ := ![(1, 0), (0, 1)]

/-- The Levi matrix `∂²u / ∂z_j ∂z̄_k`. -/
noncomputable def levi (u : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun j k => dz (dir j) (dzbar (dir k) fun q => (u q : ℂ)) p

/-- The Monge-Ampere density. -/
noncomputable def ma (u : ℂ × ℂ → ℝ) (p : ℂ × ℂ) : ℝ := (levi u p).det.re

/-- The function of the example. -/
noncomputable def u (p : ℂ × ℂ) : ℝ := -(√(-Real.log ‖p.1‖) * (1 - ‖p.2‖ ^ 2))

/-- The domain without the pole set. -/
def D : Set (ℂ × ℂ) := {p | 0 < ‖p.1‖ ∧ ‖p.1‖ < 1 ∧ ‖p.2‖ ^ 2 < 1 / 2}

/-- The polydisc of radii `r`, `s` without the pole set. -/
def P (r s : ℝ) : Set (ℂ × ℂ) := {p | 0 < ‖p.1‖ ∧ ‖p.1‖ < r ∧ ‖p.2‖ < s}

theorem main :
    (∀ p ∈ D, ContDiffAt ℝ ⊤ u p ∧ (levi u p).PosSemidef ∧
      ma u p = (1 - 2 * ‖p.2‖ ^ 2) / (16 * ‖p.1‖ ^ 2 * (-Real.log ‖p.1‖)) ∧ 0 < ma u p) ∧
    (∀ w : ℂ, ‖w‖ < 1 → Tendsto u (nhdsWithin (0, w) {p | p.1 ≠ 0}) atBot) ∧
    (∀ (a b : ℂ × ℂ → ℝ) (p : ℂ × ℂ), ContinuousAt a p → ContinuousAt b p → b p < a p →
      ma (fun q => max (a q) (b q)) p = ma a p) ∧
    (∀ r s : ℝ, 0 < r → r < 1 → 0 < s → s ^ 2 < 1 / 2 →
      (∀ j : ℕ, ∫⁻ p in P r s ∩ {p | -(j : ℝ) < u p},
          ENNReal.ofReal (ma (fun q => max (u q) (-(j : ℝ))) p) =
        ∫⁻ p in P r s ∩ {p | -(j : ℝ) < u p}, ENNReal.ofReal (ma u p)) ∧
      (∀ j : ℕ, ∫⁻ p in P r s ∩ {p | -(j : ℝ) < u p}, ENNReal.ofReal (ma u p) < ⊤) ∧
      Tendsto (fun j : ℕ => ∫⁻ p in P r s ∩ {p | -(j : ℝ) < u p}, ENNReal.ofReal (ma u p))
        atTop (nhds ⊤)) ∧
    ¬ ∃ μ : Measure (ℂ × ℂ), IsLocallyFiniteMeasure μ ∧
      ∀ B ⊆ D, MeasurableSet B → μ B = ∫⁻ p in B, ENNReal.ofReal (ma u p) := by
  sorry

end OMA.S_mo_404695
