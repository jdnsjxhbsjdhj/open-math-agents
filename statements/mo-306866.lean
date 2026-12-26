import Mathlib

namespace OMA.S_mo_306866

/-- The quadratic family `f_c(z) = z^2 + c` associated with the Mandelbrot set. -/
def quadMap (c z : ℂ) : ℂ := z ^ 2 + c

/-- The `n`-th Mandelbrot (Gleason) polynomial `P_n ∈ ℤ[X]`, defined by
    `P_0 = 0` and `P_{n+1} = P_n^2 + X`, so `P_n(c) = f_c^[n](0)`. -/
noncomputable def mandelbrotPoly : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 => (mandelbrotPoly n) ^ 2 + Polynomial.X

/-- One step of the `O(n)` simultaneous recurrence computing `(f_c^[n](0), P_n'(c))`
    for Newton's method on period-`n` Mandelbrot roots. -/
def newtonStep (c : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 ^ 2 + c, 2 * p.1 * p.2 + 1)

/-- One step of the perturbation recurrence around reference parameter `C` with
    parameter offset `δ`, tracking `(f_C^[n](0), f_{C+δ}^[n](0) - f_C^[n](0))`. -/
def perturbStep (C δ : ℂ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.1 ^ 2 + C, 2 * p.1 * p.2 + p.2 ^ 2 + δ)

/-- Structural, root-counting, and algorithmic-recurrence theorem for Mandelbrot polynomials
    `P_n(c) = f_c^[n](0)`:
    1. `newtonStep` evaluates `(f_c^[n](0), P_n'(c))` in `n` steps for Newton's method.
    2. `perturbStep` evaluates the perturbed orbit difference `f_{C+δ}^[n](0) - f_C^[n](0)`
       in `n` steps.
    3. For every `n ≥ 1`, `P_n` is monic of degree `2^(n-1)`, every complex root `c` of `P_n`
       is simple (`P_n'(c) ≠ 0`, ensuring non-degeneracy of Newton's method) and lies in the
       disk `‖c‖ ≤ 2`, and `P_n` has exactly `2^(n-1)` distinct complex roots. -/
theorem main :
    (∀ n : ℕ, ∀ c : ℂ,
      (newtonStep c)^[n] (0, 0) =
        ((quadMap c)^[n] 0, Polynomial.aeval c (Polynomial.derivative (mandelbrotPoly n)))) ∧
    (∀ n : ℕ, ∀ C δ : ℂ,
      ((perturbStep C δ)^[n] (0, 0)).2 = (quadMap (C + δ))^[n] 0 - (quadMap C)^[n] 0) ∧
    (∀ n : ℕ, 1 ≤ n →
      (mandelbrotPoly n).Monic ∧
      (mandelbrotPoly n).natDegree = 2 ^ (n - 1) ∧
      (∀ c : ℂ, Polynomial.aeval c (mandelbrotPoly n) = 0 →
        Polynomial.aeval c (Polynomial.derivative (mandelbrotPoly n)) ≠ 0 ∧ ‖c‖ ≤ 2) ∧
      (Polynomial.map (Int.castRingHom ℂ) (mandelbrotPoly n)).roots.toFinset.card = 2 ^ (n - 1)) := by
  sorry

end OMA.S_mo_306866
