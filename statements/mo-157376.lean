import Mathlib

/-!
# Gevrey irregularity of the formal solutions of a PDE along a characteristic

Source: https://mathoverflow.net/questions/157376
Credit: @Kay0k1

The post asks how far the one variable picture (irregular singular points measured by Gevrey
classes, read off a Newton polygon) survives for partial differential operators, where the
initial hypersurface may be characteristic.

For the operators d/dt - (d/dx)^m, for which the line t = 0 is characteristic as soon as m is at
least 2, the formal power series solution in t with initial value phi has the coefficients
coef m phi n = (d/dx)^(m n) phi / n!. The theorem proves:
1. these coefficients solve the equation term by term: coef 0 = phi and
   (n + 1) coef (n + 1) = (d/dx)^m coef n;
2. Gevrey bound of order m - 1 for all analytic data: if the derivatives of phi at x satisfy
   Cauchy estimates |phi^(k)(x)| at most C A^k k!, then |coef n x| is at most
   C (m^m A^m)^n (n!)^(m - 1);
3. sharpness for phi = 1/(1 - x): the coefficients are (m n)! / (n! (1 - x)^(m n + 1)), and for
   every real s smaller than m - 1 and every x < 1 there are no constants C, B with
   |coef n x| at most C B^n (n!)^s for all large n;
4. consequently for m at least 2 the formal solution diverges at every x < 1 and every t not 0.
So the Gevrey index of the formal solutions along this characteristic is exactly m - 1, the
slope given by the Newton polygon of the operator.
-/

namespace OMA.S_mo_157376

open Filter

/-- Coefficient of t^n in the formal power series solution of u_t = (d/dx)^m u with u(0, x) = phi x. -/
noncomputable def coef (m : ℕ) (φ : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  iteratedDeriv (m * n) φ x / (n.factorial : ℝ)

/-- The initial value 1/(1 - x). -/
noncomputable def phi0 (x : ℝ) : ℝ := (1 - x)⁻¹

theorem main :
    (∀ (m : ℕ) (φ : ℝ → ℝ) (x : ℝ), coef m φ 0 x = φ x) ∧
    (∀ (m : ℕ) (φ : ℝ → ℝ) (n : ℕ) (x : ℝ),
      ((n : ℝ) + 1) * coef m φ (n + 1) x = deriv^[m] (coef m φ n) x) ∧
    (∀ (m : ℕ) (φ : ℝ → ℝ) (C A x : ℝ), 1 ≤ m → 0 ≤ A →
      (∀ k : ℕ, |iteratedDeriv k φ x| ≤ C * A ^ k * (k.factorial : ℝ)) →
      ∀ n : ℕ, |coef m φ n x| ≤ C * ((m : ℝ) ^ m * A ^ m) ^ n * (n.factorial : ℝ) ^ (m - 1)) ∧
    (∀ (m n : ℕ) (x : ℝ), x < 1 →
      coef m phi0 n x = ((m * n).factorial : ℝ) / ((n.factorial : ℝ) * (1 - x) ^ (m * n + 1))) ∧
    (∀ (m : ℕ) (x s : ℝ), 1 ≤ m → x < 1 → s < (m : ℝ) - 1 →
      ¬ ∃ C B : ℝ, ∀ᶠ n in atTop, |coef m phi0 n x| ≤ C * B ^ n * (n.factorial : ℝ) ^ s) ∧
    (∀ (m : ℕ) (x t : ℝ), 2 ≤ m → x < 1 → t ≠ 0 →
      ¬ Summable (fun n : ℕ => coef m phi0 n x * t ^ n)) := by
  sorry

end OMA.S_mo_157376
