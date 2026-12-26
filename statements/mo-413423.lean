import Mathlib

/-!
# An index theorem for infinite systems of linear equations

Source: https://mathoverflow.net/questions/413423

The post asks for a truly simple application of the Atiyah-Singer index theorem that gives a nontrivial result and needs
only basic analysis, algebra and topology. This file treats the index theorem on the circle, for Toeplitz
operators, which can be stated for infinite systems of linear equations.

Fix finitely many numbers `a n`, indexed by integers n, and look for a square summable sequence u with
`∑ n, a n * u (m + n) = v m` for all m ≥ 0, where terms with m + n < 0 are left out and v is a given
square summable sequence. This is a system with infinitely many unknowns and equations, and the matrix is constant along
the diagonals. The symbol is the function f(z) = `∑ n, a n * z ^ n`, and it is assumed that it has no zeros on the unit circle.

`main` states that the system defines a bounded operator T on square summable sequences, and that for the integer w which is
the winding number of the curve f(z), |z| = 1, around 0, computed by the integral of f'/f:
1. (Index theorem.) The number of independent solutions of the homogeneous system minus the number of independent conditions
   on v for solvability is w. The left side is the analytic index and the right side is topological.
2. In fact there are max(w, 0) independent solutions and max(-w, 0) conditions.
3. (Application.) The system has exactly one square summable solution u for every square summable v if and only if the
   winding number is 0.
-/

namespace OMA.S_mo_413423

/-- Square summable sequences of complex numbers. -/
noncomputable abbrev Seq := lp (fun _ : ℕ => ℂ) 2

/-- The left side of the equation with number `m`. -/
noncomputable def lhs (a : ℤ →₀ ℂ) (u : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ n ∈ a.support, if 0 ≤ (m : ℤ) + n then a n * u ((m : ℤ) + n).toNat else 0

/-- The symbol. -/
noncomputable def symbol (a : ℤ →₀ ℂ) (z : ℂ) : ℂ := ∑ n ∈ a.support, a n * z ^ n

theorem main : ∀ a : ℤ →₀ ℂ, (∀ z : ℂ, ‖z‖ = 1 → symbol a z ≠ 0) →
    ∃ (T : Seq →L[ℂ] Seq) (w : ℤ), (∀ (u : Seq) (m : ℕ), T u m = lhs a u m) ∧
      -- the winding number
      (∮ z in C(0, 1), deriv (symbol a) z / symbol a z) = 2 * Real.pi * Complex.I * w ∧
      -- 1. the index theorem
      FiniteDimensional ℂ (LinearMap.ker (T : Seq →ₗ[ℂ] Seq)) ∧
      FiniteDimensional ℂ (Seq ⧸ LinearMap.range (T : Seq →ₗ[ℂ] Seq)) ∧
      (Module.finrank ℂ (LinearMap.ker (T : Seq →ₗ[ℂ] Seq)) : ℤ) -
        Module.finrank ℂ (Seq ⧸ LinearMap.range (T : Seq →ₗ[ℂ] Seq)) = w ∧
      -- 2. solutions and conditions
      Module.finrank ℂ (LinearMap.ker (T : Seq →ₗ[ℂ] Seq)) = w.toNat ∧
      Module.finrank ℂ (Seq ⧸ LinearMap.range (T : Seq →ₗ[ℂ] Seq)) = (-w).toNat ∧
      -- 3. the application
      ((∀ v : Seq, ∃! u : Seq, ∀ m : ℕ, lhs a u m = v m) ↔ w = 0) := by
  sorry

end OMA.S_mo_413423
