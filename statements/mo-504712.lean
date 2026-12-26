import Mathlib

/- MathOverflow 504712. -/
noncomputable section

namespace OMA.S_mo_504712

open scoped Topology

/-- Minkowski form of signature (-,+,+,+). -/
def eta (u v : Fin 4 → ℝ) : ℝ := -(u 0 * v 0) + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

/-- Distance to the axis. -/
def r (p : ℝ × ℝ) : ℝ := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)

/-- A cone lying in the null hyperplane x0 = x3. -/
def X (p : ℝ × ℝ) : Fin 4 → ℝ := ![r p, p.1, p.2, r p]

def Xu (p : ℝ × ℝ) : Fin 4 → ℝ := deriv (fun s => X (s, p.2)) p.1
def Xv (p : ℝ × ℝ) : Fin 4 → ℝ := deriv (fun s => X (p.1, s)) p.2
def Xuu (p : ℝ × ℝ) : Fin 4 → ℝ := deriv (fun s => Xu (s, p.2)) p.1
def Xvv (p : ℝ × ℝ) : Fin 4 → ℝ := deriv (fun s => Xv (p.1, s)) p.2

/-- The future null direction. -/
def k : Fin 4 → ℝ := ![1, 0, 0, 1]

theorem main : (∀ p : ℝ × ℝ, p ≠ 0 →
      eta (Xu p) (Xu p) = 1 ∧ eta (Xv p) (Xv p) = 1 ∧ eta (Xu p) (Xv p) = 0 ∧
      Xuu p + Xvv p = (1 / r p) • k ∧
      eta (Xuu p + Xvv p) (Xu p) = 0 ∧ eta (Xuu p + Xvv p) (Xv p) = 0 ∧
      eta (Xuu p + Xvv p) (Xuu p + Xvv p) = 0 ∧ Xuu p + Xvv p ≠ 0) ∧
    Continuous X ∧ ¬ DifferentiableAt ℝ X 0 ∧ eta k k = 0 ∧ k ≠ 0 ∧
    (∀ C : ℝ, ∀ δ > (0:ℝ), ∃ p : ℝ × ℝ, p ≠ 0 ∧ ‖p‖ < δ ∧ C < (Xuu p + Xvv p) 0) := by
  sorry

end OMA.S_mo_504712
