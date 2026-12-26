import Mathlib

/- MathOverflow 250239. Free photon kinematics and propagator in Minkowski space of dimension d+1, signature plus minus. Overall factors of i are omitted. -/
namespace OMA.S_mo_250239

open Matrix

def sig {d : ℕ} (i : Fin (d + 1)) : ℝ := if i = 0 then 1 else -1
def mdot {d : ℕ} (x y : Fin (d + 1) → ℝ) : ℝ := ∑ i, sig i * x i * y i
def low {d : ℕ} (k : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ := fun i => sig i * k i

/-- Quadratic form of the gauge fixed Maxwell action in momentum space. -/
noncomputable def kin {d : ℕ} (ξ : ℝ) (k : Fin (d + 1) → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  mdot k k • diagonal sig - (1 - ξ⁻¹) • vecMulVec (low k) (low k)

/-- Covariant gauge photon propagator. -/
noncomputable def prop {d : ℕ} (ξ : ℝ) (k : Fin (d + 1) → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  (mdot k k)⁻¹ • (diagonal sig - ((1 - ξ) * (mdot k k)⁻¹) • vecMulVec k k)

theorem main : (∀ k e : Fin 2 → ℝ, k ≠ 0 → mdot k k = 0 → mdot k e = 0 → ∃ c : ℝ, e = c • k) ∧
    (∃ k e : Fin 3 → ℝ, k ≠ 0 ∧ mdot k k = 0 ∧ mdot k e = 0 ∧ ∀ c : ℝ, e ≠ c • k) ∧
    (∀ (d : ℕ) (ξ : ℝ) (k : Fin (d + 1) → ℝ), ξ ≠ 0 → mdot k k ≠ 0 →
      kin ξ k * prop ξ k = 1 ∧ prop ξ k * kin ξ k = 1) ∧
    (∀ (d : ℕ) (k : Fin (d + 1) → ℝ),
      (mdot k k • diagonal sig - vecMulVec (low k) (low k)) *ᵥ k = 0) := by
  sorry

end OMA.S_mo_250239
