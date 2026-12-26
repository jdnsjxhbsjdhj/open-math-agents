import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Centered co-circular central configurations of seven bodies (Chenciner's question)

Source: https://lefttosolve.com/physics/p/centered-cocircular-central-configurations-seven-bodies
Posed by Alain Chenciner; Problem 12 of Albouy, Cabral, and Santos (Celest. Mech. Dyn. Astr. 2012,
arXiv:1305.3191). Settled affirmatively for `n ≤ 6` (Hampton 2003, Llibre–Valls 2015,
Wang arXiv:2211.14820); `n = 7` is the first open case.

Let `m_1, ..., m_7 > 0` and let `q_1, ..., q_7` be pairwise distinct points on the unit circle in
`ℝ²` whose centre of mass `∑ m_i q_i / ∑ m_i` is the origin `0` (equivalently `∑ m_i q_i = 0`).
The configuration is a central configuration of the planar Newtonian 7-body problem if there exists
`λ ∈ ℝ` such that `∑_{j ≠ i} m_j (q_j - q_i) / ‖q_j - q_i‖³ = -λ q_i` for every `i = 1, ..., 7`.

Theorem (`main`): Every centered co-circular central configuration of seven bodies has equal masses
at the vertices of a regular heptagon (up to rotation and relabelling).
-/

namespace OMA.S_centered_cocircular_central_configurations_seven_bodies

open scoped BigOperators

/-- Ambient Euclidean plane `ℝ²` equipped with the standard Euclidean norm. -/
abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

/-- A centered co-circular central configuration of seven positive masses on the unit circle in
`ℝ²`: positive masses, unit-circle positions, pairwise distinct points, centre of mass at the
origin, and the planar Newtonian central-configuration equations with a common real multiplier
`lam`. -/
def IsCenteredCocircularCC7 (m : Fin 7 → ℝ) (q : Fin 7 → Vec2) : Prop :=
  (∀ i : Fin 7, 0 < m i) ∧
  (∀ i : Fin 7, ‖q i‖ = 1) ∧
  Function.Injective q ∧
  (∑ i : Fin 7, m i • q i = 0) ∧
  ∃ lam : ℝ, ∀ i : Fin 7,
    ∑ j ∈ Finset.univ.erase i,
      (m j / ‖q j - q i‖ ^ 3) • (q j - q i) = (-lam) • q i

/-- The configuration has equal masses placed at the vertices of a regular heptagon
(up to rotation and relabelling of the seven bodies; reflections are covered by relabelling). -/
def IsEqualMassRegularHeptagon (m : Fin 7 → ℝ) (q : Fin 7 → Vec2) : Prop :=
  (∀ i j : Fin 7, m i = m j) ∧
  ∃ (θ₀ : ℝ) (σ : Equiv.Perm (Fin 7)),
    ∀ i : Fin 7,
      q (σ i) =
        WithLp.toLp 2 ![Real.cos (θ₀ + 2 * Real.pi * (i.val : ℝ) / 7),
                        Real.sin (θ₀ + 2 * Real.pi * (i.val : ℝ) / 7)]

/-- **Main Theorem.** Chenciner's question for `n = 7`: every centered co-circular central
configuration of seven bodies has equal masses at the vertices of a regular heptagon. -/
theorem main :
    ∀ (m : Fin 7 → ℝ) (q : Fin 7 → Vec2),
      IsCenteredCocircularCC7 m q → IsEqualMassRegularHeptagon m q := by
  sorry

end OMA.S_centered_cocircular_central_configurations_seven_bodies
