import Mathlib

namespace OMA.S_mo_499275

/-!
Algebraic-topological and metric mechanism for isolated point singularities vs.
orbifold singularities in Riemannian manifolds (Smith & Yang, 1992).

A Riemannian cone singularity modelled on ℝ^n / Γ (where Γ is a finite group acting
freely and linearly/isometrically on the unit sphere S^{n-1} ⊂ ℝ^n) has:
1. Induced quotient metric on the orbit space ℝ^n / Γ:
   d_Γ([x], [y]) = inf_{g ∈ Γ} dist(g · x, y).
   When Γ is a finite group acting by isometries, this infimum is attained and defines
   a genuine metric (non-negativity, symmetry, triangle inequality, definiteness).
2. Radial scale invariance (cone structure):
   d_Γ([t · x], [t · y]) = t · d_Γ([x], [y]) for all t ≥ 0.
3. Exact preservation of distance to the singular point (origin):
   d_Γ([x], [0]) = ‖x‖.
4. Removable-singularity criterion: when Γ is trivial (|Γ| = 1), the quotient metric
   recovers the standard smooth Euclidean metric dist(x, y); when Γ acts freely on
   S^{n-1}, every nontrivial element g ≠ 1 satisfies inf_{u ∈ S^{n-1}} d(g · u, u) > 0,
   giving a strictly positive local injectivity radius around any regular point
   away from the origin.
-/

/-- Orbit quotient distance for a finite group Γ acting on a metric space X by isometries. -/
noncomputable def orbitDist {Γ X : Type*} [Fintype Γ] [Nonempty Γ] [Group Γ]
    [MulAction Γ X] [PseudoMetricSpace X] (x y : X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun g : Γ => dist (g • x) y)

/-- A group action on a normed space is a linear isometric action if it preserves norms
and commutes with scalar multiplication by ℝ. -/
structure LinearIsoAction (Γ E : Type*) [Group Γ] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [MulAction Γ E] : Prop where
  dist_smul : ∀ (g : Γ) (x y : E), dist (g • x) (g • y) = dist x y
  smul_zero : ∀ (g : Γ), g • (0 : E) = 0
  smul_real_comm : ∀ (g : Γ) (t : ℝ) (x : E), g • (t • x) = t • (g • x)

/-- Core metric and cone-singularity characterization of an isolated orbifold point
ℝ^n / Γ (Smith & Yang, 1992). -/
theorem main :
    ∀ {Γ E : Type*} [Fintype Γ] [Group Γ] [NormedAddCommGroup E] [NormedSpace ℝ E]
      [MulAction Γ E] (hact : LinearIsoAction Γ E),
      -- (1) Non-negativity of the quotient distance.
      (∀ x y : E, 0 ≤ orbitDist (Γ := Γ) x y) ∧
      -- (2) Symmetry of the quotient distance.
      (∀ x y : E, orbitDist (Γ := Γ) x y = orbitDist (Γ := Γ) y x) ∧
      -- (3) Triangle inequality on the quotient space.
      (∀ x y z : E,
        orbitDist (Γ := Γ) x z ≤ orbitDist (Γ := Γ) x y + orbitDist (Γ := Γ) y z) ∧
      -- (4) Definiteness: orbitDist x y = 0 iff x and y lie in the same Γ-orbit.
      (∀ x y : E, orbitDist (Γ := Γ) x y = 0 ↔ ∃ g : Γ, g • x = y) ∧
      -- (5) Distance to the singular point (origin) is preserved exactly.
      (∀ x : E, orbitDist (Γ := Γ) x 0 = ‖x‖) ∧
      -- (6) Exact radial cone homogeneity for all t ≥ 0.
      (∀ (t : ℝ), 0 ≤ t → ∀ x y : E,
        orbitDist (Γ := Γ) (t • x) (t • y) = t * orbitDist (Γ := Γ) x y) ∧
      -- (7) Removable case: when Γ is trivial (Subsingleton Γ), the quotient metric
      -- equals the smooth Euclidean metric.
      (Subsingleton Γ → ∀ x y : E, orbitDist (Γ := Γ) x y = dist x y) := by
  sorry

end OMA.S_mo_499275
