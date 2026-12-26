import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homotopy.Path

/-!
# Riemann mapping theorem with boundaries and corners

Source: https://mathoverflow.net/questions/357565

Suppose $\hat{M}$ is a simply connected orientable analytic $2$-manifold with boundary and
corners, with nonempty boundary. The question asks two things:
1. Why is $\operatorname{int} \hat{M}$ simply connected?
2. Why is $\operatorname{int} \hat{M}$ not conformally equivalent to $\mathbb{C}$?

Formalization notes:
* `U : Set M` denotes the interior $\operatorname{int} \hat{M}$ of the surface $\hat{M}$ with
  boundary and corners.
* Part 1 (`SimplyConnectedSpace U`): Every compact subset $K \subseteq M$ can be pushed inward
  along a continuous homotopy $H : [0, 1] \times M \to M$ starting at the identity that sends
  $K$ into $U$ at time $1$ and keeps $K \cap U$ inside $U$ throughout $[0, 1]$. (On a manifold
  with boundary and corners this comes from flowing along a compactly supported inward-pointing
  vector field near $\partial \hat{M}$.) From `SimplyConnectedSpace M` and this inward push,
  `SimplyConnectedSpace U` follows.
* Part 2 (not conformally $\mathbb{C}$): Since $\partial \hat{M}$ is nonempty, there is a
  boundary arc modeled by a continuous map $\varphi$ on a closed upper half-disk
  $\{z \in \mathbb{C} \mid \|z\| \le r,\; \operatorname{Im} z \ge 0\}$ ($r > 0$) sending the
  open upper half-disk into $U$ and the real diameter into $M \setminus U$. There is no
  homeomorphism $f : U \simeq_t \mathbb{C}$ such that $f \circ \varphi$ is holomorphic on the
  open upper half-disk. (In fact, $1/(f \circ \varphi)$ extends continuously by $0$ along the
  real diameter and vanishes identically on the half-disk by the maximum modulus principle.)
-/

open scoped Topology unitInterval

namespace OMA.S_mo_357565

/-- The closed upper half-disk of radius `r` centered at `0` in `ℂ`. -/
def closedHalfDisk (r : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ ≤ r ∧ 0 ≤ z.im}

/-- The open upper half-disk of radius `r` centered at `0` in `ℂ`. -/
def openHalfDisk (r : ℝ) : Set ℂ :=
  {z : ℂ | ‖z‖ < r ∧ 0 < z.im}

/-- A simply connected surface with boundary and corners whose compact subsets can be pushed
inward into its interior `U` and whose boundary contains a holomorphic half-disk arc has a
simply connected interior that is not conformally equivalent to `ℂ`. -/
theorem main :
    ∀ {M : Type} [TopologicalSpace M] [T2Space M] [SimplyConnectedSpace M]
      (U : Set M)
      (hPush : ∀ K : Set M, IsCompact K →
        ∃ H : C(I × M, M),
          (∀ x, H (0, x) = x) ∧
          (∀ x ∈ K, H (1, x) ∈ U) ∧
          (∀ t : I, ∀ x ∈ K ∩ U, H (t, x) ∈ U))
      {r : ℝ} (hr : 0 < r) (φ : ℂ → M)
      (hφ_cont : ContinuousOn φ (closedHalfDisk r))
      (hφ_int : ∀ z ∈ openHalfDisk r, φ z ∈ U)
      (hφ_bdy : ∀ z ∈ closedHalfDisk r, z.im = 0 → φ z ∉ U),
      SimplyConnectedSpace U ∧
        ¬ ∃ (f : U ≃ₜ ℂ) (g : ℂ → ℂ),
          DifferentiableOn ℂ g (openHalfDisk r) ∧
          ∀ (z : ℂ) (hz : z ∈ openHalfDisk r), g z = f ⟨φ z, hφ_int z hz⟩ := by
  sorry

end OMA.S_mo_357565
