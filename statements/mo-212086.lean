import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Space of piecewise geodesic paths

Let `M` be a smooth Riemannian manifold without boundary, and for `x, y ∈ M` consider the
Sobolev `H¹` path spaces `H_x(M)` of absolutely continuous finite-energy paths
`γ : [0, 1] → M` with `γ(0) = x`, and `H_{xy}(M) = {γ ∈ H_x(M) | γ(1) = y}`, equipped
with their natural Hilbert manifold structures. Given a partition
`0 = τ₀ < τ₁ < ⋯ < τ_N = 1` of `[0, 1]`, let `H_{xy}^τ(M)` be the subset of paths in
`H_{xy}(M)` whose restriction to each `(τ_{j-1}, τ_j)` is a geodesic in `M`.

Is `H_{xy}^τ(M)` always a finite-dimensional smooth submanifold of `H_{xy}(M)`?

By the Nash smooth isometric embedding theorem, smooth compact connected boundaryless
Riemannian manifolds of positive dimension are represented as compact connected embedded
smooth submanifolds `M ⊆ ℝᵐ` with the induced Riemannian metric and Levi-Civita geodesic
equation, and `H_{xy}(M)` as the corresponding Hilbert submanifold of `H¹([0, 1], ℝᵐ)`.

Source: https://mathoverflow.net/questions/212086
-/

namespace OMA.S_mo_212086

/-- A smooth (`C^∞`) compact connected boundaryless `d`-dimensional embedded submanifold
of `ℝᵐ` (carrying the induced Riemannian metric). -/
def IsCompactSmoothSubmanifold (m d : ℕ) (M : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  1 ≤ d ∧ d ≤ m ∧ M.Nonempty ∧ IsCompact M ∧ IsPreconnected M ∧
  ∀ p ∈ M,
    ∃ (U V : Set (EuclideanSpace ℝ (Fin m)))
      (φ ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)),
      IsOpen U ∧ IsOpen V ∧ p ∈ U ∧
      Set.MapsTo φ U V ∧ Set.MapsTo ψ V U ∧
      Set.LeftInvOn ψ φ U ∧ Set.RightInvOn ψ φ V ∧
      ContDiffOn ℝ ⊤ φ U ∧ ContDiffOn ℝ ⊤ ψ V ∧
      φ p = 0 ∧
      φ '' (U ∩ M) = V ∩ {z | ∀ i : Fin m, d ≤ (i : ℕ) → z i = 0}

/-- The tangent space `T_p M ⊆ ℝᵐ` of an embedded submanifold `M ⊆ ℝᵐ` at `p ∈ M`, as the
set of velocities of differentiable curves in `M` passing through `p` at time `0`. -/
def embeddedTangentSpace {m : ℕ} (M : Set (EuclideanSpace ℝ (Fin m)))
    (p : EuclideanSpace ℝ (Fin m)) : Set (EuclideanSpace ℝ (Fin m)) :=
  {w | ∃ c : ℝ → EuclideanSpace ℝ (Fin m),
    c 0 = p ∧ (∀ᶠ s in nhds (0 : ℝ), c s ∈ M) ∧ HasDerivAt c w 0}

/-- The Sobolev Hilbert space `H¹([0, 1], ℝᵐ)` of absolutely continuous paths
`γ : [0, 1] → ℝᵐ` with square-integrable derivative, parametrized by `(γ(0), γ')` in the
orthogonal Hilbert direct sum `ℝᵐ ⊕₂ L²([0, 1], ℝᵐ)`. -/
abbrev H1PathSpace (m : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin m) ×
    MeasureTheory.Lp (EuclideanSpace ℝ (Fin m)) 2
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))

/-- The continuous path `γ(t) = γ(0) + ∫₀ᵗ γ'(s) ds` associated to `ξ ∈ H¹([0, 1], ℝᵐ)`. -/
noncomputable def pathEval {m : ℕ} (ξ : H1PathSpace m) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  ξ.fst + ∫ s in Set.Ioc (0 : ℝ) t,
    (ξ.snd : ℝ → EuclideanSpace ℝ (Fin m)) s
      ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

/-- The space `H_x(M)` of absolutely continuous finite-energy paths `γ : [0, 1] → M`
starting at `γ(0) = x`. -/
def HxPaths {m : ℕ} (M : Set (EuclideanSpace ℝ (Fin m)))
    (x : EuclideanSpace ℝ (Fin m)) : Set (H1PathSpace m) :=
  {ξ | (∀ t ∈ Set.Icc (0 : ℝ) 1, pathEval ξ t ∈ M) ∧ pathEval ξ 0 = x}

/-- The space `H_{xy}(M)` of absolutely continuous finite-energy paths `γ : [0, 1] → M`
with `γ(0) = x` and `γ(1) = y`. -/
def HxyPaths {m : ℕ} (M : Set (EuclideanSpace ℝ (Fin m)))
    (x y : EuclideanSpace ℝ (Fin m)) : Set (H1PathSpace m) :=
  {ξ ∈ HxPaths M x | pathEval ξ 1 = y}

/-- A curve `γ` restricted to `(a, b)` is a geodesic of the induced Riemannian metric on
`M ⊆ ℝᵐ`: it is `C²` on `(a, b)`, valued in `M`, and its covariant acceleration
(the tangential component of `γ''(t)`) vanishes at every `t ∈ (a, b)`. -/
def IsGeodesicOn {m : ℕ} (M : Set (EuclideanSpace ℝ (Fin m)))
    (γ : ℝ → EuclideanSpace ℝ (Fin m)) (a b : ℝ) : Prop :=
  ContDiffOn ℝ 2 γ (Set.Ioo a b) ∧
  (∀ t ∈ Set.Ioo a b, γ t ∈ M) ∧
  ∀ t ∈ Set.Ioo a b, ∀ w ∈ embeddedTangentSpace M (γ t),
    inner ℝ (deriv (deriv γ) t) w = 0

/-- A partition `0 = τ₀ < τ₁ < ⋯ < τ_N = 1` of `[0, 1]` into `N` subintervals. -/
def IsUnitPartition (N : ℕ) (τ : Fin (N + 1) → ℝ) : Prop :=
  τ 0 = 0 ∧ τ (Fin.last N) = 1 ∧ StrictMono τ

/-- The space `H_{xy}^τ(M)` of piecewise geodesic paths in `H_{xy}(M)` subordinate to `τ`. -/
def HxyPiecewiseGeodesics {m : ℕ} (M : Set (EuclideanSpace ℝ (Fin m)))
    (x y : EuclideanSpace ℝ (Fin m)) (N : ℕ) (τ : Fin (N + 1) → ℝ) :
    Set (H1PathSpace m) :=
  {ξ ∈ HxyPaths M x y | ∀ j : Fin N,
    IsGeodesicOn M (pathEval ξ) (τ j.castSucc) (τ j.succ)}

/-- A subset `S` of a Hilbert submanifold `P` of a real Hilbert space `E` is a
finite-dimensional embedded smooth submanifold of `P` if around each `p ∈ S` there is a
local `C^∞` Hilbert-manifold chart of `P` (modelled on a closed subspace `H ≤ E`) that
straightens `S` to a finite-dimensional subspace `F ≤ H`. -/
def IsFiniteDimSmoothSubmanifold
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (P S : Set E) : Prop :=
  S ⊆ P ∧
  ∀ p ∈ S,
    ∃ (H F : Submodule ℝ E) (U V : Set E) (φ ψ : E → E),
      IsClosed (H : Set E) ∧ F ≤ H ∧ Module.Finite ℝ F ∧
      IsOpen U ∧ IsOpen V ∧ p ∈ U ∧
      Set.MapsTo φ U V ∧ Set.MapsTo ψ V U ∧
      Set.LeftInvOn ψ φ U ∧ Set.RightInvOn ψ φ V ∧
      ContDiffOn ℝ ⊤ φ U ∧ ContDiffOn ℝ ⊤ ψ V ∧
      φ p = 0 ∧
      φ '' (U ∩ P) = V ∩ (H : Set E) ∧
      φ '' (U ∩ S) = V ∩ (F : Set E)

theorem main :
    ∀ (m d : ℕ) (M : Set (EuclideanSpace ℝ (Fin m))),
      IsCompactSmoothSubmanifold m d M →
      ∀ x ∈ M, ∀ y ∈ M, ∀ (N : ℕ), 1 ≤ N →
      ∀ (τ : Fin (N + 1) → ℝ), IsUnitPartition N τ →
      IsFiniteDimSmoothSubmanifold (HxyPaths M x y)
        (HxyPiecewiseGeodesics M x y N τ) := by
  sorry

end OMA.S_mo_212086
