import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Compactness.Compact

/-!
# Conjugate points for a family of generalized curves

Source: https://mathoverflow.net/questions/343292

Let `(M, g)` be a compact smooth Riemannian manifold with boundary, and let `ℱ` be the family of
smooth curves `γ` solving `∇^g_{γ'} γ' = F(γ, γ')` for a smooth vector field `F`. Given the
exponential map `exp_x(t, ξ) = γ(t)` where `γ(0) = x` and `γ'(0) = ξ`, the points `γ(0)` and
`γ(t₁)` (for `t₁ > 0`, `ξ ≠ 0`) are conjugate if `D_{t, ξ} exp_x(t, ξ)` fails to have maximal
rank at `(t₁, ξ)`.

This file formalizes the question for compact smooth regular sublevel domains
`M = {x ∈ ℝ^n | ρ(x) ≤ 0}` with smooth Riemannian metric `g` and smooth force field `F`: if every
pair of points in `M` is connected by a unique curve in `ℱ` staying in `M` (both in the affine
`[0, 1]` parametrization and, for distinct points, in the unit-speed `[0, T]` parametrization),
must `M` be free of conjugate points?
-/

namespace OMA.S_mo_343292

/-- The inner product induced by a metric matrix field `g` at `x ∈ ℝ^n`. -/
def gInner {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, g x i j * u i * v j

/-- `g` is a `C^∞` Riemannian metric on `ℝ^n` (smooth entries, symmetric, positive definite). -/
def IsSmoothRiemannianMetric {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x => g x i j)) ∧
    (∀ (x : Fin n → ℝ) (i j : Fin n), g x i j = g x j i) ∧
    (∀ (x v : Fin n → ℝ), v ≠ 0 → 0 < gInner g x v v)

/-- `M = {x ∈ ℝ^n | ρ x ≤ 0}` is a compact smooth manifold with boundary having nonempty interior
and `0` as a regular value of `ρ`. -/
def IsCompactSmoothDomain {n : ℕ} (ρ : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ρ ∧
    IsCompact {x : Fin n → ℝ | ρ x ≤ 0} ∧
    (∃ x : Fin n → ℝ, ρ x < 0) ∧
    ∀ x : Fin n → ℝ, ρ x = 0 → fderiv ℝ ρ x ≠ 0

/-- `F(x, v)` is a `C^∞` vector-valued force field on `Tℝ^n = ℝ^n × ℝ^n`. -/
def IsSmoothForce {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ k : Fin n,
    ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × (Fin n → ℝ) => F p.1 p.2 k)

/-- Levi-Civita Christoffel symbols `Γ^k_{ij}(x)` of `g` via the Koszul formula. -/
noncomputable def christoffel {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, (g x)⁻¹ k l *
    (fderiv ℝ (fun y => g y j l) x (Pi.single i 1) +
     fderiv ℝ (fun y => g y i l) x (Pi.single j 1) -
     fderiv ℝ (fun y => g y i j) x (Pi.single l 1))

/-- A `C^∞` curve `γ : ℝ → ℝ^n` solves the generalized curve equation `∇^g_{γ'} γ' = F(γ, γ')`. -/
def IsGenCurve {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (γ : ℝ → Fin n → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) γ ∧
    ∀ (t : ℝ) (k : Fin n),
      deriv (fun s => deriv (fun r => γ r k) s) t +
        ∑ i : Fin n, ∑ j : Fin n,
          christoffel g (γ t) k i j *
            deriv (fun r => γ r i) t * deriv (fun r => γ r j) t =
        F (γ t) (deriv γ t) k

/-- `expMap x t ξ` is the unique global solution `γ` of `∇^g_{γ'} γ' = F(γ, γ')` with
`γ(0) = x` and `γ'(0) = ξ`. -/
def IsExpMap {n : ℕ}
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (expMap : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ x ξ : Fin n → ℝ,
    IsGenCurve g F (fun t => expMap x t ξ) ∧
      expMap x 0 ξ = x ∧
      deriv (fun t => expMap x t ξ) 0 = ξ ∧
      ∀ γ : ℝ → Fin n → ℝ,
        IsGenCurve g F γ → γ 0 = x → deriv γ 0 = ξ →
          ∀ t : ℝ, γ t = expMap x t ξ

/-- Between any two points `x, y ∈ M`, there is a unique affine curve `γ : [0, 1] → M` in `ℱ`. -/
def UniqueAffineCurve {n : ℕ} (ρ : (Fin n → ℝ) → ℝ)
    (expMap : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ x y : Fin n → ℝ, ρ x ≤ 0 → ρ y ≤ 0 →
    ∃! ξ : Fin n → ℝ,
      expMap x 1 ξ = y ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ρ (expMap x t ξ) ≤ 0

/-- Between any two distinct points `x, y ∈ M`, there is a unique unit-speed curve
`γ : [0, T] → M` (`T > 0`) in `ℱ`. -/
def UniqueUnitSpeedCurve {n : ℕ} (ρ : (Fin n → ℝ) → ℝ)
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (expMap : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ x y : Fin n → ℝ, ρ x ≤ 0 → ρ y ≤ 0 → x ≠ y →
    ∃! p : ℝ × (Fin n → ℝ),
      0 < p.1 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) p.1,
          gInner g (expMap x t p.2) (deriv (fun s => expMap x s p.2) t)
            (deriv (fun s => expMap x s p.2) t) = 1) ∧
        expMap x p.1 p.2 = y ∧
        ∀ t ∈ Set.Icc (0 : ℝ) p.1, ρ (expMap x t p.2) ≤ 0

/-- Absence of conjugate points in `M`: whenever `γ(t) = exp_x(t, ξ)` (`ξ ≠ 0`, `t₁ > 0`) stays
in `M` on `[0, t₁]` and `exp_x` is differentiable at `(t₁, ξ)`, the differential
`D_{t, ξ} exp_x(t₁, ξ)` has maximal rank (is surjective onto `ℝ^n`). -/
def NoConjugatePoints {n : ℕ} (ρ : (Fin n → ℝ) → ℝ)
    (expMap : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ (x ξ : Fin n → ℝ) (t₁ : ℝ),
    ρ x ≤ 0 → ξ ≠ 0 → 0 < t₁ →
    (∀ t ∈ Set.Icc (0 : ℝ) t₁, ρ (expMap x t ξ) ≤ 0) →
    DifferentiableAt ℝ (fun p : ℝ × (Fin n → ℝ) => expMap x p.1 p.2) (t₁, ξ) →
    Function.Surjective
      (fderiv ℝ (fun p : ℝ × (Fin n → ℝ) => expMap x p.1 p.2) (t₁, ξ))

/-- Question: If `(M, g)` is a compact smooth Riemannian manifold with boundary and `ℱ` has a
unique curve connecting any two points in `M`, must `M` have no conjugate points? -/
theorem main :
    ∀ (n : ℕ) (ρ : (Fin n → ℝ) → ℝ)
      (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
      (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
      (expMap : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ)),
      1 ≤ n →
      IsCompactSmoothDomain ρ →
      IsSmoothRiemannianMetric g →
      IsSmoothForce F →
      IsExpMap g F expMap →
      UniqueAffineCurve ρ expMap →
      UniqueUnitSpeedCurve ρ g expMap →
      NoConjugatePoints ρ expMap := by
  sorry

end OMA.S_mo_343292
