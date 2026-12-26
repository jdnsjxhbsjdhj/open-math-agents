import Mathlib

-- MathOverflow 267757: "Exponential map for non-smooth Finsler manifolds"
-- (https://mathoverflow.net/questions/267757)
--
-- We formalize reversible Finsler metrics F on ℝ^n without assuming strong Hessian convexity:
-- F is continuous on Tℝ^n, smooth away from the zero section, uniformly coercive, and restricts
-- to a strictly convex norm on every tangent space. We state the affirmative claim that whenever
-- every pair of points is joined by a unique constant-speed C¹ minimizing geodesic, the
-- exponential map is well-defined (even locally: any two constant-speed minimizing geodesics
-- sharing the same basepoint and nonzero initial velocity coincide on a positive initial interval).
-- A disproof (`OMA.disproof`) refutes this claim, thereby settling the question negatively.

namespace OMA.S_mo_267757

/-- A reversible, uniformly coercive, strictly convex Finsler norm on `ℝ^n` (smooth away from the
zero section, without requiring strong convexity of the Hessian of `F²`). -/
def IsReversibleFinsler {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  Continuous (Function.uncurry F) ∧
  ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry F) {p : (Fin n → ℝ) × (Fin n → ℝ) | p.2 ≠ 0} ∧
  (∀ x v, 0 ≤ F x v) ∧
  (∀ x v, F x v = 0 ↔ v = 0) ∧
  (∀ x (c : ℝ) v, F x (c • v) = |c| * F x v) ∧
  (∀ x v w, F x (v + w) ≤ F x v + F x w) ∧
  (∀ x v w, F x (v + w) = F x v + F x w → v = 0 ∨ ∃ t : ℝ, 0 ≤ t ∧ w = t • v) ∧
  (∃ c : ℝ, 0 < c ∧ ∀ x v, c * ‖v‖ ≤ F x v)

/-- The Finsler length of a `C¹` curve `γ` over `[0, T]`. -/
noncomputable def curveLength {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (T : ℝ) (γ : ℝ → Fin n → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, F (γ t) (deriv γ t)

/-- A `C¹` constant-speed globally minimizing geodesic on `[0, T]` (`T > 0`). -/
def IsMinGeodesic {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (T : ℝ) (γ : ℝ → Fin n → ℝ) : Prop :=
  0 < T ∧
  ContDiff ℝ 1 γ ∧
  (∃ c : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, F (γ t) (deriv γ t) = c) ∧
  (∀ η : ℝ → Fin n → ℝ, ContDiff ℝ 1 η → η 0 = γ 0 → η T = γ T →
    curveLength F T γ ≤ curveLength F T η)

/-- Every two points of `ℝ^n` are joined by a unique constant-speed minimizing geodesic on
`[0, 1]`. -/
def HasUniqueMinGeodesics {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ p q : Fin n → ℝ,
    ∃ γ : ℝ → Fin n → ℝ,
      IsMinGeodesic F 1 γ ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ η : ℝ → Fin n → ℝ, IsMinGeodesic F 1 η → η 0 = p → η 1 = q →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = γ t

/-- The exponential map is well-defined (locally): any two constant-speed minimizing geodesics
with the same starting point and nonzero initial velocity coincide on some positive initial
interval. -/
def ExpMapWellDefined {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (p v : Fin n → ℝ) (T : ℝ), v ≠ 0 → 0 < T →
    ∀ γ₁ γ₂ : ℝ → Fin n → ℝ,
      IsMinGeodesic F T γ₁ → IsMinGeodesic F T γ₂ →
      γ₁ 0 = p → γ₂ 0 = p → deriv γ₁ 0 = v → deriv γ₂ 0 = v →
      ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Icc (0 : ℝ) (min T ε), γ₁ t = γ₂ t

/-- Affirmative version of MO 267757: every reversible strictly convex Finsler metric on `ℝ^n`
having a unique minimizing geodesic between every two points has a well-defined exponential map. -/
theorem main :
    ∀ (n : ℕ), 0 < n →
    ∀ (F : (Fin n → ℝ) → (Fin n → ℝ) → ℝ),
      IsReversibleFinsler F →
      HasUniqueMinGeodesics F →
      ExpMapWellDefined F := by
  sorry

end OMA.S_mo_267757
