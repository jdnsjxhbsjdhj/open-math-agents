import Mathlib

open scoped ContDiff

namespace OMA.S_mo_495219

/-- A Riemannian metric on the line, recorded by its length density. -/
def Metric (ρ : ℝ → ℝ) : Prop := ContDiff ℝ ∞ ρ ∧ ∀ x, 0 < ρ x

/-- The two functions agree outside the compact interval from l to r. -/
def AgreeOff (l r : ℝ) (ρ σ : ℝ → ℝ) : Prop := ∀ x, x ∉ Set.Icc l r → ρ x = σ x

/-- Pull back of a length density along a diffeomorphism with positive derivative. -/
noncomputable def pull (φ ρ : ℝ → ℝ) : ℝ → ℝ := fun x => ρ (φ x) * deriv φ x

/-- Axioms of a real valued gravitational anomaly cocycle on the line. -/
structure IsAnomaly (a : (ℝ → ℝ) → (ℝ → ℝ) → ℝ) : Prop where
  cocycle : ∀ ρ₁ ρ₂ ρ₃ l r, Metric ρ₁ → Metric ρ₂ → Metric ρ₃ → AgreeOff l r ρ₁ ρ₂ →
    AgreeOff l r ρ₂ ρ₃ → a ρ₁ ρ₂ + a ρ₂ ρ₃ = a ρ₁ ρ₃
  diffeo : ∀ ρ φ l r, Metric ρ → ContDiff ℝ ∞ φ → (∀ x, 0 < deriv φ x) → AgreeOff l r φ id →
    a ρ (pull φ ρ) = 0
  locality : ∀ ρ₁ ρ₂ σ₁ σ₂ l r, Metric ρ₁ → Metric ρ₂ → Metric σ₁ → Metric σ₂ →
    AgreeOff l r ρ₁ ρ₂ → AgreeOff l r σ₁ σ₂ →
    (∀ x ∈ Set.Ioo (l - 1) (r + 1), ρ₁ x = σ₁ x ∧ ρ₂ x = σ₂ x) → a ρ₁ ρ₂ = a σ₁ σ₂
  continuity : ∀ ρ τ l r, Metric ρ → ContDiff ℝ ∞ τ → (∀ x, 0 ≤ τ x) → AgreeOff l r τ 0 →
    ContinuousOn (fun s : ℝ => a (fun x => ρ x + s * τ x) ρ) (Set.Ici 0)

/-- Every anomaly cocycle on the line is a constant multiple of the difference of total length,
and every constant multiple is an anomaly cocycle. -/
theorem main :
    (∀ a, IsAnomaly a → ∃ c : ℝ, ∀ ρ σ l r, Metric ρ → Metric σ → AgreeOff l r ρ σ →
      a ρ σ = c * ∫ x, (ρ x - σ x)) ∧
    ∀ c : ℝ, IsAnomaly (fun ρ σ => c * ∫ x, (ρ x - σ x)) := by
  sorry

end OMA.S_mo_495219
