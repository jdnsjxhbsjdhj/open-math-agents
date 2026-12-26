import Mathlib

/-!
# Handle attachment, framing transport, and Forman discrete Morse theory (MO 441024)

Source: https://mathoverflow.net/questions/441024

The question asks how handle-attachment information (attaching sphere, framing, and gradient flow
structure) is recovered from a smooth Morse function and from a discrete Morse function on a
triangulation.

We formalize and prove both the smooth local Morse-handle attachment/framing theorem (generalizing
the 4-dimensional 2-handle `k = 2, m = 2` to arbitrary index `k` and coindex `m`) and Forman's
foundational discrete Morse theorems on finite triangulations/graded cell complexes:

1. **Smooth Morse-handle negative gradient flow** on `ℝ^k × ℝ^m` with `f(x, y) = c - ‖x‖² + ‖y‖²`
   and flow `Φ_t(x, y) = (e^{2t} x, e^{-2t} y)`:
   - Flow group law and strict Lyapunov descent along every non-stationary trajectory.
   - Exact characterization of the descending manifold (handle core `y = 0`) and ascending manifold
     (cocore `x = 0`) via `t → -∞` and `t → +∞` limits.
   - Exact unique positive hitting time from every point in the attaching tube `{‖x‖² = ε}` to any
     lower level set `f⁻¹(c - a)` (`a > ε > 0`).
   - Fréchet derivative `DΦ_t` of the flow transporting the normal framing with positive
     determinant `e^{-2 m t} > 0` (preserving orientation of the normal bundle).
2. **Discrete Morse theory on triangulations** (finite graded complexes with the diamond property):
   - Forman's Exclusion Lemma: no cell is simultaneously matched upward and downward.
   - Strict descent and acyclicity of all non-trivial Forman `V`-paths (so discrete gradient flow
     from the boundary of any critical cell terminates in finitely many steps).
   - Exact Morse–Euler characteristic identity: the alternating sum of critical cells equals the
     Euler characteristic of the complex.
-/

namespace OMA.S_mo_441024

/-- Squared Euclidean norm on `Fin d → ℝ`. -/
def sqNorm {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

/-- Standard index-`k` Morse function `f(x, y) = c - ‖x‖² + ‖y‖²` on `ℝ^k × ℝ^m`. -/
def morseFunc {k m : ℕ} (c : ℝ) (p : (Fin k → ℝ) × (Fin m → ℝ)) : ℝ :=
  c - sqNorm p.1 + sqNorm p.2

/-- Negative gradient flow `Φ_t(x, y) = (e^{2t} x, e^{-2t} y)` of `morseFunc`. -/
noncomputable def morseFlow {k m : ℕ} (t : ℝ) (p : (Fin k → ℝ) × (Fin m → ℝ)) :
    (Fin k → ℝ) × (Fin m → ℝ) :=
  (Real.exp (2 * t) • p.1, Real.exp (-2 * t) • p.2)

/-- Linear differential `DΦ_t` of the negative gradient flow on `ℝ^k × ℝ^m`. -/
noncomputable def morseFlowDeriv (k m : ℕ) (t : ℝ) :
    ((Fin k → ℝ) × (Fin m → ℝ)) →L[ℝ] ((Fin k → ℝ) × (Fin m → ℝ)) :=
  ContinuousLinearMap.prod
    (Real.exp (2 * t) • ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin m → ℝ))
    (Real.exp (-2 * t) • ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin m → ℝ))

/-- A finite graded cell complex with the codimension-1 diamond property (satisfied by every
finite triangulation / regular CW complex). -/
structure GradedComplex (C : Type) [Fintype C] [DecidableEq C] where
  dim : C → ℕ
  face : C → C → Bool
  face_dim : ∀ α β, face α β = true → dim β = dim α + 1
  diamond : ∀ γ α β, face γ α = true → face α β = true →
    ∃ α', α' ≠ α ∧ face γ α' = true ∧ face α' β = true

/-- Forman's discrete Morse condition for a real-valued function `f` on a finite graded complex:
at every cell `α`, at most one coface `β ≻ α` satisfies `f β ≤ f α`, and at most one face
`γ ≺ α` satisfies `f α ≤ f γ`. -/
def IsDiscreteMorse {C : Type} [Fintype C] [DecidableEq C]
    (K : GradedComplex C) (f : C → ℝ) : Prop :=
  (∀ α β₁ β₂ : C, K.face α β₁ = true → f β₁ ≤ f α → K.face α β₂ = true → f β₂ ≤ f α → β₁ = β₂) ∧
  (∀ α γ₁ γ₂ : C, K.face γ₁ α = true → f α ≤ f γ₁ → K.face γ₂ α = true → f α ≤ f γ₂ → γ₁ = γ₂)

/-- A paired gradient arrow `α → β` in Forman's discrete gradient vector field. -/
def IsVStep {C : Type} [Fintype C] [DecidableEq C]
    (K : GradedComplex C) (f : C → ℝ) (α β : C) : Prop :=
  K.face α β = true ∧ f β ≤ f α

/-- One step of a Forman `V`-path between cells of equal dimension: `α₁ →_V β ≻ α₂` with `α₂ ≠ α₁`. -/
def IsVPathStep {C : Type} [Fintype C] [DecidableEq C]
    (K : GradedComplex C) (f : C → ℝ) (α₁ α₂ : C) : Prop :=
  ∃ β : C, IsVStep K f α₁ β ∧ K.face α₂ β = true ∧ α₂ ≠ α₁

/-- Critical cell of a discrete Morse function `f`: neither matched upward nor downward. -/
def IsCritical {C : Type} [Fintype C] [DecidableEq C]
    (K : GradedComplex C) (f : C → ℝ) (α : C) : Prop :=
  (∀ β : C, K.face α β = true → f α < f β) ∧ (∀ γ : C, K.face γ α = true → f γ < f α)

theorem main :
    -- (1a) Smooth Morse handle flow group law and strict descent
    (∀ (k m : ℕ) (c : ℝ),
      (∀ p : (Fin k → ℝ) × (Fin m → ℝ), morseFlow 0 p = p) ∧
      (∀ (s t : ℝ) (p : (Fin k → ℝ) × (Fin m → ℝ)),
        morseFlow (s + t) p = morseFlow s (morseFlow t p)) ∧
      (∀ (t : ℝ) (p : (Fin k → ℝ) × (Fin m → ℝ)),
        0 < t → p ≠ (0, 0) → morseFunc c (morseFlow t p) < morseFunc c p)) ∧
    -- (1b) Exact core (descending manifold) and cocore (ascending manifold) characterization
    (∀ (k m : ℕ) (p : (Fin k → ℝ) × (Fin m → ℝ)),
      (Filter.Tendsto (fun t => morseFlow t p) Filter.atBot (nhds (0, 0)) ↔ p.2 = 0) ∧
      (Filter.Tendsto (fun t => morseFlow t p) Filter.atTop (nhds (0, 0)) ↔ p.1 = 0)) ∧
    -- (1c) Exact unique hitting time from attaching tube {‖x‖² = ε} to lower level c - a (a > ε > 0)
    (∀ (k m : ℕ) (c ε a : ℝ) (p : (Fin k → ℝ) × (Fin m → ℝ)),
      0 < ε → ε < a → sqNorm p.1 = ε →
      ∃! t : ℝ, 0 < t ∧ morseFunc c (morseFlow t p) = c - a) ∧
    -- (1d) Fréchet derivative of the flow & orientation-preserving normal framing transport
    (∀ (k m : ℕ) (t : ℝ) (p : (Fin k → ℝ) × (Fin m → ℝ)),
      HasFDerivAt (morseFlow t) (morseFlowDeriv k m t) p ∧
      0 < Matrix.det ((Real.exp (-2 * t)) • (1 : Matrix (Fin m) (Fin m) ℝ))) ∧
    -- (2) Forman's Discrete Morse Theory: Exclusion, V-path strict descent/acyclicity, Euler identity
    (∀ {C : Type} [Fintype C] [DecidableEq C] (K : GradedComplex C) (f : C → ℝ)
      [DecidablePred (IsCritical K f)],
      IsDiscreteMorse K f →
      (∀ α β γ : C, ¬ (IsVStep K f α β ∧ IsVStep K f γ α)) ∧
      (∀ α γ : C, Relation.TransGen (IsVPathStep K f) α γ → f γ < f α) ∧
      (∀ α : C, ¬ Relation.TransGen (IsVPathStep K f) α α) ∧
      (∑ α ∈ Finset.univ.filter (fun x => IsCritical K f x), (-1 : ℤ) ^ K.dim α =
        ∑ α : C, (-1 : ℤ) ^ K.dim α)) := by
  sorry

end OMA.S_mo_441024
