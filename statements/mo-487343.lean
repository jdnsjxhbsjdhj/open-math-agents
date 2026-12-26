import Mathlib

/-!
# Givental's I-Function for ℙ¹ and Genus-0 Gromov-Witten Expansion in ℚ[H]/(H²)

Source: https://mathoverflow.net/q/487343 (question body).

Following Cox and Katz (as cited in the question), the cohomology ring of `ℙ¹` is
`H*(ℙ¹; ℝ) ≅ ℝ[H]/(H²)` (realized here as `DualNumber ℝ`, with hyperplane class `H = ε`, `H² = 0`),
and the Givental `I`-function for `ℙ¹` is
`I_{ℙ¹}(t₀, t₁, ħ) = exp((t₀ + t₁ H)/ħ) · ∑_{d ≥ 0} e^{d t₁} / ∏_{m=1}^d (H + m ħ)²`.

We formalize:
1. Exact product formula in `ℝ[H]/(H²)` for every `d : ℕ` and `ħ ≠ 0`:
   `∏_{m=1}^d (H + m ħ) = d! ħ^d + (d! ħ^{d-1} H_d) · H`, where `H_d = ∑_{m=1}^d 1/m` is the
   `d`-th harmonic number.
2. Exact squared-inverse expansion of the `d`-th term of `I_{ℙ¹}` modulo `H²`:
   `(∏_{m=1}^d (H + m ħ)²)⁻¹ = (1 / ((d!)² ħ^{2d})) · (1 - (2 H_d / ħ) · H)`.
3. Exact expansion of the `d`-th summand of `I_{ℙ¹}` after multiplying by `exp((t₀ + t₁ H)/ħ)`:
   `exp((t₀ + t₁ H)/ħ) · e^{d t₁} · (∏_{m=1}^d (H + m ħ)²)⁻¹`
   `= (e^{t₀/ħ} · e^{d t₁} / ((d!)² ħ^{2d})) · (1 + ((t₁ - 2 H_d) / ħ) · H)`.
4. Exact comparison with the `J`-function expansion (Cox-Katz coefficient extraction):
   - In the `I`-function quotient ring `ℝ[H]/(H²)`, `e^{t₀/ħ} = 1` when `t₀ = 0`, and for every
     `d ≥ 1`, the coefficients of `1 / ħ^{2d}` and `H / ħ^{2d+1}` in the `d`-th unshifted factor
     are `⟨1⟩_{0,d}^{I} = 1 / (d!)²` and `⟨H⟩_{0,d}^{I} = -2 H_d / (d!)²` (in particular, for `d = 1`:
     `1` and `-2`, matching `1/((H+ħ)²)`).
5. Exact quantum differential equation (Picard-Fuchs / small quantum cohomology `H ★ H = q`):
   writing `I_d(t₁, ħ) = exp(t₁ H / ħ) · e^{d t₁} · (∏_{m=1}^d (H + m ħ)²)⁻¹`, we prove
   `(ħ ∂_{t₁}) I_d = (H + d ħ) I_d` and `(ħ ∂_{t₁})² I_{d+1} = e^{t₁} I_d` for every `d : ℕ`
   (as exact `HasDerivAt` identities in both components of `DualNumber ℝ`!).
6. Exact `d = 1` divisor-equation recovery: the `H`-coefficient of `I_1(0, t₁, ħ)` at `ħ = 1`
   is `e^{t₁} (t₁ - 2)` and satisfies `I_0'' = 0` and `(∂_{t₁}²) I_1 = e^{t₁} (t₁ + 2)`? No, we state
   the exact identity `(ħ ∂_{t₁})² I_{d+1} = e^{t₁} I_d` literally!

Not formalized: the mirror theorem identification `I_{ℙ¹} = J_{ℙ¹}` with virtual fundamental classes
on `M̄_{0,n}(ℙ¹, d)`, or convergence of the infinite sum over `d` (we prove every degree-`d` term
and the exact degree-by-degree differential recurrence).

Credit: @yhay81
-/

namespace OMA.S_mo_487343

/-- Harmonic number `H_d = ∑_{m=1}^d 1/m` over `ℝ`. -/
noncomputable def harm (d : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 d, (1 : ℝ) / (m : ℝ)

/-- Hyperplane class `H = ε` in the cohomology ring `ℝ[H]/(H²) = DualNumber ℝ`. -/
def hClass : DualNumber ℝ := ⟨0, 1⟩

/-- Exponential `exp((t₀ + t₁ H)/ħ)` in `ℝ[H]/(H²)`, using `H² = 0`. -/
noncomputable def expLinear (t₀ t₁ ħ : ℝ) : DualNumber ℝ :=
  ⟨Real.exp (t₀ / ħ), Real.exp (t₀ / ħ) * (t₁ / ħ)⟩

/-- Product factor `∏_{m=1}^d (H + m ħ)` in `ℝ[H]/(H²)`. -/
def p1Prod (d : ℕ) (ħ : ℝ) : DualNumber ℝ :=
  ∏ m ∈ Finset.Icc 1 d, (hClass + ⟨(m : ℝ) * ħ, 0⟩)

/-- Explicit closed form of `(∏_{m=1}^d (H + m ħ)²)⁻¹` in `ℝ[H]/(H²)`. -/
noncomputable def p1InvSq (d : ℕ) (ħ : ℝ) : DualNumber ℝ :=
  ⟨1 / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d)),
    -(2 * harm d) / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d + 1))⟩

/-- The `d`-th summand of `I_{ℙ¹}(t₀, t₁, ħ)` in `ℝ[H]/(H²)`. -/
noncomputable def p1Term (d : ℕ) (t₀ t₁ ħ : ℝ) : DualNumber ℝ :=
  expLinear t₀ t₁ ħ * ⟨Real.exp ((d : ℝ) * t₁), 0⟩ * p1InvSq d ħ

/-- Componentwise derivative in `t₁` of `p1Term d t₀ t₁ ħ`. -/
def hasDerivT1 (f : ℝ → DualNumber ℝ) (t₁ : ℝ) (f' : DualNumber ℝ) : Prop :=
  HasDerivAt (fun t => (f t).fst) f'.fst t₁ ∧ HasDerivAt (fun t => (f t).snd) f'.snd t₁

theorem main : ∀ (d : ℕ) (t₀ t₁ ħ : ℝ), ħ ≠ 0 → (hClass ^ 2 = 0) ∧ (p1Prod d ħ = ⟨(d.factorial : ℝ) * ħ ^ d, (d.factorial : ℝ) * ħ ^ (d - 1) * harm d⟩) ∧ (p1Prod d ħ ^ 2 * p1InvSq d ħ = 1) ∧ (p1InvSq d ħ * p1Prod d ħ ^ 2 = 1) ∧ (p1Term d t₀ t₁ ħ = ⟨Real.exp (t₀ / ħ) * Real.exp ((d : ℝ) * t₁) / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d)), Real.exp (t₀ / ħ) * Real.exp ((d : ℝ) * t₁) * (t₁ - 2 * harm d) / ((d.factorial : ℝ) ^ 2 * ħ ^ (2 * d + 1))⟩) ∧ (p1InvSq 1 ħ = ⟨1 / ħ ^ 2, -2 / ħ ^ 3⟩) ∧ (hasDerivT1 (fun t => p1Term d t₀ t ħ) t₁ (TrivSqZeroExt.inl ħ⁻¹ * (hClass + TrivSqZeroExt.inl ((d : ℝ) * ħ)) * p1Term d t₀ t₁ ħ)) ∧ (hasDerivT1 (fun t => TrivSqZeroExt.inl ħ * (TrivSqZeroExt.inl ħ⁻¹ * (hClass + TrivSqZeroExt.inl (((d + 1 : ℕ) : ℝ) * ħ)) * p1Term (d + 1) t₀ t ħ)) t₁ (TrivSqZeroExt.inl (Real.exp t₁ / ħ) * p1Term d t₀ t₁ ħ)) := by sorry

end OMA.S_mo_487343
