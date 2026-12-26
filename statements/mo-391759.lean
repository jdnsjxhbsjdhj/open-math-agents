import Mathlib

/-!
# Constancy of Hodge Numbers in Variations of Mixed Hodge Structures (MO 391759)

Source: https://mathoverflow.net/q/391759
Claims live in Question body (and standard argument for local constancy of Hodge numbers from
upper semicontinuity + constant total dimension):
- For a finite-dimensional `ℂ`-vector space `V` equipped with a decreasing filtration `F`, the
  graded piece dimensions sum to `finrank ℂ V`.
- For an increasing weight filtration `W` with decreasing Hodge filtrations `F_w` on each graded
  quotient `W_w / W_{w-1}`, the double sum of Hodge numbers equals `finrank ℂ V`.
- For a family of nonnegative integer functions `h : T → (ℤ × ℤ) → ℕ` on a topological space `T`
  indexed by a finite set `I`, if each `t ↦ h t idx` is upper semicontinuous and the total sum
  `t ↦ ∑ idx ∈ I, h t idx` is locally constant, then every `t ↦ h t idx` is locally constant,
  hence globally constant when `T` is preconnected.
- Sharpness witness on `ℝ`: if only one of two summands is upper semicontinuous at `0` while
  their sum is constant (`= 2`), the individual summand can still jump at `0`.

What is not stated: Grauert's semicontinuity theorem for coherent cohomology, the degeneration of
the Hodge-to-de Rham spectral sequence, or admissibility of variations of mixed Hodge structures.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_391759

/-- Dimension jump of a decreasing filtration `F` at index `p`. -/
noncomputable def grDecDim {V : Type u} [AddCommGroup V] [Module ℂ V]
    (F : ℤ → Submodule ℂ V) (p : ℤ) : ℕ :=
  Module.finrank ℂ (F p) - Module.finrank ℂ (F (p + 1))

/-- Telescoping sum for a decreasing filtration, double-graded sum for a mixed Hodge filtration,
local/global constancy from upper semicontinuity and locally constant total sum, and a sharpness
witness on `ℝ`. -/
theorem main : (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (F : ℤ → Submodule ℂ V) (a b : ℤ), a ≤ b → Antitone F → F a = ⊤ → F b = ⊥ → ∑ p ∈ Finset.Ico a b, grDecDim F p = Module.finrank ℂ V) ∧ (∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (W : ℤ → Submodule ℂ V) (a b c d : ℤ), a ≤ b → c ≤ d → Monotone W → W (a - 1) = ⊥ → W (b - 1) = ⊤ → ∀ (F : ∀ w : ℤ, ℤ → Submodule ℂ (W w ⧸ (W (w - 1)).comap (W w).subtype)), (∀ w, Antitone (F w) ∧ F w c = ⊤ ∧ F w d = ⊥) → ∑ w ∈ Finset.Ico a b, ∑ p ∈ Finset.Ico c d, grDecDim (F w) p = Module.finrank ℂ V) ∧ (∀ (T : Type u) [TopologicalSpace T] (I : Finset (ℤ × ℤ)) (h : T → ℤ × ℤ → ℕ), (∀ idx ∈ I, ∀ t₀ : T, ∃ U : Set T, IsOpen U ∧ t₀ ∈ U ∧ ∀ t ∈ U, h t idx ≤ h t₀ idx) → IsLocallyConstant (fun t : T => ∑ idx ∈ I, h t idx) → (∀ idx ∈ I, IsLocallyConstant (fun t : T => h t idx)) ∧ (PreconnectedSpace T → ∀ idx ∈ I, ∀ t₁ t₂ : T, h t₁ idx = h t₂ idx)) ∧ ∃ h : ℝ → Bool → ℕ, (∀ t : ℝ, h t true + h t false = 2) ∧ (∃ U : Set ℝ, IsOpen U ∧ (0 : ℝ) ∈ U ∧ ∀ t ∈ U, h t true ≤ h 0 true) ∧ ¬ (∀ t₁ t₂ : ℝ, h t₁ true = h t₂ true) := by sorry

end OMA.S_mo_391759
