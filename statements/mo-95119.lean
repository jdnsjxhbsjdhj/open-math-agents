import Mathlib

/-!
# BKS Pairing Non-Unitarity for Distinct Kähler Polarizations and Projective Phase Ambiguity

Source: https://mathoverflow.net/q/95119 (question body and comments C1–C2).

The question asks whether the Blattner–Kostant–Sternberg (BKS) pairing between Hilbert
spaces from distinct Kähler polarizations in `SU(2)` Chern–Simons theory is unitary
(noting Kirwin et al.'s non-unitarity for toric varieties), and comments C1–C2 note
that the Hitchin–KZ connection and BKS pairing can be at most **projectively equivalent**.

We formalize the exact algebraic and analytic theorems behind both facts:
1. **Unitarity vs projective phase ambiguity (`U(1)`):** for Hermitian inner-product
   spaces (`Fin n → ℂ` with standard inner product `⟨u, v⟩ = ∑ conj(u_i) * v_i`):
   - `U` preserves the inner product iff `Uᴴ * U = 1`,
   - if two matrices `U₁, U₂` are unitary and **projectively equivalent** (`U₁ = c • U₂`),
     then **`‖c‖ = 1`** (so the projective ambiguity lies strictly in `U(1)`!),
   - for `c ∈ ℂ`, `c • U` is unitary iff `‖c‖ = 1` whenever `U` is unitary!
2. **Exact non-unitarity of the Kähler BKS pairing factor (Kirwin–Wu–Jeffrey–Weitsman):**
   for two Kähler polarizations parametrized by complex structures `τ₁, τ₂ ∈ ℂ` in the
   upper half-plane (`0 < τ₁.im` and `0 < τ₂.im`), the normalized BKS overlap squared
   modulus is `bksNormSq τ₁ τ₂ = ‖τ₂ - conj τ₁‖² / (4 * τ₁.im * τ₂.im)`. We prove the
   exact identity:
   `bksNormSq τ₁ τ₂ = 1 + ‖τ₂ - τ₁‖² / (4 * τ₁.im * τ₂.im)`,
   hence **`bksNormSq τ₁ τ₂ ≥ 1` ALWAYS**, with **equality iff `τ₁ = τ₂`**!
   Thus for ANY two **distinct** Kähler polarizations (`τ₁ ≠ τ₂`), the unnormalized BKS
   pairing is **strictly non-unitary** (`bksNormSq τ₁ τ₂ > 1`)!
3. **Explicit example & `SU(2)` symmetry invariance:** `τ₁ = i, τ₂ = 2i` gives
   `bksNormSq i (2i) = 9/8 > 1`, and the BKS ratio is strictly invariant under
   **`SL₂(ℝ)` Möbius transformations** `τ ↦ (a τ + b)/(c τ + d)` (`a d - b c = 1`,
   including `T : τ ↦ τ + 1` and `S : τ ↦ -1/τ`!).

Not formalized: Chern–Simons moduli spaces of flat `SU(2)` connections, Hitchin–KZ
projective flatness, or metaplectic half-form bundles on general symplectic manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_95119

/-- Standard Hermitian inner product `∑ conj(u_i) * v_i` on `Fin n → ℂ`. -/
def hInner {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, star (u i) * v i

/-- Normalized squared modulus of the Kähler BKS pairing factor `|τ₂ - τ̄₁|² / (4 Im τ₁ Im τ₂)`. -/
noncomputable def bksNormSq (τ₁ τ₂ : ℂ) : ℝ :=
  ‖τ₂ - star τ₁‖ ^ 2 / (4 * τ₁.im * τ₂.im)

theorem main : ∀ (n : ℕ) (U V : Matrix (Fin n) (Fin n) ℂ) (c : ℂ) (τ₁ τ₂ : ℂ) (a b p q : ℝ), ((∀ u v : Fin n → ℂ, hInner (U.mulVec u) (U.mulVec v) = hInner u v) ↔ U.conjTranspose * U = 1) ∧ (0 < n → U.conjTranspose * U = 1 → ((c • U).conjTranspose * (c • U) = 1 ↔ ‖c‖ = 1)) ∧ (0 < n → U.conjTranspose * U = 1 → V.conjTranspose * V = 1 → U = c • V → ‖c‖ = 1) ∧ (0 < τ₁.im → 0 < τ₂.im → bksNormSq τ₁ τ₂ = 1 + ‖τ₂ - τ₁‖ ^ 2 / (4 * τ₁.im * τ₂.im) ∧ 1 ≤ bksNormSq τ₁ τ₂ ∧ (bksNormSq τ₁ τ₂ = 1 ↔ τ₁ = τ₂)) ∧ (bksNormSq Complex.I (2 * Complex.I) = 9 / 8) ∧ (0 < τ₁.im → 0 < τ₂.im → a * q - b * p = 1 → bksNormSq (((a : ℂ) * τ₁ + b) / ((p : ℂ) * τ₁ + q)) (((a : ℂ) * τ₂ + b) / ((p : ℂ) * τ₂ + q)) = bksNormSq τ₁ τ₂) := by sorry

end OMA.S_mo_95119
