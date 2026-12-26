import Mathlib

/-!
# Gravitational Chern-Simons Framing Shift and 24-Fold Phase Periodicity

Source: https://mathoverflow.net/q/210155 (question body and comment C0).

In Witten's 1989 paper on the Jones polynomial, shifting the framing (tangent-bundle
trivialization) of a closed oriented 3-manifold `M` by `s ∈ ℤ` units transforms:
- the gravitational Chern-Simons action by `I(g) ↦ I(g) + 2πs` (eq. 2.21), and
- the Chern-Simons partition function at level `k` for gauge group `G` by
  `Z ↦ Z · exp(2πi s c / 24)` (eq. 2.25), where `c = k · dim(g) / (k + h∨)` is the
  Sugawara central charge of the affine current algebra.
Comment C0 also notes that the generator `[S³] = [SU(2)]` of the framed bordism group
`Ω₃^{fr} ≅ ℤ/24` has order `24`.

We formalize:
1. **Exact action & exponential invariance (eq. 2.21):** `I + 2πs` preserves `exp(i I)`
   for every `s : ℤ`.
2. **Exact framing phase homomorphism & 24-fold periodicity (eq. 2.25):**
   - `phase(c, s₁ + s₂) = phase(c, s₁) * phase(c, s₂)` and `phase(c, 0) = 1`,
   - `|phase(c, s)| = 1` (pure unit-circle phase, preserving `‖Z‖`),
   - for any integer central charge `c : ℤ`, `phase(c, s + 24) = phase(c, s)` and
     `phase(c, 1) ^ 24 = 1`,
   - at `SU(2)` level `k = 1` (`c = 1`), `phase(1, 1) = exp(πi / 12)` has **exact**
     multiplicative order `24` (`phase(1, s) = 1 ↔ 24 ∣ s`).
3. **Sugawara central charge `c(k, d, h∨) = k d / (k + h∨)` for `SU(N)` (`d = N² - 1, h∨ = N`):**
   - `0 ≤ c < N² - 1` for all `k : ℕ`, `N ≥ 2`,
   - exact value `c = 1` for `SU(2)` at `k = 1`, `c = 3/2` at `k = 2`,
   - exact value `c = 2` for `SU(3)` at `k = 1`,
   - level-rank symmetry `c(SU(N)_k) + c(SU(k)_N) = N k - 1` for all `N, k ≥ 1`!
4. **Framed bordism generator order in `ZMod 24`:** `orderOf (1 : ZMod 24) = 24`.

Not formalized: the CFT modular-transformation derivation of eq. (2.25), the
3-manifold framing bundle geometry, or the proof of `Ω₃^{fr} ≅ ℤ/24`.

Credit: @yhay81
-/

namespace OMA.S_mo_210155

/-- Framing phase factor `exp(2πi s c / 24)` from Witten eq. (2.25). -/
noncomputable def framingPhase (c : ℝ) (s : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((s : ℂ) * (c : ℂ) / 24))

/-- Sugawara central charge `c = k · d / (k + h∨)`. -/
noncomputable def sugawaraC (k d hdual : ℝ) : ℝ :=
  k * d / (k + hdual)

theorem main : ∀ (I c : ℝ) (s s₁ s₂ : ℤ) (m : ℤ) (Z : ℂ) (N k : ℕ), (Complex.exp (Complex.I * ((I + 2 * Real.pi * (s : ℝ) : ℝ) : ℂ)) = Complex.exp (Complex.I * (I : ℂ))) ∧ (framingPhase c 0 = 1) ∧ (framingPhase c (s₁ + s₂) = framingPhase c s₁ * framingPhase c s₂) ∧ (‖framingPhase c s * Z‖ = ‖Z‖) ∧ (framingPhase (m : ℝ) (s + 24) = framingPhase (m : ℝ) s) ∧ (framingPhase (m : ℝ) 1 ^ 24 = 1) ∧ (framingPhase 1 s = 1 ↔ (24 : ℤ) ∣ s) ∧ (sugawaraC 1 3 2 = 1 ∧ sugawaraC 2 3 2 = (3 / 2 : ℝ) ∧ sugawaraC 1 8 3 = 2) ∧ (2 ≤ N → 0 ≤ sugawaraC (k : ℝ) ((N : ℝ) ^ 2 - 1) (N : ℝ) ∧ sugawaraC (k : ℝ) ((N : ℝ) ^ 2 - 1) (N : ℝ) < (N : ℝ) ^ 2 - 1) ∧ (1 ≤ N → 1 ≤ k → sugawaraC (k : ℝ) ((N : ℝ) ^ 2 - 1) (N : ℝ) + sugawaraC (N : ℝ) ((k : ℝ) ^ 2 - 1) (k : ℝ) = (N : ℝ) * (k : ℝ) - 1) ∧ (addOrderOf (1 : ZMod 24) = 24) := by sorry

end OMA.S_mo_210155
