import Mathlib

/-!
# Vanishing of `η`-Invariants for Symmetric Spectra and `Pin⁻` Quadratic Refinements

Source: https://mathoverflow.net/questions/211381 (comments noting that a
symmetric Dirac spectrum has vanishing `η`-invariant, and citing Kirby–Taylor
Lemma 3.6 expressing the `Pin⁻` surface invariant as a Gauss sum of a `ℤ/4`-valued
quadratic refinement).

This statement formalizes:
1. Symmetric-spectrum vanishing: for any finite real spectrum `λ : Fin m → ℝ`
   admitting a permutation `σ : Equiv.Perm (Fin m)` with `λ (σ i) = -λ i`, the
   regularized `η`-sum `∑ i, (if 0 < λ i then 1 else if λ i < 0 then -1 else 0) * |λ i| ^ (-s)`
   equals `0` for every `s : ℝ`.
2. `Pin⁻` quadratic refinement: for a bilinear form `b : V → V → ZMod 2` on an
   `𝔽₂`-vector space (i.e., `2 • x = 0`) and a function `q : V → ZMod 4`
   satisfying `q (x + y) = q x + q y + 2 * (b x y).val`, we have `q 0 = 0`,
   `q (-x) = q x`, and `2 * q x = 2 * (b x x).val` in `ZMod 4`.
3. Arf-invariant Gauss sums on `ZMod 2 × ZMod 2`: the standard form
   `q₀(x, y) := (2 * (x.val * y.val) : ZMod 4)` has Gauss sum
   `∑ p, Complex.I ^ (q₀ p).val = 2`, while the Arf-`1` form
   `q₁(x, y) := (2 * (x.val + y.val + x.val * y.val) : ZMod 4)` (the Arf-`1` spin quadratic form) has Gauss sum `-2`.

What is not formalized: Dirac operators on Riemann surfaces, the APS index
theorem, or `Pin⁻` cobordism classification.

Credit: @yhay81
-/

namespace OMA.S_mo_211381

theorem main : (∀ (m : ℕ) (lam : Fin m → ℝ) (σ : Equiv.Perm (Fin m)), (∀ i, lam (σ i) = -lam i) → ∀ s : ℝ, (∑ i : Fin m, (if 0 < lam i then (1 : ℝ) else if lam i < 0 then -1 else 0) * |lam i| ^ (-s)) = 0) ∧ (∀ (V : Type) [AddCommGroup V] (b : V → V → ZMod 2) (q : V → ZMod 4), (∀ x : V, x + x = 0) → b 0 0 = 0 → (∀ x y : V, q (x + y) = q x + q y + (2 * (b x y).val : ZMod 4)) → q 0 = 0 ∧ (∀ x : V, q (-x) = q x) ∧ (∀ x : V, 2 * q x = (2 * (b x x).val : ZMod 4))) ∧ (let q0 : ZMod 2 × ZMod 2 → ZMod 4 := fun p ↦ (2 * (p.1.val * p.2.val) : ZMod 4); let q1 : ZMod 2 × ZMod 2 → ZMod 4 := fun p ↦ (2 * (p.1.val + p.2.val + p.1.val * p.2.val) : ZMod 4); (∑ p : ZMod 2 × ZMod 2, Complex.I ^ (q0 p).val) = 2 ∧ (∑ p : ZMod 2 × ZMod 2, Complex.I ^ (q1 p).val) = -2) := by sorry

end OMA.S_mo_211381
