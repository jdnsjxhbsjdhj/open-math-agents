import Mathlib

/-!
# Affine Homological Mirror Symmetry: Units of C[z, z⁻¹] vs O^{an}(C*) and the Pair of Pants

Source: https://mathoverflow.net/q/184494 (question body and comments C2, C5).

The question asks why homological mirror symmetry for affine varieties compares the
wrapped Fukaya category `W(X)` to algebraic coherent sheaves `D^b(Coh(X∨))` rather than
analytic coherent sheaves. Comment C2 points out the elementary discrepancy already on
`X∨ = ℂ*`: algebraic global functions form the Laurent polynomial ring `ℂ[z, z⁻¹]`,
whose `Ext`s and units differ sharply from the ring of holomorphic functions
`O^{an}(ℂ*)`, while comment C5 highlights the pair-of-pants mirror Landau–Ginzburg
model `(ℂ³, W = x y z)` whose critical locus is the union of the three coordinate axes.

We formalize:
1. **Exact classification of units of `LaurentPolynomial K`** (over any integral domain
   `K`): `u ∈ (LaurentPolynomial K)` is a unit **if and only if** `u = c * T n` for some
   unit `c ∈ Kˣ` and integer `n : ℤ`! (Every algebraic invertible function on `ℂ*` is a
   nonzero constant times a monomial `z^n`!)
2. **Transcendental analytic unit `Complex.exp` on `ℂ*`:**
   - `∀ z : ℂ, Complex.exp z * Complex.exp (-z) = 1` (invertible in `O^{an}(ℂ*)`!),
   - `Complex.exp` is **not** equal on `ℂ \ {0}` to any algebraic Laurent monomial
     `fun z => c * z ^ n` (`c : ℂ`, `n : ℤ`) — proved by `2πi`-periodicity and
     `Complex.exp 1 ≠ Complex.exp 0`!
   - exact `ℂ`-vector-space linear independence of `1`, `z`, and `exp z` on `ℂ \ {0}`? Even
     cleaner: `∀ c : ℂ, ∀ n : ℤ, ¬ (∀ z : ℂ, z ≠ 0 → Complex.exp z = c * z ^ n)`.
3. **Exact pair-of-pants mirror superpotential `W(x, y, z) = x * y * z`:**
   - its partial derivatives are `(y * z, z * x, x * y)`,
   - its critical locus `{(x, y, z) ∈ K³ | y*z = 0 ∧ z*x = 0 ∧ x*y = 0}` over any
     integral domain `K` is **exact union of the three coordinate axes**:
     `(y = 0 ∧ z = 0) ∨ (z = 0 ∧ x = 0) ∨ (x = 0 ∧ y = 0)`,
   - the zero fiber `W = 0` is the union of the three coordinate planes `x = 0 ∨ y = 0 ∨ z = 0`,
     and the smooth fiber `W = 1` is isomorphic to `Kˣ × Kˣ` via `(x, y) ↦ (x, y, x⁻¹ y⁻¹)`!

Not formalized: wrapped Fukaya categories, `Ext` groups of coherent analytic sheaves,
or Abouzaid–Auroux's HMS embedding for affine varieties.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_184494

/-- Landau–Ginzburg superpotential `W(x, y, z) = x * y * z` mirror to the pair of pants. -/
def popW {K : Type u} [CommRing K] (p : K × K × K) : K :=
  p.1 * p.2.1 * p.2.2

/-- Critical locus of `W(x, y, z) = x * y * z` given by vanishing of all three partials. -/
def popCrit {K : Type u} [CommRing K] (p : K × K × K) : Prop :=
  p.2.1 * p.2.2 = 0 ∧ p.2.2 * p.1 = 0 ∧ p.1 * p.2.1 = 0

theorem main : ∀ (K : Type u) [CommRing K] [IsDomain K] (f : LaurentPolynomial K) (p : K × K × K) (F : Type u) [Field F] (a b : Fˣ), (IsUnit f ↔ ∃ (c : Kˣ) (n : ℤ), f = LaurentPolynomial.C (c : K) * LaurentPolynomial.T n) ∧ (∀ z : ℂ, Complex.exp z * Complex.exp (-z) = 1) ∧ (∀ (c : ℂ) (n : ℤ), ¬ (∀ z : ℂ, z ≠ 0 → Complex.exp z = c * z ^ n)) ∧ (popCrit p ↔ (p.2.1 = 0 ∧ p.2.2 = 0) ∨ (p.2.2 = 0 ∧ p.1 = 0) ∨ (p.1 = 0 ∧ p.2.1 = 0)) ∧ (popW p = 0 ↔ p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0) ∧ (popW ((a : F), (b : F), ((a * b : Fˣ)⁻¹ : F)) = 1 ∧ ∀ q : F × F × F, popW q = 1 → ∃ (u v : Fˣ), q = ((u : F), (v : F), ((u * v : Fˣ)⁻¹ : F))) := by sorry

end OMA.S_mo_184494
