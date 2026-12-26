import Mathlib

/-!
# Residual Reduction Compatibility and Global Trace Recovery for `GL_2(𝔽_p)` Families

Source: https://mathoverflow.net/questions/405137 (question body on necessary
and sufficient conditions for a collection of residual Galois representations
`ρ_p : Gal(ℚ̄/ℚ) → GL_2(𝔽_p)` to be compatible with a motive over `ℚ`).

This statement formalizes three exact compatibility facts:
1. **Reduction mod `p` preserves trace, determinant, and characteristic polynomial:**
   for any `p : ℕ` and any integer matrix `A : Matrix (Fin 2) (Fin 2) ℤ`,
   letting `A_p := A.map (Int.castRingHom (ZMod p))`, we have
   `A_p.trace = (A.trace : ZMod p)`, `A_p.det = (A.det : ZMod p)`, and
   `A_p.charpoly = A.charpoly.map (Int.castRingHom (ZMod p))`.
2. **Unique recovery of global integer traces from residual primes:** for any
   `t₁ t₂ : ℤ`, if `(t₁ : ZMod p) = (t₂ : ZMod p)` for some `p : ℕ` with
   `|t₁ - t₂| < (p : ℤ)` (in particular whenever it holds for infinitely many
   primes `p`), then `t₁ = t₂`.
3. **Oddness forces distinct eigenvalues `±1` for complex conjugation:** over
   any field `K` with `(2 : K) ≠ 0`, any `C : Matrix (Fin 2) (Fin 2) K` with
   `C ^ 2 = 1` and `C.det = -1` satisfies `C.trace = 0` and
   `C.charpoly = Polynomial.X ^ 2 - 1 = (Polynomial.X - 1) * (Polynomial.X + 1)`.

What is not formalized: modularity/Serre-type conjectures or reconstructing a
motive over `ℚ` from residual representations.

Credit: @yhay81
-/

namespace OMA.S_mo_405137

theorem main : (∀ (p : ℕ) (A : Matrix (Fin 2) (Fin 2) ℤ), let Ap := A.map (Int.castRingHom (ZMod p)); Ap.trace = (A.trace : ZMod p) ∧ Ap.det = (A.det : ZMod p) ∧ Ap.charpoly = A.charpoly.map (Int.castRingHom (ZMod p))) ∧ (∀ (t₁ t₂ : ℤ) (p : ℕ), |t₁ - t₂| < (p : ℤ) → (t₁ : ZMod p) = (t₂ : ZMod p) → t₁ = t₂) ∧ (∀ (K : Type) [Field K] (C : Matrix (Fin 2) (Fin 2) K), (2 : K) ≠ 0 → C ^ 2 = 1 → C.det = -1 → C.trace = 0 ∧ C.charpoly = (Polynomial.X - 1) * (Polynomial.X + 1)) := by sorry

end OMA.S_mo_405137
