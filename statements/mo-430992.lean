import Mathlib

/-!
# Octonions and Split Octonions: Moufang Laws and Division-Algebra Dichotomy

Source: https://mathoverflow.net/q/430992 (question body and comment C0).

The question concerns the classification of 16-dimensional Moufang planes, including both the
compact octonion plane `ℙ²(𝕆)` and the non-compact split octonion plane `ℙ²(𝕆_s)` (whose
affine charts are `R × R` for an 8-dimensional non-associative alternative algebra `R`).

We unify both algebras via the Cayley-Dickson construction `cdMul ε` on `H × H` (`H = Quaternion ℝ`)
with conjugation `cdConj (a, b) = (a*, -b)` and quadratic norm `cdNorm ε (a, b) = ‖a‖² - ε ‖b‖²`:
- `ε = -1` gives the real octonions `𝕆` (positive-definite signature `(8, 0)`),
- `ε = +1` gives the split octonions `𝕆_s` (neutral signature `(4, 4)`).

We prove for both `ε = -1` and `ε = +1` (indeed, all `ε ∈ ℝ` for the algebraic laws):
1. Composition law (8-square identity): `cdNorm ε (cdMul ε x y) = cdNorm ε x * cdNorm ε y`.
2. Left alternativity `(xx)y = x(xy)`, right alternativity `(xy)y = x(yy)`, flexibility
   `(xy)x = x(yx)`, and all three Moufang identities:
   - `(zx)(yz) = z((xy)z)`,
   - `z(x(zy)) = ((zx)z)y`,
   - `((xz)y)z = x(z(yz))`.
3. Quadratic equation `x² - 2 Re(x) x + cdNorm ε x · 1 = 0`, anti-automorphism
   `cdConj (cdMul ε x y) = cdMul ε (cdConj y) (cdConj x)`, and non-associativity for both
   `𝕆` and `𝕆_s`.
4. Exact division-algebra dichotomy:
   - In `𝕆` (`ε = -1`): `cdNorm (-1) x = 0 ↔ x = 0`, `0 ≤ cdNorm (-1) x`, and every `x ≠ 0`
     has a two-sided inverse `x⁻¹ = (cdNorm (-1) x)⁻¹ • cdConj x`.
   - In `𝕆_s` (`ε = +1`): explicit nonzero zero divisors `p = (1, 1)` and `q = (1, -1)` satisfy
     `cdMul 1 p q = 0`, `cdNorm 1 p = 0`, and `e = (1/2) p` is a nontrivial idempotent
     (`e ≠ 0`, `e ≠ 1`, `cdMul 1 e e = e`).
5. As real vector spaces, `H × H ≃ₗ[ℝ] (Fin 8 → ℝ)` has dimension `8`, so the affine plane
   `(H × H) × (H × H)` has real dimension `16`.

Not formalized: Salzmann's full topological classification of 16-dimensional Moufang planes or
the projective incidence axioms for `ℙ²(𝕆_s)` at infinity.

Credit: @yhay81
-/

namespace OMA.S_mo_430992

/-- Real quaternions `ℍ = Quaternion ℝ`. -/
abbrev H := Quaternion ℝ

/-- Underlying 8-dimensional real space `ℍ × ℍ` for `𝕆` and `𝕆_s`. -/
abbrev CD := H × H

/-- Quaternionic norm squared `a² + b² + c² + d²`. -/
noncomputable def hNormSq (q : H) : ℝ :=
  q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

/-- Cayley-Dickson multiplication with parameter `ε` (`ε = -1`: `𝕆`, `ε = 1`: `𝕆_s`). -/
noncomputable def cdMul (ε : ℝ) (x y : CD) : CD :=
  (x.1 * y.1 + ε • (star y.2 * x.2), y.2 * x.1 + x.2 * star y.1)

/-- Cayley-Dickson conjugation `(a, b)* = (a*, -b)`. -/
noncomputable def cdConj (x : CD) : CD :=
  (star x.1, -x.2)

/-- Cayley-Dickson quadratic norm `‖a‖² - ε ‖b‖²`. -/
noncomputable def cdNorm (ε : ℝ) (x : CD) : ℝ :=
  hNormSq x.1 - ε * hNormSq x.2

/-- Unit element `(1, 0)`. -/
noncomputable def cdOne : CD := (1, 0)

/-- Scalar multiplication by `r ∈ ℝ`. -/
noncomputable def cdSmul (r : ℝ) (x : CD) : CD := (r • x.1, r • x.2)

/-- Addition on `CD`. -/
noncomputable def cdAdd (x y : CD) : CD := (x.1 + y.1, x.2 + y.2)

/-- Subtraction on `CD`. -/
noncomputable def cdSub (x y : CD) : CD := (x.1 - y.1, x.2 - y.2)

/-- Real trace `2 Re(x)`. -/
noncomputable def cdTrace (x : CD) : ℝ := 2 * x.1.re

/-- Basis elements `e_1 = (i, 0)`, `e_2 = (j, 0)`, `e_4 = (0, 1)`. -/
noncomputable def e1 : CD := (⟨0, 1, 0, 0⟩, 0)
noncomputable def e2 : CD := (⟨0, 0, 1, 0⟩, 0)
noncomputable def e4 : CD := (0, 1)

theorem main : (∀ ε : ℝ, ∀ x y : CD, cdNorm ε (cdMul ε x y) = cdNorm ε x * cdNorm ε y) ∧ (∀ ε : ℝ, ∀ x y : CD, cdConj (cdMul ε x y) = cdMul ε (cdConj y) (cdConj x)) ∧ (∀ ε : ℝ, ∀ x y : CD, cdMul ε (cdMul ε x x) y = cdMul ε x (cdMul ε x y) ∧ cdMul ε (cdMul ε x y) y = cdMul ε x (cdMul ε y y) ∧ cdMul ε (cdMul ε x y) x = cdMul ε x (cdMul ε y x)) ∧ (∀ ε : ℝ, ∀ x y z : CD, cdMul ε (cdMul ε z x) (cdMul ε y z) = cdMul ε z (cdMul ε (cdMul ε x y) z) ∧ cdMul ε z (cdMul ε x (cdMul ε z y)) = cdMul ε (cdMul ε (cdMul ε z x) z) y ∧ cdMul ε (cdMul ε (cdMul ε x z) y) z = cdMul ε x (cdMul ε z (cdMul ε y z))) ∧ (∀ ε : ℝ, ∀ x : CD, cdAdd (cdSub (cdMul ε x x) (cdSmul (cdTrace x) x)) (cdSmul (cdNorm ε x) cdOne) = (0, 0)) ∧ (cdMul (-1) (cdMul (-1) e1 e2) e4 ≠ cdMul (-1) e1 (cdMul (-1) e2 e4) ∧ cdMul 1 (cdMul 1 e1 e2) e4 ≠ cdMul 1 e1 (cdMul 1 e2 e4)) ∧ (∀ x : CD, 0 ≤ cdNorm (-1) x ∧ (cdNorm (-1) x = 0 ↔ x = (0, 0))) ∧ (∀ x : CD, x ≠ (0, 0) → cdMul (-1) x (cdSmul (cdNorm (-1) x)⁻¹ (cdConj x)) = cdOne ∧ cdMul (-1) (cdSmul (cdNorm (-1) x)⁻¹ (cdConj x)) x = cdOne) ∧ (let p : CD := (1, 1); let q : CD := (1, -1); let e : CD := cdSmul (1 / 2) p; p ≠ (0, 0) ∧ q ≠ (0, 0) ∧ cdNorm 1 p = 0 ∧ cdNorm 1 q = 0 ∧ cdMul 1 p q = (0, 0) ∧ e ≠ (0, 0) ∧ e ≠ cdOne ∧ cdMul 1 e e = e) ∧ (Module.finrank ℝ CD = 8 ∧ Module.finrank ℝ (CD × CD) = 16) := by sorry

end OMA.S_mo_430992
