import Mathlib

/-!
# Hopf fibrations `S³ → SO(3) → S²`, `S⁷ → S⁴`, `S¹⁵ → S⁸` from `ℂ, ℍ, 𝕆` and the non-associativity of `𝕆`

Source: https://mathoverflow.net/questions/369383
- Question body: Studies the evaluation map `G_n → S^{n-1}` (where `G_n` is the space of
  homotopy equivalences of `S^{n-1}`) and the Hopf invariants of elements in the image of
  `π_{4m-1} G_{2m+1} → π_{4m-1} S^{2m}`:
  - For `m = 1`, the classical Hopf fibration `S³ → S²` factors through the evaluation map
    `SO(3) → S²` via the double cover `S³ → SO(3)`.
  - For `m = 2`, the quaternionic Hopf fibration `S⁷ → S⁴` gives a generator of Hopf
    invariant `1`, with `ℍℙ²` and `ℍℙ³` existing because `ℍ` is associative.
  - For `m = 4`, the octonionic Hopf fibration `S¹⁵ → S⁸` gives a generator of Hopf
    invariant `1`, while `𝕆` fails to be associative (reflecting the non-existence of
    `𝕆ℙ³`).

Formalized as exact self-contained theorems over `ℝ`:
1. Complex Hopf fibration `hC : ℂ × ℂ → ℝ × ℂ`, `(z₀, z₁) ↦ (‖z₀‖² - ‖z₁‖², 2 z₀ conj z₁)`:
   maps `S³` to `S²`, is invariant under the unit-circle `S¹`-action `u · (z₀, z₁) = (u z₀, u z₁)`,
   acts transitively on every fiber in `S³`, and factors through the unit-quaternion double
   cover `qRot : S³ → SO(3)` followed by the evaluation map `R ↦ R e_3` on `S²` (with kernel
   `{±1}`).
2. Quaternionic Hopf fibration `hH : ℍ × ℍ → ℝ × ℍ`, `(p, q) ↦ (‖p‖² - ‖q‖², 2 p q*)`:
   maps `S⁷` to `S⁴`, is invariant under the right `S³`-action `u · (p, q) = (p u, q u)`,
   acts transitively on every fiber in `S⁷`, and the rank-1 Hermitian projector construction
   for `ℍℙ²` yields idempotent Hermitian trace-1 matrices `P² = P, P* = P, tr P = 1` from
   every unit vector in `ℍ³`.
3. Octonionic Hopf fibration `hO : 𝕆 × 𝕆 → ℝ × 𝕆` (using Cayley-Dickson octonions
   `𝕆 = ℍ × ℍ` with Degen 8-square norm multiplicativity): maps `S¹⁵` to `S⁸`, has exact
   norm-preserving left/right multiplication by unit octonions, admits exact fiber points
   over `(1, 0)` and `(0, 1)`, and satisfies the genuine non-associativity obstruction
   `(e_1 e_2) e_4 = -e_1 (e_2 e_4) ≠ e_1 (e_2 e_4)` (unlike `ℂ` and `ℍ`, which are associative).

Not formalized: homotopy groups `π_{4m-1} G_{2m+1}`, Whitehead products in EHP sequences,
`12`-divisibility for `π_7 SO(5) → π_7 S⁴`, or topological non-existence of `𝕆ℙ³`.

Credit: @yhay81
-/

namespace OMA.S_mo_369383

/-- Real quaternions `ℍ = Quaternion ℝ`. -/
abbrev H := Quaternion ℝ

/-- Cayley-Dickson octonions `𝕆 = ℍ × ℍ`. -/
abbrev O := H × H

/-- Quaternionic norm squared `a² + b² + c² + d²`. -/
noncomputable def hNormSq (q : H) : ℝ :=
  q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

/-- Cayley-Dickson multiplication `(a, b) (c, d) = (a c - d* b, d a + b c*)`. -/
noncomputable def oMul (x y : O) : O :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

/-- Cayley-Dickson conjugation `(a, b)* = (a*, -b)`. -/
noncomputable def oConj (x : O) : O :=
  (star x.1, -x.2)

/-- Octonionic norm squared `‖a‖² + ‖b‖²`. -/
noncomputable def oNormSq (x : O) : ℝ :=
  hNormSq x.1 + hNormSq x.2

/-- Complex Hopf map `ℂ × ℂ → ℝ × ℂ`. -/
noncomputable def hC (z : ℂ × ℂ) : ℝ × ℂ :=
  (Complex.normSq z.1 - Complex.normSq z.2, 2 * star z.1 * z.2)

/-- Quaternionic Hopf map `ℍ × ℍ → ℝ × ℍ`. -/
noncomputable def hH (x : H × H) : ℝ × H :=
  (hNormSq x.1 - hNormSq x.2, (2 : ℝ) • (x.1 * star x.2))

/-- Octonionic Hopf map `𝕆 × 𝕆 → ℝ × 𝕆`. -/
noncomputable def hO (x : O × O) : ℝ × O :=
  (oNormSq x.1 - oNormSq x.2, ((2 : ℝ) • (oMul x.1 (oConj x.2)).1, (2 : ℝ) • (oMul x.1 (oConj x.2)).2))

/-- Embedding of `ℂ × ℂ` into `ℍ` via `(a + b i, c + d i) ↦ (a, -b, -d, c) = z* + i w j`. -/
noncomputable def pairToH (z : ℂ × ℂ) : H :=
  ⟨z.1.re, -z.1.im, -z.2.im, z.2.re⟩

/-- Embedding of `ℝ × ℂ` into pure imaginary quaternions via `(t, u + v i) ↦ (0, t, u, v)`. -/
noncomputable def s2ToPureH (p : ℝ × ℂ) : H :=
  ⟨0, p.1, p.2.re, p.2.im⟩

/-- Standard `SO(3)` rotation matrix associated to a quaternion `q` acting on pure imaginary `ℍ`. -/
noncomputable def qRotVec (q v : H) : H :=
  q * v * star q

/-- Matrix representation of `v ↦ q v q*` on the `(i, j, k)` basis of pure imaginary `ℍ`. -/
noncomputable def qRotMat (q : H) : Matrix (Fin 3) (Fin 3) ℝ :=
  let basis : Fin 3 → H := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
  let coords : H → Fin 3 → ℝ := fun w => ![w.imI, w.imJ, w.imK]
  Matrix.of fun a b => coords (qRotVec q (basis b)) a

/-- Rank-1 quaternionic Hermitian projector `P(v) = v v*` on `ℍ³`. -/
noncomputable def hProj (v : Fin 3 → H) : Matrix (Fin 3) (Fin 3) H :=
  Matrix.of fun i j => v i * star (v j)

/-- Octonion basis elements `e_1 = (i, 0)`, `e_2 = (j, 0)`, `e_4 = (0, 1)`. -/
noncomputable def e1O : O := (⟨0, 1, 0, 0⟩, 0)
noncomputable def e2O : O := (⟨0, 0, 1, 0⟩, 0)
noncomputable def e4O : O := (0, 1)

theorem main : ((∀ z : ℂ × ℂ, Complex.normSq z.1 + Complex.normSq z.2 = 1 → (hC z).1 ^ 2 + Complex.normSq (hC z).2 = 1) ∧ (∀ u : ℂ, Complex.normSq u = 1 → ∀ z : ℂ × ℂ, hC (u * z.1, u * z.2) = hC z) ∧ (∀ z w : ℂ × ℂ, Complex.normSq z.1 + Complex.normSq z.2 = 1 → Complex.normSq w.1 + Complex.normSq w.2 = 1 → hC z = hC w → ∃ u : ℂ, Complex.normSq u = 1 ∧ w = (u * z.1, u * z.2)) ∧ (∀ q : H, hNormSq q = 1 → (qRotMat q).transpose * qRotMat q = 1 ∧ (qRotMat q).det = 1 ∧ (qRotMat q = 1 ↔ q = 1 ∨ q = -1)) ∧ (∀ z : ℂ × ℂ, qRotVec (pairToH z) ⟨0, 1, 0, 0⟩ = s2ToPureH (hC z)) ∧ (∀ z : ℂ × ℂ, (qRotMat (pairToH z)).mulVec ![1, 0, 0] = ![(hC z).1, (hC z).2.re, (hC z).2.im])) ∧ ((∀ x : H × H, hNormSq x.1 + hNormSq x.2 = 1 → (hH x).1 ^ 2 + hNormSq (hH x).2 = 1) ∧ (∀ u : H, hNormSq u = 1 → ∀ x : H × H, hH (x.1 * u, x.2 * u) = hH x) ∧ (∀ x y : H × H, hNormSq x.1 + hNormSq x.2 = 1 → hNormSq y.1 + hNormSq y.2 = 1 → hH x = hH y → ∃ u : H, hNormSq u = 1 ∧ y = (x.1 * u, x.2 * u)) ∧ (∀ v : Fin 3 → H, (∑ i : Fin 3, hNormSq (v i)) = 1 → hProj v * hProj v = hProj v ∧ (∀ i j, hProj v j i = star (hProj v i j)) ∧ (∑ i : Fin 3, hProj v i i) = 1)) ∧ ((∀ x y : O, oNormSq (oMul x y) = oNormSq x * oNormSq y) ∧ (∀ x : O × O, oNormSq x.1 + oNormSq x.2 = 1 → (hO x).1 ^ 2 + oNormSq (hO x).2 = 1) ∧ (∀ u : O, oNormSq u = 1 → ∀ x : O, oNormSq (oMul u x) = oNormSq x ∧ oNormSq (oMul x u) = oNormSq x) ∧ (∀ x : O × O, oNormSq x.1 + oNormSq x.2 = 1 → (hO x = (1, (0, 0)) ↔ x.2 = (0, 0) ∧ oNormSq x.1 = 1) ∧ (hO x = (-1, (0, 0)) ↔ x.1 = (0, 0) ∧ oNormSq x.2 = 1)) ∧ (oMul (oMul e1O e2O) e4O = (-(oMul e1O (oMul e2O e4O)).1, -(oMul e1O (oMul e2O e4O)).2) ∧ oMul (oMul e1O e2O) e4O ≠ oMul e1O (oMul e2O e4O))) := by sorry

end OMA.S_mo_369383
