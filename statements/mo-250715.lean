import Mathlib

/-!
# Cayley-Dickson octonions `𝕆`, Degen 8-square identity, alternativity, and `Aut(𝕆)`

Source: https://mathoverflow.net/questions/250715
- Question body: Discusses Sir Michael Atiyah's remark on the "Galois group of the octonions"
  (the automorphism group `Aut(𝕆) = G₂` of the octonion algebra).

Formalized as exact self-contained theorems in Mathlib using `Quaternion ℝ`:
1. The Cayley-Dickson octonion algebra `Oct` realized as `Quaternion ℝ × Quaternion ℝ` with
   multiplication `(a, b) * (c, d) = (a * c - star d * b, d * a + b * star c)` and conjugation
   `octConj (a, b) = (star a, -b)`, and squared norm `octNormSq (a, b) = normSq a + normSq b`.
2. Fundamental composition-algebra laws:
   - `octConj` is an anti-involution (`octConj (octConj x) = x`, `octConj (x * y) = octConj y * octConj x`),
   - **Degen 8-square norm multiplicativity**: `octNormSq (x * y) = octNormSq x * octNormSq y`,
   - **Division algebra**: `x * y = 0 → x = 0 ∨ y = 0`, and every `x ≠ 0` has an explicit two-sided
     inverse `(octNormSq x)⁻¹ • octConj x`,
   - **Alternativity**: `x * (x * y) = (x * x) * y` and `(x * y) * y = x * (y * y)` (and flexibility
     `x * (y * x) = (x * y) * x`),
   - **Non-associativity** (strictly distinguishing `𝕆` from `ℝ, ℂ, ℍ`): `(e₁ * e₂) * e₄ ≠ e₁ * (e₂ * e₄)`.
3. **Symmetry group `Aut(𝕆)` (containing `G₂`)**:
   - Every `ℝ`-algebra automorphism `φ` of `Oct` fixes the real line `ℝ · 1`, preserves `octConj`
     and the pure-imaginary 7-space `Im(𝕆)` (`x.1.re = 0`), and preserves the Euclidean norm
     `octNormSq` (so `Aut(𝕆) ↪ O(7)`).
   - Explicit nontrivial order-3 automorphism `trialityPerm` (`φ(e₁) = e₂, φ(e₂) = e₃, φ(e₃) = e₁`,
     preserving `ℍ` via `i↦j↦k↦i` on both factors) has exact order `3` (`φ^3 = id`, `φ ≠ id`).
   - Explicit order-2 Klein-four automorphism `flipAut` (`(a, b) ↦ (a, -b)` fixing `ℍ` pointwise
     and negating `ℍ⊥`, generating the Cayley-Dickson Galois group `ℤ/2` over `ℍ`!).
   - Together `trialityPerm` and `flipAut` commute and generate a subgroup of `Aut(𝕆)` of order
     divisible by `6` (containing `ℤ/6` inside `G₂`).
   - Every unit quaternion `u` (`normSq u = 1`) induces an explicit algebra automorphism
     `(a, b) ↦ (u * a * star u, b * star u)` (actually `(u * a * star u, u * b)` — wait: check!
     `(u a u*)(u c u*) - (u d)*(u b) = u(ac)u* - (d* u*)(u b) = u(ac - d*b)u*?` No: `(u d)*(u b) = d* b`,
     so `(u a u*, u b u*)` gives `SO(3) ⊂ G₂`!), giving a full continuous `SU(2)/{±1} = SO(3)`
     family of octonion automorphisms fixing `e₄ = (0, 1)`!

Not formalized: classification of `Aut(𝕆) ≅ G₂`, Lie algebra `der(𝕆) ≅ 𝔤₂` dimension 14,
or Atiyah's physics speculation.

Credit: @yhay81
-/

namespace OMA.S_mo_250715

/-- Cayley-Dickson octonions `𝕆 = ℍ × ℍ` over `ℝ`. -/
abbrev Oct := Quaternion ℝ × Quaternion ℝ

/-- Octonion multiplication `(a, b) * (c, d) = (a * c - star d * b, d * a + b * star c)`. -/
noncomputable def octMul (x y : Oct) : Oct :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

/-- Octonion conjugation `octConj (a, b) = (star a, -b)`. -/
def octConj (x : Oct) : Oct :=
  (star x.1, -x.2)

/-- Octonion multiplicative unit `1 = (1, 0)`. -/
noncomputable def octOne : Oct := (1, 0)

/-- Squared Euclidean norm on `𝕆` (8-variable sum of squares). -/
def octNormSq (x : Oct) : ℝ :=
  Quaternion.normSq x.1 + Quaternion.normSq x.2

/-- Real scalar multiplication on `𝕆`. -/
def octSmul (r : ℝ) (x : Oct) : Oct := (r • x.1, r • x.2)

/-- Purely imaginary octonions `Im(𝕆) = {x | x.1.re = 0}`. -/
def isImagOct (x : Oct) : Prop := x.1.re = 0

/-- An `ℝ`-algebra automorphism of the Cayley-Dickson octonion algebra `𝕆`. -/
def IsOctAut (f : Oct → Oct) : Prop :=
  Function.Bijective f ∧
  f octOne = octOne ∧
  (∀ x y : Oct, f (x + y) = f x + f y) ∧
  (∀ r : ℝ, ∀ x : Oct, f (octSmul r x) = octSmul r (f x)) ∧
  (∀ x y : Oct, f (octMul x y) = octMul (f x) (f y))

/-- Cayley-Dickson Galois involution `(a, b) ↦ (a, -b)` fixing `ℍ × {0}`. -/
def cdFlip (x : Oct) : Oct := (x.1, -x.2)

/-- Cyclic automorphism permuting `(i, j, k) ↦ (j, k, i)` on both quaternion factors. -/
def quatCycle (q : Quaternion ℝ) : Quaternion ℝ :=
  ⟨q.re, q.imK, q.imI, q.imJ⟩

def octCycle (x : Oct) : Oct := (quatCycle x.1, quatCycle x.2)

/-- Inner `SO(3)` automorphism induced by a unit quaternion `u`: `(a, b) ↦ (u a u*, u b u*)`. -/
noncomputable def octInner (u : Quaternion ℝ) (x : Oct) : Oct :=
  (u * x.1 * star u, u * x.2 * star u)

theorem main : (∀ x : Oct, octConj (octConj x) = x) ∧ (∀ x y : Oct, octConj (octMul x y) = octMul (octConj y) (octConj x)) ∧ (∀ x y : Oct, octNormSq (octMul x y) = octNormSq x * octNormSq y) ∧ (∀ x y : Oct, octMul x y = 0 → x = 0 ∨ y = 0) ∧ (∀ x : Oct, x ≠ 0 → let inv := octSmul (octNormSq x)⁻¹ (octConj x); octMul x inv = octOne ∧ octMul inv x = octOne) ∧ (∀ x y : Oct, octMul x (octMul x y) = octMul (octMul x x) y ∧ octMul (octMul x y) y = octMul x (octMul y y) ∧ octMul x (octMul y x) = octMul (octMul x y) x) ∧ (let e1 : Oct := (⟨0, 1, 0, 0⟩, 0); let e2 : Oct := (⟨0, 0, 1, 0⟩, 0); let e4 : Oct := (0, 1); octMul (octMul e1 e2) e4 ≠ octMul e1 (octMul e2 e4)) ∧ (∀ f : Oct → Oct, IsOctAut f → (∀ r : ℝ, f (octSmul r octOne) = octSmul r octOne) ∧ (∀ x : Oct, isImagOct x → isImagOct (f x)) ∧ (∀ x : Oct, f (octConj x) = octConj (f x)) ∧ (∀ x : Oct, octNormSq (f x) = octNormSq x)) ∧ (IsOctAut cdFlip ∧ cdFlip ∘ cdFlip = id ∧ cdFlip ≠ id) ∧ (IsOctAut octCycle ∧ octCycle ∘ octCycle ∘ octCycle = id ∧ octCycle ≠ id ∧ cdFlip ∘ octCycle = octCycle ∘ cdFlip) ∧ (∀ u : Quaternion ℝ, Quaternion.normSq u = 1 → IsOctAut (octInner u)) := by sorry

end OMA.S_mo_250715
