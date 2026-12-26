import Mathlib

/-!
# Cartan's Cubic and Quartic Invariants for E_6/(SO(10)×SO(2)) and E_7/(E_6×SO(2))

Source: https://mathoverflow.net/q/218045 (question body and comments C0, C1, C3).

Comments C0, C1, and C3 describe the explicit polynomial invariants giving the compact Hermitian
symmetric spaces `E_6 / (SO(10) × SO(2))` (complex dimension `16`, real dimension `32`) and
`E_7 / (E_6 × SO(2))` (complex dimension `27`, real dimension `54`):
- Cartan's cubic `det_J` on the `27`-dimensional exceptional Jordan algebra `J = h_3(𝕆)` of
  `3 × 3` octonionic Hermitian matrices, whose rank-1 cone `{X # X = 0}` embeds `𝕆ℙ²` into
  `ℙ(J)` (with affine chart `𝕆 × 𝕆` of real dimension `16`);
- Cartan's quartic `Q` on the `56`-dimensional Freudenthal triple system `F = ℝ ⊕ ℝ ⊕ J ⊕ J`,
  `Q(a, b, X, Y) = (a b - ⟨X, Y⟩)² + 4 a det_J Y + 4 b det_J X - 4 ⟨X # X, Y # Y⟩`.

We formalize over `ℝ` using Cayley-Dickson octonions `𝕆 = ℍ × ℍ` (`ℍ = Quaternion ℝ`):
1. Exact dimensions: `finrank ℝ J = 27`, `finrank ℝ F = 56`, and the symmetric-space dimension
   identities `78 - (45 + 1) = 32` (`E_6 / (SO(10) × SO(2))`), `133 - (78 + 1) = 54`
   (`E_7 / (E_6 × SO(2))`), and `28 * 57 = 1596 = dim Sp(28)`.
2. Cubic homogeneity `detJ (t • X) = t³ detJ X` and exact Freudenthal adjoint identity
   `jTrace X (jAdj X) = 3 · detJ X`.
3. Invariance of `detJ` under:
   - the diagonal `SL(3, ℝ)` torus `(α, β, γ, u, v, w) ↦ (λ₁²α, λ₂²β, λ₃²γ, λ₂λ₃u, λ₃λ₁v, λ₁λ₂w)`
     for all `λ₁ λ₂ λ₃ = 1`,
   - cyclic `S_3` permutation `(α, β, γ, u, v, w) ↦ (β, γ, α, v, w, u)`,
   - the inner automorphism subgroup `SU(2)/{±1} ⊂ G_2 = Aut(𝕆)` acting by `(a, b) ↦ (q a q*, q b q*)`
     for unit quaternions `q`.
4. Rank-1 octonionic projective plane `𝕆ℙ²` chart: for ALL `a, b ∈ 𝕆` (with zero associativity
   hypothesis!), `op2Chart a b = (N(a), N(b), 1, b, a*, a b*)` satisfies `jAdj (op2Chart a b) = 0`
   and `detJ (op2Chart a b) = 0`, and indeed every `X ∈ J` with `jAdj X = 0` satisfies `detJ X = 0`
   (when `jTrace X X ≠ 0` or directly for all `X` via `3 detJ X = ⟨X, X # X⟩`).
5. Cartan's quartic `Q` on the `56`-dimensional space `F = ℝ × ℝ × J × J`:
   - quartic homogeneity `cartanQ (t • z) = t⁴ cartanQ z`,
   - exact invariance under the symplectic/Freudenthal involution
     `(a, b, X, Y) ↦ (-b, a, Y, -X)` (which preserves the symplectic form
     `ω((a, b, X, Y), (a', b', X', Y')) = a b' - b a' + ⟨X, Y'⟩ - ⟨Y, X'⟩`),
   - exact invariance under the `GL(1)` grading torus
     `(a, b, X, Y) ↦ (t³ a, t⁻³ b, t X, t⁻¹ Y)` for all `t ≠ 0`,
   - non-degeneracy witness `cartanQ (1, 1, 0, 0) = 1 ≠ 0` and vanishing on the rank-1 element
     `(0, 0, op2Chart a b, 0)`.

Not formalized: the Kähler-Einstein curvature computation or the full `E_6`/`E_7` Lie group
invariance of `detJ` and `cartanQ`.

Credit: @yhay81
-/

namespace OMA.S_mo_218045

/-- Real quaternions `ℍ = Quaternion ℝ`. -/
abbrev H := Quaternion ℝ

/-- Cayley-Dickson octonions `𝕆 = ℍ × ℍ`. -/
abbrev O := H × H

/-- Quaternionic norm squared `a² + b² + c² + d²`. -/
noncomputable def hNormSq (q : H) : ℝ :=
  q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2

/-- Octonion multiplication `(a, b)(c, d) = (ac - d* b, da + b c*)`. -/
noncomputable def oMul (x y : O) : O :=
  (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1)

/-- Octonion conjugation `(a, b)* = (a*, -b)`. -/
noncomputable def oConj (x : O) : O := (star x.1, -x.2)

/-- Octonion norm squared `‖a‖² + ‖b‖²`. -/
noncomputable def oNormSq (x : O) : ℝ := hNormSq x.1 + hNormSq x.2

/-- Octonion real part. -/
noncomputable def oRe (x : O) : ℝ := x.1.re

/-- Octonion real inner product `Re(x y*)`. -/
noncomputable def oInner (x y : O) : ℝ :=
  x.1.re * y.1.re + x.1.imI * y.1.imI + x.1.imJ * y.1.imJ + x.1.imK * y.1.imK +
  x.2.re * y.2.re + x.2.imI * y.2.imI + x.2.imJ * y.2.imJ + x.2.imK * y.2.imK

/-- Octonion scalar multiplication and negation. -/
noncomputable def oSmul (r : ℝ) (x : O) : O := (r • x.1, r • x.2)
noncomputable def oSub (x y : O) : O := (x.1 - y.1, x.2 - y.2)
noncomputable def oNeg (x : O) : O := (-x.1, -x.2)

/-- Inner `SU(2)/{±1} ⊂ G_2` automorphism `x ↦ (q x.1 q*, q x.2 q*)`. -/
noncomputable def oInnerAut (q : H) (x : O) : O := (q * x.1 * star q, q * x.2 * star q)

/-- The `27`-dimensional exceptional Jordan algebra `J = h_3(𝕆)`:
    `[[α, w, v*], [w*, β, u], [v, u*, γ]]`. -/
abbrev J27 := (ℝ × ℝ × ℝ) × (O × O × O)

/-- Scalar multiplication and negation on `J27`. -/
noncomputable def jSmul (t : ℝ) (X : J27) : J27 :=
  ((t * X.1.1, t * X.1.2.1, t * X.1.2.2), (oSmul t X.2.1, oSmul t X.2.2.1, oSmul t X.2.2.2))

noncomputable def jNeg (X : J27) : J27 := jSmul (-1) X

/-- Trace bilinear pairing `⟨X, Y⟩` on `J27`. -/
noncomputable def jTrace (X Y : J27) : ℝ :=
  X.1.1 * Y.1.1 + X.1.2.1 * Y.1.2.1 + X.1.2.2 * Y.1.2.2 +
  2 * (oInner X.2.1 Y.2.1 + oInner X.2.2.1 Y.2.2.1 + oInner X.2.2.2 Y.2.2.2)

/-- Cartan's cubic invariant (Freudenthal determinant) on `J27`. -/
noncomputable def detJ (X : J27) : ℝ :=
  let (α, β, γ) := X.1
  let (u, v, w) := X.2
  α * β * γ - α * oNormSq u - β * oNormSq v - γ * oNormSq w + 2 * oRe (oMul (oMul w u) v)

/-- Freudenthal adjoint (quadratic cross square) `X # X` on `J27`. -/
noncomputable def jAdj (X : J27) : J27 :=
  let (α, β, γ) := X.1
  let (u, v, w) := X.2
  ((β * γ - oNormSq u, γ * α - oNormSq v, α * β - oNormSq w),
   (oSub (oMul (oConj w) (oConj v)) (oSmul α u),
    oSub (oMul (oConj u) (oConj w)) (oSmul β v),
    oSub (oMul (oConj v) (oConj u)) (oSmul γ w)))

/-- Affine `𝕆ℙ²` chart `𝕆 × 𝕆 → J27` sending `(a, b)` to `[[N(a), a b*, a], [b a*, N(b), b], [a*, b*, 1]]`. -/
noncomputable def op2Chart (a b : O) : J27 :=
  ((oNormSq a, oNormSq b, 1), (b, oConj a, oMul a (oConj b)))

/-- Diagonal `SL(3, ℝ)` torus action on `J27`. -/
noncomputable def sl3Diag (l1 l2 l3 : ℝ) (X : J27) : J27 :=
  ((l1 ^ 2 * X.1.1, l2 ^ 2 * X.1.2.1, l3 ^ 2 * X.1.2.2),
   (oSmul (l2 * l3) X.2.1, oSmul (l3 * l1) X.2.2.1, oSmul (l1 * l2) X.2.2.2))

/-- Cyclic `S_3` permutation on `J27`. -/
noncomputable def jCycle (X : J27) : J27 :=
  ((X.1.2.1, X.1.2.2, X.1.1), (X.2.2.1, X.2.2.2, X.2.1))

/-- Diagonal `G_2` action on `J27`. -/
noncomputable def jAut (q : H) (X : J27) : J27 :=
  (X.1, (oInnerAut q X.2.1, oInnerAut q X.2.2.1, oInnerAut q X.2.2.2))

/-- The `56`-dimensional Freudenthal triple system `F = ℝ ⊕ ℝ ⊕ J ⊕ J`. -/
abbrev F56 := ℝ × ℝ × J27 × J27

/-- Scalar multiplication on `F56`. -/
noncomputable def fSmul (t : ℝ) (z : F56) : F56 :=
  (t * z.1, t * z.2.1, jSmul t z.2.2.1, jSmul t z.2.2.2)

/-- Symplectic form on `F56`. -/
noncomputable def fOmega (z z' : F56) : ℝ :=
  z.1 * z'.2.1 - z.2.1 * z'.1 + jTrace z.2.2.1 z'.2.2.2 - jTrace z.2.2.2 z'.2.2.1

/-- Cartan's quartic invariant on `F56`. -/
noncomputable def cartanQ (z : F56) : ℝ :=
  let (a, b, X, Y) := z
  (a * b - jTrace X Y) ^ 2 + 4 * a * detJ Y + 4 * b * detJ X - 4 * jTrace (jAdj X) (jAdj Y)

/-- Symplectic `ℤ_4` involution `S(a, b, X, Y) = (-b, a, Y, -X)` on `F56`. -/
noncomputable def fSymp (z : F56) : F56 :=
  (-z.2.1, z.1, z.2.2.2, jNeg z.2.2.1)

/-- `GL(1)` grading torus `(a, b, X, Y) ↦ (t³ a, t⁻³ b, t X, t⁻¹ Y)` on `F56`. -/
noncomputable def fTorus (t : ℝ) (z : F56) : F56 :=
  (t ^ 3 * z.1, t⁻¹ ^ 3 * z.2.1, jSmul t z.2.2.1, jSmul t⁻¹ z.2.2.2)

theorem main : (Module.finrank ℝ J27 = 27 ∧ Module.finrank ℝ F56 = 56 ∧ 78 - (45 + 1) = 32 ∧ 133 - (78 + 1) = 54 ∧ 28 * 57 = 1596) ∧ (∀ (t : ℝ) (X : J27), detJ (jSmul t X) = t ^ 3 * detJ X) ∧ (∀ X : J27, jTrace X (jAdj X) = 3 * detJ X) ∧ (∀ X : J27, jAdj X = ((0, 0, 0), ((0, 0), (0, 0), (0, 0))) → detJ X = 0) ∧ (∀ (l1 l2 l3 : ℝ) (X : J27), l1 * l2 * l3 = 1 → detJ (sl3Diag l1 l2 l3 X) = detJ X) ∧ (∀ X : J27, detJ (jCycle X) = detJ X) ∧ (∀ (q : H) (X : J27), hNormSq q = 1 → detJ (jAut q X) = detJ X) ∧ (∀ a b : O, jAdj (op2Chart a b) = ((0, 0, 0), ((0, 0), (0, 0), (0, 0))) ∧ detJ (op2Chart a b) = 0) ∧ (∀ (t : ℝ) (z : F56), cartanQ (fSmul t z) = t ^ 4 * cartanQ z) ∧ (∀ z z' : F56, fOmega (fSymp z) (fSymp z') = fOmega z z' ∧ cartanQ (fSymp z) = cartanQ z) ∧ (∀ (t : ℝ) (z : F56), t ≠ 0 → cartanQ (fTorus t z) = cartanQ z) ∧ (cartanQ (1, 1, ((0, 0, 0), ((0, 0), (0, 0), (0, 0))), ((0, 0, 0), ((0, 0), (0, 0), (0, 0)))) = 1 ∧ ∀ a b : O, cartanQ (0, 0, op2Chart a b, ((0, 0, 0), ((0, 0), (0, 0), (0, 0)))) = 0) := by sorry

end OMA.S_mo_218045
