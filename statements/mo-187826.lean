import Mathlib

/-!
# Wu Formula Sq² c₂ = c₁ c₂ and the Fifth k-Invariant of BU(2)

Source: https://mathoverflow.net/q/187826 (question body and comments C0–C2).

In the Postnikov decomposition of `BU(2)` used to classify principal `U(2)`-bundles over
the 5-complex `S³ × Σ_g`, the 4th Postnikov section is `B₂^{(4)} = K(ℤ, 2) × K(ℤ, 4)`, and the
5th `k`-invariant `k⁵ : B₂^{(4)} → K(ℤ/2, 6)` represents
`x₂ × x₄ + 1 × Sq² x₄ ∈ H⁶(K(ℤ, 2) × K(ℤ, 4); ℤ/2)`.
Comment C1 notes that this form follows from the Wu formula for Chern classes, `Sq² c₂ = c₁ c₂`
(mod 2), so that pulling back `x₂ × x₄ + 1 × Sq² x₄` along `(c₁, c₂) : BU(2) → B₂^{(4)}`
gives `c₁ c₂ + Sq² c₂ = 0 ∈ H⁶(BU(2); ℤ/2)`.

We formalize via the splitting principle on `H*(BT^n; ℤ/2) = 𝔽₂[x₁, ..., x_n]`, modeling the
total Steenrod square as the unique ring homomorphism `Sq : 𝔽₂[x₁, ..., x_n] →+* 𝔽₂[x₁, ..., x_n]`
sending each degree-1 generator `x_i ↦ x_i + x_i²` (Cartan formula + instability `Sq¹ x_i = x_i²`,
`Sq^k x_i = 0` for `k ≥ 2`):
1. **`BU(2)` Wu formulas in `𝔽₂[x₀, x₁]`** (`c₁ = x₀ + x₁`, `c₂ = x₀ x₁`):
   - `Sq(c₁) = c₁ + c₁²` (so `Sq⁰ c₁ = c₁`, `Sq¹ c₁ = 0`, `Sq² c₁ = c₁²`),
   - `Sq(c₂) = c₂ + c₁ c₂ + c₂²` (so `Sq⁰ c₂ = c₂`, `Sq¹ c₂ = 0`, **`Sq² c₂ = c₁ c₂`**,
     `Sq³ c₂ = 0`, `Sq⁴ c₂ = c₂²`),
   - **Exact `k⁵` vanishing:** `Sq² c₂ + c₁ c₂ = 0` in `𝔽₂[x₀, x₁]` (so `(c₁, c₂)` lifts to `B₂^{(5)}`!).
2. **`BU(3)` Wu formulas in `𝔽₂[x₀, x₁, x₂]`** (`c₁ = x₀+x₁+x₂`, `c₂ = x₀x₁+x₁x₂+x₂x₀`, `c₃ = x₀x₁x₂`):
   - `Sq(c₁) = c₁ + c₁²`,
   - `Sq(c₂) = c₂ + (c₁ c₂ + c₃) + c₂²` (so **`Sq² c₂ = c₁ c₂ + c₃`** — specializing to
     `Sq² c₂ = c₁ c₂` when `c₃ = 0`!),
   - `Sq(c₃) = c₃ + c₁ c₃ + c₂ c₃ + c₃²` (so `Sq² c₃ = c₁ c₃`, `Sq⁴ c₃ = c₂ c₃`, `Sq⁶ c₃ = c₃²`).
3. **General `BU(n)` Frobenius/Sq¹ vanishing on `c₁`:** in `𝔽₂[x₀, ..., x_{n-1}]`,
   `Sq(∑_i x_i) = (∑_i x_i) + (∑_i x_i)²` (characteristic-2 Frobenius!).
4. **Even-degree Chern class `Sq` extraction** via `MvPolynomial.totalDegree` / homogeneous degree:
   every monomial in `Sq² c₂` has total degree `3` (corresponding to cohomological degree `6 = 2·3`).
5. **Adem check:** `Sq(Sq(x_i)) = x_i + x_i⁴` (since `Sq¹(x_i²) = 2 x_i³ = 0` mod 2!).

Not formalized: the homotopy groups of `BU(2)`, the spectral-sequence identification of `k⁵`
itself, or the pullback calculation along `S³ × Σ_g` (the question in the post).

Credit: @yhay81
-/

namespace OMA.S_mo_187826

/-- Total Steenrod square `Sq : 𝔽₂[x₀, ..., x_{n-1}] →+* 𝔽₂[x₀, ..., x_{n-1}]` determined by
the Cartan formula and `Sq(x_i) = x_i + x_i²`. -/
noncomputable def totalSq (n : ℕ) :
    MvPolynomial (Fin n) (ZMod 2) →+* MvPolynomial (Fin n) (ZMod 2) :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.X i + MvPolynomial.X i ^ 2)

/-- Homogeneous degree-`d` part of a polynomial in `𝔽₂[x₀, ..., x_{n-1}]`. -/
noncomputable def homPart {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin n) (ZMod 2)) :
    MvPolynomial (Fin n) (ZMod 2) :=
  MvPolynomial.homogeneousComponent d P

theorem main : ∀ (n : ℕ) (i : Fin n), (let x0 : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 0; let x1 : MvPolynomial (Fin 2) (ZMod 2) := MvPolynomial.X 1; let c1 := x0 + x1; let c2 := x0 * x1; totalSq 2 c1 = c1 + c1 ^ 2 ∧ totalSq 2 c2 = c2 + c1 * c2 + c2 ^ 2 ∧ homPart 2 (totalSq 2 c2) = c2 ∧ homPart 3 (totalSq 2 c2) = c1 * c2 ∧ homPart 4 (totalSq 2 c2) = c2 ^ 2 ∧ homPart 3 (totalSq 2 c2) + c1 * c2 = 0) ∧ (let y0 : MvPolynomial (Fin 3) (ZMod 2) := MvPolynomial.X 0; let y1 : MvPolynomial (Fin 3) (ZMod 2) := MvPolynomial.X 1; let y2 : MvPolynomial (Fin 3) (ZMod 2) := MvPolynomial.X 2; let d1 := y0 + y1 + y2; let d2 := y0 * y1 + y1 * y2 + y2 * y0; let d3 := y0 * y1 * y2; totalSq 3 d1 = d1 + d1 ^ 2 ∧ totalSq 3 d2 = d2 + (d1 * d2 + d3) + d2 ^ 2 ∧ totalSq 3 d3 = d3 + d1 * d3 + d2 * d3 + d3 ^ 2 ∧ homPart 3 (totalSq 3 d2) = d1 * d2 + d3 ∧ homPart 4 (totalSq 3 d3) = d1 * d3 ∧ homPart 5 (totalSq 3 d3) = d2 * d3) ∧ (totalSq n (∑ j : Fin n, MvPolynomial.X j) = (∑ j : Fin n, MvPolynomial.X j) + (∑ j : Fin n, MvPolynomial.X j) ^ 2) ∧ (totalSq n (totalSq n (MvPolynomial.X i)) = MvPolynomial.X i + MvPolynomial.X i ^ 4) := by sorry

end OMA.S_mo_187826
