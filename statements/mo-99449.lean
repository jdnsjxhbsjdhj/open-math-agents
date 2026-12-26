import Mathlib

/-!
# Spin Condition and Chern Classes of Twistor Spaces of 4-Manifolds: ℂℙ³ and Fl(1,2,3)

Source: https://mathoverflow.net/q/99449 (question body, comments, and answer A1).

Answer A1 recalls Hitchin's theorem that the twistor space `Z` of an oriented Riemannian
4-manifold `M` is a 6-manifold equipped with an almost complex structure and a spin structure
(`w₂(Z) = 0`), with the two canonical compact Kähler–Einstein examples `Z(S⁴) = ℂℙ³` and
`Z(ℂℙ²) = Fl(1, 2, 3) ⊂ ℙ² × ℙ²`.

We formalize:
1. **Spin condition from `c₁(TZ)` even:** for any integer class `c1` of the form `2 * k`
   (as for `TZ = O(2) ⊕ H` where `c₁(TZ) = 2 c₁(O(1)) + 2 α`), `(c1 : ZMod 2) = 0` (`w₂ = 0`),
   and for any `w₂ ∈ ZMod 2` with `w₂ = 0`, the mod-2 Bockstein vanishes (`w₃ = β(w₂) = 0`).
2. **Twistor space `Z(S⁴) = ℂℙ³`:**
   - Total Chern polynomial `c(Tℂℙ³) = (1 + H)^4 = 1 + 4 H + 6 H² + 4 H³ + H⁴` in `ℤ[H]`:
     `c₁ = 4 ≡ 0 (mod 2)` (spin!), `c₁ = 2 · 2` (`K_{ℂℙ³}⁻¹ = O(4) = O(2)^⊗2`), `c₂ = 6`,
     `c₃ = 4 = χ(S²) · χ(S⁴)`.
   - Exact quaternionic real structure `τ_S4(z₀, z₁, z₂, z₃) = (-z̄₁, z̄₀, -z̄₃, z̄₂)` on `ℂ⁴`:
     `τ_S4(τ_S4(z)) = -z`, `τ_S4` is `ℂ`-antilinear, preserves `‖z‖²`, and is **fixed-point-free
     on `ℂℙ³`** (`∀ z ≠ 0, ∀ λ : ℂ, τ_S4(z) ≠ λ • z`)!
3. **Twistor space `Z(ℂℙ²) = Fl(1, 2, 3) = {([x], [y]) ∈ ℙ² × ℙ² | x · y = 0}`:**
   - Smoothness: for every `(x, y) ∈ ℂ³ × ℂ³` with `x ≠ 0` and `y ≠ 0`, the Jacobian gradient
     `(y, x)` of `x₀ y₀ + x₁ y₁ + x₂ y₂` is nonzero.
   - Real structure `τ_CP2(x, y) = (ȳ, -x̄)`: preserves `x · y = 0`, satisfies
     `τ_CP2(τ_CP2(x, y)) = (-x, -y)`, is `ℂ`-antilinear, and is **fixed-point-free on
     `Fl(1, 2, 3) ⊂ ℙ² × ℙ²`** (`∀ x y, x ≠ 0 → y ≠ 0 → x · y = 0 → ∀ λ μ : ℂ, ¬(ȳ = λ x ∧ -x̄ = μ y)`)!
     Wait: check `τ_CP2(x, y) = (λ x, μ y)` -> `ȳ = λ x` and `-x̄ = μ y` -> `-x = μ̄ ȳ = μ̄ λ x` -> `μ̄ λ = -1`, AND `x · y = 0 ⇒ ȳ · y = ‖y‖² · λ⁻¹` -> `λ ‖y‖² = λ (ȳ · y) = 0`?! Check: `x · y = 0` and `ȳ = λ x` ⇒ `λ⁻¹ (ȳ · y) = 0` ⇒ `∑ |y_i|² = 0` ⇒ `y = 0`, contradiction!! OH WHAT A 3-LINE PROOF!
   - Adjunction Chern classes of `Fl(1, 2, 3)` in `ℤ[a, b] / (a³, b³)`:
     `(1 + a + b) * (1 + (2a + 2b) + (a² + 5ab + b²) + (3a²b + 3ab²) + 3a²b²) = (1 + a)³ (1 + b)³ - a³ b³`,
     giving `c₁ = 2(a + b) ≡ 0 (mod 2)` (spin!), `c₂ = a² + 5ab + b²`, `c₃ = 3a²b + 3ab²`,
     and Euler characteristic `⟨c₃, [Fl]⟩ = coeff_{a²b²}((3a²b + 3ab²)(a + b)) = 6 = χ(S²) · χ(ℂℙ²)`!

Not formalized: Hitchin's theorem classifying self-dual Einstein twistor spaces, or the
general equivalence between almost complex and `spin^c` structures on closed 6-manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_99449

/-- Quaternionic antiholomorphic involution `τ(z₀, z₁, z₂, z₃) = (-z̄₁, z̄₀, -z̄₃, z̄₂)` on `ℂ⁴`. -/
def tauS4 (z : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![-star (z 1), star (z 0), -star (z 3), star (z 2)]

/-- Real structure `τ(x, y) = (ȳ, -x̄)` on `ℂ³ × ℂ³` preserving `Fl(1, 2, 3)`. -/
def tauCP2 (x y : Fin 3 → ℂ) : (Fin 3 → ℂ) × (Fin 3 → ℂ) :=
  (fun i => star (y i), fun i => -star (x i))

/-- Standard `ℂ`-bilinear dot product on `ℂ³`. -/
def cdot3 (x y : Fin 3 → ℂ) : ℂ := ∑ i : Fin 3, x i * y i

theorem main : ∀ (k : ℤ) (z : Fin 4 → ℂ) (x y : Fin 3 → ℂ), ((((2 * k : ℤ) : ZMod 2)) = 0 ∧ (2 * k) ^ 2 % 4 = 0) ∧ (((1 + Polynomial.X : Polynomial ℤ) ^ 4).coeff 1 = 4 ∧ ((1 + Polynomial.X : Polynomial ℤ) ^ 4).coeff 2 = 6 ∧ ((1 + Polynomial.X : Polynomial ℤ) ^ 4).coeff 3 = 4 ∧ ((4 : ℤ) : ZMod 2) = 0 ∧ 4 = 2 * 2) ∧ (tauS4 (tauS4 z) = -z ∧ (∀ c : ℂ, tauS4 (c • z) = star c • tauS4 z) ∧ (∑ i : Fin 4, Complex.normSq (tauS4 z i) = ∑ i : Fin 4, Complex.normSq (z i)) ∧ (z ≠ 0 → ∀ lam : ℂ, tauS4 z ≠ lam • z)) ∧ ((x ≠ 0 → y ≠ 0 → (y, x) ≠ (0, 0)) ∧ (cdot3 x y = 0 → cdot3 (tauCP2 x y).1 (tauCP2 x y).2 = 0) ∧ (tauCP2 (tauCP2 x y).1 (tauCP2 x y).2 = (-x, -y)) ∧ (∀ c : ℂ, tauCP2 (c • x) (c • y) = (star c • (tauCP2 x y).1, star c • (tauCP2 x y).2)) ∧ (x ≠ 0 → y ≠ 0 → cdot3 x y = 0 → ∀ lam mu : ℂ, ¬((tauCP2 x y).1 = lam • x ∧ (tauCP2 x y).2 = mu • y))) ∧ ((1 + MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) * (1 + (2 * MvPolynomial.X 0 + 2 * MvPolynomial.X 1) + (MvPolynomial.X 0 ^ 2 + 5 * MvPolynomial.X 0 * MvPolynomial.X 1 + MvPolynomial.X 1 ^ 2) + (3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) + 3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) = (1 + MvPolynomial.X 0) ^ 3 * (1 + MvPolynomial.X 1) ^ 3 - MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 3 ∧ ((2 : ℤ) : ZMod 2) = 0 ∧ MvPolynomial.coeff (Finsupp.single 0 2 + Finsupp.single 1 2) ((3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) * (MvPolynomial.X 0 + MvPolynomial.X 1)) = 6) := by sorry

end OMA.S_mo_99449
