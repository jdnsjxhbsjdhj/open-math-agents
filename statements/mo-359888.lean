import Mathlib

/-!
# Symmetric-Square Representation Sym² : GL₂ → GL₃, Satake Parameters, and Discriminant Form

Source: https://mathoverflow.net/q/359888 (question body and comment C1).

The question discusses motivic Galois groups `G_M(E)` and Langlands transfers `E ↦ E_φ`
attached to representations `φ` of `G_M(E)`. Comment C1 gives the canonical example:
`G_M(E) = GL₂` and **`φ = Sym²`**, sending an elliptic curve's 2-dimensional Frobenius
action (with Satake parameters `α, β`) to the 3-dimensional symmetric-square motive
(with Satake parameters `α², αβ, β²`).

We formalize the complete exact algebraic-group theorem for `Sym² : M₂(R) → M₃(R)`
over **every** commutative ring `R`:
1. **Explicit symmetric-square representation `sym2 g` on `Sym²(R²)`** (in the basis
   `(e₁², e₁ e₂, e₂²)`):
   `sym2 [[a, b], [c, d]] = [[a², ab, b²], [2ac, ad + bc, 2bd], [c², cd, d²]]`.
   - `sym2 1 = 1`,
   - **exact multiplicativity:** `sym2 (g₁ * g₂) = sym2 g₁ * sym2 g₂` for ALL `g₁, g₂ ∈ M₂(R)`!
2. **Exact character invariants (trace & determinant):**
   - `trace (sym2 g) = (trace g)² - det g`,
   - `det (sym2 g) = (det g)³`!
   (Hence `sym2` restricts to a genuine group homomorphism `GL₂(R) →* GL₃(R)` and
   `SL₂(R) →* SL₃(R)`!)
3. **Exact Satake-parameter Euler factor factorization:** for any `α, β, T ∈ R` and
   any upper-triangular (Borel/Jordan) matrix `g = [[α, u], [0, β]]` representing Frobenius
   eigenvalues `(α, β)`:
   `det (T • 1 - sym2 g) = (T - α²) * (T - α * β) * (T - β²)`!
   (The exact inverse local `L`-factor of `Sym² E` at a good prime `p`!)
4. **Exact adjoint `PGL₂ ≃ SO(Q)` invariance of the discriminant form:** the symmetric
   bilinear form `discForm = [[0, 0, -2], [0, 1, 0], [-2, 0, 0]]` (`Q(x, y, z) = y² - 4 x z`,
   the quadratic discriminant!) satisfies
   `(sym2 g)ᵀ * discForm * (sym2 g) = (det g)² • discForm` for ALL `g ∈ M₂(R)`!
   Hence `(det g)⁻¹ • sym2 g` (the adjoint representation `Ad⁰`) lands strictly inside
   `SO(Q)` (`SL₂ / {±1} ≅ SO₃`)!

Not formalized: global automorphic cuspidality of `Sym²(f)` (Gelbart–Jacquet) or the
general Langlands functoriality conjecture for reductive groups `G_M(E)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_359888

/-- Symmetric-square matrix representation `Sym² : M₂(R) → M₃(R)` in basis `(e₁², e₁e₂, e₂²)`. -/
def sym2 {R : Type u} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  !![g 0 0 ^ 2,         g 0 0 * g 0 1,                 g 0 1 ^ 2;
     2 * g 0 0 * g 1 0, g 0 0 * g 1 1 + g 0 1 * g 1 0, 2 * g 0 1 * g 1 1;
     g 1 0 ^ 2,         g 1 0 * g 1 1,                 g 1 1 ^ 2]

/-- Discriminant bilinear form matrix `[[0, 0, -2], [0, 1, 0], [-2, 0, 0]]` (`y² - 4 x z`). -/
def discForm (R : Type u) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, -2; 0, 1, 0; -2, 0, 0]

theorem main : ∀ (R : Type u) [CommRing R] (g₁ g₂ : Matrix (Fin 2) (Fin 2) R) (α β t u : R), (sym2 (1 : Matrix (Fin 2) (Fin 2) R) = 1) ∧ (sym2 (g₁ * g₂) = sym2 g₁ * sym2 g₂) ∧ ((sym2 g₁).trace = g₁.trace ^ 2 - g₁.det) ∧ ((sym2 g₁).det = g₁.det ^ 3) ∧ (sym2 (-g₁) = sym2 g₁) ∧ ((t • (1 : Matrix (Fin 3) (Fin 3) R) - sym2 !![α, u; 0, β]).det = (t - α ^ 2) * (t - α * β) * (t - β ^ 2)) ∧ ((sym2 g₁).transpose * discForm R * sym2 g₁ = (g₁.det ^ 2) • discForm R) := by sorry

end OMA.S_mo_359888
