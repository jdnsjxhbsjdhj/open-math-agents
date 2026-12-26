import Mathlib

/-!
# Mukai Lattice of a K3 Surface, Moduli Dimension ⟨v, v⟩ + 2, and Spherical Reflections

Source: https://mathoverflow.net/q/421580 (question body).

In Mukai's 1987/88 theory of moduli spaces of stable sheaves on a K3 surface `X`, a
Mukai vector is `v = (r, c₁, s) ∈ H⁰(X, ℤ) ⊕ H²(X, ℤ) ⊕ H⁴(X, ℤ)` equipped with the
Mukai pairing `⟨(r₁, c₁, s₁), (r₂, c₂, s₂)⟩ = c₁ · c₂ - r₁ s₂ - r₂ s₁` (coming from
`∫_X v^{rev} ∪ w`). The smooth moduli space `M(v)` (for primitive `v` with `⟨v, v⟩ ≥ -2`)
has dimension `dim M(v) = ⟨v, v⟩ + 2`.

We formalize (for any symmetric bilinear even intersection form `B` on an abelian group `L`,
modeling `H²(K3, ℤ) ≅ U^{⊕3} ⊕ (-E₈)^{⊕2}`):
1. **Exact Mukai pairing `mukaiPair B (r₁, c₁, s₁) (r₂, c₂, s₂) = B c₁ c₂ - r₁ s₂ - r₂ s₁`:**
   - symmetry `⟨v, w⟩ = ⟨w, v⟩`,
   - biadditivity `⟨v₁ + v₂, w⟩ = ⟨v₁, w⟩ + ⟨v₂, w⟩`,
   - **evenness:** if `B c c` is even for all `c : L`, then `⟨v, v⟩` is even for all
     Mukai vectors `v` (so `dim M(v) = ⟨v, v⟩ + 2` is always **even**, consistent with
     holomorphic symplectic geometry!).
2. **Exact expected moduli dimensions `dim M(v) = ⟨v, v⟩ + 2`:**
   - `⟨v, v⟩ ≥ -2 ↔ 0 ≤ ⟨v, v⟩ + 2` (non-negativity of moduli dimension),
   - **Structure sheaf / spherical object `O_X`** with `v = (1, 0, 1)`: `⟨v, v⟩ = -2`,
     `dim M(v) = 0` (rigid point!),
   - **Ideal sheaf of `n` points `I_Z`** with `v = (1, 0, 1 - n)`: `⟨v, v⟩ = 2n - 2`,
     `dim M(v) = 2n = dim Hilbⁿ(K3)`!
   - **Torsion sheaf on a smooth genus-`g` curve** with `v = (0, C, 1 - g)` and `C² = 2g - 2`:
     `⟨v, v⟩ = 2g - 2`, `dim M(v) = 2g`!
3. **Exact spherical reflection isometry (Seidel–Thomas twist on the Mukai lattice!):**
   for any spherical vector `δ` with `⟨δ, δ⟩ = -2`, the reflection
   `s_δ(v) = v + ⟨v, δ⟩ • δ` satisfies:
   - involution `s_δ(s_δ(v)) = v`,
   - exact Mukai isometry `⟨s_δ(v), s_δ(w)⟩ = ⟨v, w⟩` (hence preserves `dim M(v)` and
     `⟨v, v⟩ ≥ -2`!).
4. **Exact K3 signature arithmetic:** adding the hyperbolic plane `U` (`H⁰ ⊕ H⁴`,
   signature `(1, 1)`) to `H²(K3) = U^{⊕3} ⊕ (-E₈)^{⊕2}` (signature `(3, 19)`, rank `22`)
   gives total Mukai rank `24 = χ(K3)` and signature `(4, 20)`.

Not formalized: connectedness of `M(v)`, Bridgeland stability wall-crossing, or Mukai's
proof of smoothness of `M(v)`.

Credit: @yhay81
-/

namespace OMA.S_mo_421580

/-- Mukai vector `(r, c₁, s) ∈ ℤ × L × ℤ`. -/
abbrev MukaiVec (L : Type) := ℤ × L × ℤ

/-- Mukai pairing `⟨(r₁, c₁, s₁), (r₂, c₂, s₂)⟩ = B c₁ c₂ - r₁ s₂ - r₂ s₁`. -/
def mukaiPair {L : Type} (B : L → L → ℤ) (v w : MukaiVec L) : ℤ :=
  B v.2.1 w.2.1 - v.1 * w.2.2 - w.1 * v.2.2

/-- Spherical reflection `s_δ(v) = v + ⟨v, δ⟩ • δ` for `⟨δ, δ⟩ = -2`. -/
def sphericalRefl {L : Type} [AddCommGroup L] (B : L → L → ℤ) (δ v : MukaiVec L) : MukaiVec L :=
  let k : ℤ := mukaiPair B v δ
  (v.1 + k * δ.1, v.2.1 + k • δ.2.1, v.2.2 + k * δ.2.2)

theorem main : ∀ (L : Type) [AddCommGroup L] (B : L → L → ℤ) (v v₁ v₂ w δ : MukaiVec L) (C : L) (n g : ℤ), (∀ x y, B x y = B y x) → (∀ x y z, B (x + y) z = B x z + B y z) → (∀ x, B x 0 = 0) → (∀ k : ℤ, ∀ x y, B (k • x) y = k * B x y) → (mukaiPair B v w = mukaiPair B w v) ∧ (mukaiPair B (v₁.1 + v₂.1, v₁.2.1 + v₂.2.1, v₁.2.2 + v₂.2.2) w = mukaiPair B v₁ w + mukaiPair B v₂ w) ∧ ((∀ c : L, Even (B c c)) → Even (mukaiPair B v v) ∧ Even (mukaiPair B v v + 2)) ∧ (mukaiPair B v v ≥ -2 ↔ 0 ≤ mukaiPair B v v + 2) ∧ (mukaiPair B (1, 0, 1) (1, 0, 1) = -2 ∧ mukaiPair B (1, 0, 1) (1, 0, 1) + 2 = 0) ∧ (mukaiPair B (1, 0, 1 - n) (1, 0, 1 - n) = 2 * n - 2 ∧ mukaiPair B (1, 0, 1 - n) (1, 0, 1 - n) + 2 = 2 * n) ∧ (B C C = 2 * g - 2 → mukaiPair B (0, C, 1 - g) (0, C, 1 - g) + 2 = 2 * g) ∧ (mukaiPair B δ δ = -2 → sphericalRefl B δ (sphericalRefl B δ v) = v ∧ mukaiPair B (sphericalRefl B δ v) (sphericalRefl B δ w) = mukaiPair B v w) ∧ ((3 : ℤ) + 1 = 4 ∧ (19 : ℤ) + 1 = 20 ∧ (4 : ℤ) + 20 = 24) := by sorry

end OMA.S_mo_421580
