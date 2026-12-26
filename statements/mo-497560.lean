import Mathlib

/-!
# Fourier-Sato Kernel Cone, Monodromic Invariance, and Polar Duality

Source: https://mathoverflow.net/q/497560 (question body).

The question asks whether inversion of the Fourier-Sato transform on monodromic
mixed Hodge modules can be deduced simply from inversion in the non-mixed
setting, defining the transform via the natural pairing on a vector bundle and
its dual and the closed half-space cone
`P = { (x, y) in V x_S V^vee | Re <x, y> >= 0 }`.

We formalize the foundational geometry of the fiberwise Fourier-Sato kernel
`P` and its polar cone on `Fin n -> C` with the standard bilinear pairing
`<x, y> = sum_i x_i y_i`:
1. Monodromic invariance: for every nonzero `u : C`, `<u • x, u⁻¹ • y> = <x, y>`,
   so `(x, y) ∈ P` iff `(u • x, u⁻¹ • y) ∈ P`, and `P` is stable under
   nonnegative real scaling in either factor and simultaneous negation `(-x, -y)`.
2. For every subset `S`, the polar cone `S° = { y | ∀ x ∈ S, Re <x, y> >= 0 }`
   is a closed convex cone (contains `0`, closed under addition and nonnegative
   real scalar multiplication, and topologically closed).
3. Galois/bipolar laws: `S ⊆ T° ↔ T ⊆ S°`, `S ⊆ S°°`, antitonicity
   `S ⊆ T → T° ⊆ S°`, and triple-polar stabilization `S°°° = S°`.
4. The intersection of `P` with its first-factor negation equals the real
   orthogonal locus `{ (x, y) | Re <x, y> = 0 }`, and for the opposite-sign
   pairing `⟨x, -y⟩` we have `(x, -y) ∈ P ↔ Re <x, y> <= 0`.
5. Direct-sum compatibility: on `Fin m ⊕ Fin n`, the pairing splits
   additively, so `P_m × P_n` maps into `P_{m+n}` under `Sum.elim`.

Not stated: derived categories of algebraically constructible sheaves,
monodromic mixed Hodge modules, and the six-functor Fourier-Sato inversion
isomorphism `F^{wedge vee} ≅ a^* F`, which are not currently in Mathlib.

Credit: @yhay81
-/

namespace OMA.S_mo_497560

/-- Standard complex bilinear pairing on `Fin n → ℂ`. -/
def pair {n : ℕ} (x y : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, x i * y i

/-- Fiberwise Fourier-Sato kernel `P = { (x, y) | Re ⟨x, y⟩ ≥ 0 }`. -/
def fsKernel (n : ℕ) : Set ((Fin n → ℂ) × (Fin n → ℂ)) :=
  { p | 0 ≤ (pair p.1 p.2).re }

/-- Polar cone `S° = { y | ∀ x ∈ S, Re ⟨x, y⟩ ≥ 0 }`. -/
def polar {n : ℕ} (S : Set (Fin n → ℂ)) : Set (Fin n → ℂ) :=
  { y | ∀ x ∈ S, 0 ≤ (pair x y).re }

theorem main : (∀ (n : ℕ) (x y : Fin n → ℂ) (u : ℂ), u ≠ 0 → pair (u • x) (u⁻¹ • y) = pair x y ∧ ((u • x, u⁻¹ • y) ∈ fsKernel n ↔ (x, y) ∈ fsKernel n)) ∧ (∀ (n : ℕ) (x y : Fin n → ℂ) (t : ℝ), 0 ≤ t → (x, y) ∈ fsKernel n → ((t : ℂ) • x, y) ∈ fsKernel n ∧ (x, (t : ℂ) • y) ∈ fsKernel n ∧ (-x, -y) ∈ fsKernel n) ∧ (∀ (n : ℕ) (S : Set (Fin n → ℂ)), (0 : Fin n → ℂ) ∈ polar S ∧ (∀ y₁ ∈ polar S, ∀ y₂ ∈ polar S, y₁ + y₂ ∈ polar S) ∧ (∀ (t : ℝ), 0 ≤ t → ∀ y ∈ polar S, (t : ℂ) • y ∈ polar S) ∧ IsClosed (polar S)) ∧ (∀ (n : ℕ) (S T : Set (Fin n → ℂ)), (S ⊆ polar T ↔ T ⊆ polar S) ∧ (S ⊆ polar (polar S)) ∧ (S ⊆ T → polar T ⊆ polar S) ∧ polar (polar (polar S)) = polar S) ∧ (∀ (n : ℕ) (x y : Fin n → ℂ), ((x, y) ∈ fsKernel n ∧ (-x, y) ∈ fsKernel n ↔ (pair x y).re = 0) ∧ ((x, -y) ∈ fsKernel n ↔ (pair x y).re ≤ 0)) ∧ (∀ (m n : ℕ) (x₁ y₁ : Fin m → ℂ) (x₂ y₂ : Fin n → ℂ), (∑ i : Fin m ⊕ Fin n, Sum.elim x₁ x₂ i * Sum.elim y₁ y₂ i) = pair x₁ y₁ + pair x₂ y₂ ∧ ((x₁, y₁) ∈ fsKernel m → (x₂, y₂) ∈ fsKernel n → 0 ≤ (∑ i : Fin m ⊕ Fin n, Sum.elim x₁ x₂ i * Sum.elim y₁ y₂ i).re)) := by sorry

end OMA.S_mo_497560
