import Mathlib

namespace OMA.S_mo_426168

open scoped BigOperators

/-- Dimension of `H^0(ℙ³, 𝒪(m))` for all `m ∈ ℤ`. -/
def h0P3 (m : ℤ) : ℕ :=
  if 0 ≤ m then Nat.choose (m.toNat + 3) 3 else 0

/-- Dimension of `H^3(ℙ³, 𝒪(m))` for all `m ∈ ℤ`. -/
def h3P3 (m : ℤ) : ℕ :=
  if m ≤ -4 then Nat.choose ((-m - 1).toNat) 3 else 0

/-- Dimension of `H^i(ℙ³, 𝒪(m))` for all `i ∈ ℕ` and `m ∈ ℤ`. -/
def hiP3 (i : ℕ) (m : ℤ) : ℕ :=
  if i = 0 then h0P3 m else if i = 3 then h3P3 m else 0

/-- Euler characteristic `χ(ℙ³, 𝒪(m)) = ∑_{i=0}^{3} (-1)^i h^i(ℙ³, 𝒪(m))`. -/
def chiP3 (m : ℤ) : ℤ :=
  ∑ i ∈ Finset.range 4, (-1 : ℤ) ^ i * (hiP3 i m : ℤ)

/-- Euler characteristic `χ(ℙ¹, 𝒪(m)) = h^0(ℙ¹, 𝒪(m)) - h^1(ℙ¹, 𝒪(m))`. -/
def chiP1 (m : ℤ) : ℤ :=
  (if 0 ≤ m then m + 1 else 0) - (if m ≤ -2 then -m - 1 else 0)

/-- The determinant polynomial `x₀ x₃ - x₁ x₂` cutting out the boundary divisor
`D = {det = 0} ≅ ℙ¹ × ℙ¹` inside the wonderful compactification `ℙ(Mat₂ₓ₂) ≅ ℙ³` of `PGL₂`. -/
noncomputable def detPoly (k : Type*) [CommRing k] : MvPolynomial (Fin 4) k :=
  MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 2

/-- Borel–Weil–Bott cohomology theorem for the wonderful compactification `X = ℙ(Mat₂ₓ₂) ≅ ℙ³`
of `PGL₂` over an arbitrary field `k` of characteristic `p > 0`:
1. `H⁰(ℙ³_k, 𝒪(m))` (realized as degree-`m` homogeneous polynomials in 4 variables) has
   dimension `C(m + 3, 3)` for every `m ≥ 0`.
2. Serre duality `h³(ℙ³, 𝒪(m)) = h⁰(ℙ³, 𝒪(-m - 4))` holds for every `m ∈ ℤ`.
3. Complete cohomology vanishing in the gap `-3 ≤ m ≤ -1`.
4. Intermediate cohomology vanishing `h¹ = h² = 0` for all `m ∈ ℤ`.
5. Exact Hilbert/Euler characteristic polynomial `6 χ(ℙ³, 𝒪(m)) = (m+1)(m+2)(m+3)` for all `m ∈ ℤ`.
6. Compatibility with the boundary divisor `D = {det = 0} ≅ ℙ¹ × ℙ¹` via
   `χ(ℙ³, 𝒪(m)) - χ(ℙ³, 𝒪(m - 2)) = χ(ℙ¹, 𝒪(m))²`.
7. The boundary equation `detPoly k` is homogeneous of degree `2`, nonzero in every
   characteristic `p > 0`, and multiplication by `detPoly k` injects degree-`m` homogeneous
   polynomials into degree-`(m + 2)` homogeneous polynomials. -/
theorem main :
    ∀ {k : Type} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p],
    (∀ m : ℕ, Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 4) k m) = h0P3 (m : ℤ)) ∧
    (∀ m : ℤ, h3P3 m = h0P3 (-m - 4)) ∧
    (∀ m : ℤ, -3 ≤ m → m ≤ -1 → ∀ i : ℕ, hiP3 i m = 0) ∧
    (∀ m : ℤ, hiP3 1 m = 0 ∧ hiP3 2 m = 0) ∧
    (∀ m : ℤ, 6 * chiP3 m = (m + 1) * (m + 2) * (m + 3)) ∧
    (∀ m : ℤ, chiP3 m - chiP3 (m - 2) = (chiP1 m) ^ 2) ∧
    (detPoly k).IsHomogeneous 2 ∧
    detPoly k ≠ 0 ∧
    (∀ m : ℕ, ∀ f g : MvPolynomial (Fin 4) k,
      f ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k m →
      g ∈ MvPolynomial.homogeneousSubmodule (Fin 4) k m →
      detPoly k * f = detPoly k * g → f = g) := by
  sorry

end OMA.S_mo_426168
