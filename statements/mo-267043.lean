import Mathlib

/-!
# Conjugating the creation operator q_1 by the Todd class operator on Hilbert schemes of points of the plane

Source: https://mathoverflow.net/questions/267043

For a surface S the post asks for a formula for td . q_1(alpha) . td^(-1), where td multiplies the cohomology of the Hilbert
scheme S^[n] by the Todd class of S^[n], analogous to Lehn's formula for the total Chern class of a tautological bundle.
We give and prove the exact formula for S = C^2 in localised equivariant cohomology, for the Todd class and for every other
multiplicative characteristic class.

Let the torus act on C^2 with tangent weights e1, e2. The fixed points of the Hilbert schemes are indexed by Young
diagrams lam, the classes of the fixed points form a basis, and multiplication by a characteristic class is diagonal.
The tangent weights at lam are, for each box, (leg + 1) e1 - arm e2 and -leg e1 + (arm + 1) e2. The fibre at lam of the
tautological bundle O^[n] has for each box (i, j) the weight u = -(i e1 + j e2). The creation operator q_1 maps the class
of lam to a combination of the classes of diagrams with one more box; the new box carries the weight u of the line bundle L
on the nested Hilbert scheme. Only this support property of q_1 is used.

For a function phi without zeros (the characteristic power series; for the Todd class phi(x) = x / (1 - exp(-x))), put
  G(x) = phi(x + e1) phi(x + e2) / (phi(x) phi(x + e1 + e2)).
We prove:

1. phi(T S^[n]) at lam, a product over arms and legs, is the product of phi(u) phi(e1 + e2 - u) over the boxes times the
   product of G(u - u') over all pairs of boxes. So it is expressed by the tautological bundle.
2. For every operator q with the support property of q_1, the matrix coefficient of phi . q . phi^(-1) from lam to mu =
   lam + (a box of weight u) is the coefficient of q times
     phi(u) phi(e1 + e2 - u) G(0) prod_{b in lam} G(u_b - u) G(u - u_b).
   The other coefficients vanish.
3. The Todd function has no zeros, so 1 and 2 apply to it.

In contrast to Lehn's formula the answer contains, besides the class u of L (which gives the derivatives of q_1), the Chern
roots u_b of the tautological bundle on S^[n], through the last product. Other surfaces, and the expansion in terms of the
operators q_n and their derivatives, are not treated.
-/

namespace OMA.S_mo_267043

/-- The number of boxes of lam to the right of c in its row. -/
def arm (lam : YoungDiagram) (c : ℕ × ℕ) : ℤ := (lam.rowLen c.1 : ℤ) - c.2 - 1

/-- The number of boxes of lam below c in its column. -/
def leg (lam : YoungDiagram) (c : ℕ × ℕ) : ℤ := (lam.colLen c.2 : ℤ) - c.1 - 1

/-- The characteristic function of the Todd class. -/
noncomputable def todd (x : ℝ) : ℝ := if x = 0 then 1 else x / (1 - Real.exp (-x))

/-- The value at the fixed point lam of the multiplicative class of the tangent bundle given by phi. -/
noncomputable def tangentClass (φ : ℝ → ℝ) (e₁ e₂ : ℝ) (lam : YoungDiagram) : ℝ :=
  ∏ c ∈ lam.cells, φ ((leg lam c + 1) * e₁ - arm lam c * e₂) * φ (-(leg lam c) * e₁ + (arm lam c + 1) * e₂)

/-- The weight of the tautological bundle at the box c. -/
noncomputable def taut (e₁ e₂ : ℝ) (c : ℕ × ℕ) : ℝ := -(c.1 * e₁ + c.2 * e₂)

/-- The interaction of two boxes whose weights differ by x. -/
noncomputable def G (φ : ℝ → ℝ) (e₁ e₂ x : ℝ) : ℝ := φ (x + e₁) * φ (x + e₂) / (φ x * φ (x + e₁ + e₂))

/-- The sum of the localised equivariant cohomology groups of all Hilbert schemes, with the basis of fixed points. -/
abbrev Fock : Type := YoungDiagram →₀ ℝ

/-- The operator which multiplies the class of the fixed point lam by w(lam). -/
noncomputable def diagonal (w : YoungDiagram → ℝ) : Fock →ₗ[ℝ] Fock :=
  Finsupp.lsum ℝ fun lam => (Finsupp.lsingle lam : ℝ →ₗ[ℝ] Fock) ∘ₗ LinearMap.lsmul ℝ ℝ (w lam)

/-- The diagram mu is lam together with one new box c. -/
def AddsBox (lam mu : YoungDiagram) (c : ℕ × ℕ) : Prop := c ∉ lam.cells ∧ mu.cells = insert c lam.cells

/-- The operator q only adds single boxes, like the creation operators q_1(alpha). -/
def IsCreation (q : Fock →ₗ[ℝ] Fock) : Prop :=
  ∀ lam mu, q (Finsupp.single lam 1) mu ≠ 0 → ∃ c, AddsBox lam mu c

theorem main :
    (∀ (φ : ℝ → ℝ), (∀ x, φ x ≠ 0) → ∀ (e₁ e₂ : ℝ),
      (∀ lam : YoungDiagram, tangentClass φ e₁ e₂ lam =
        (∏ c ∈ lam.cells, φ (taut e₁ e₂ c) * φ (e₁ + e₂ - taut e₁ e₂ c)) *
          ∏ b ∈ lam.cells, ∏ c ∈ lam.cells, G φ e₁ e₂ (taut e₁ e₂ b - taut e₁ e₂ c)) ∧
      (diagonal (tangentClass φ e₁ e₂) ∘ₗ diagonal (fun lam => (tangentClass φ e₁ e₂ lam)⁻¹) = LinearMap.id ∧
        diagonal (fun lam => (tangentClass φ e₁ e₂ lam)⁻¹) ∘ₗ diagonal (tangentClass φ e₁ e₂) = LinearMap.id) ∧
      ∀ q : Fock →ₗ[ℝ] Fock, IsCreation q → ∀ lam mu : YoungDiagram,
        (∀ c, AddsBox lam mu c →
          (diagonal (tangentClass φ e₁ e₂) ∘ₗ q ∘ₗ diagonal (fun lam => (tangentClass φ e₁ e₂ lam)⁻¹))
              (Finsupp.single lam 1) mu =
            (φ (taut e₁ e₂ c) * φ (e₁ + e₂ - taut e₁ e₂ c) * G φ e₁ e₂ 0 *
              ∏ b ∈ lam.cells, G φ e₁ e₂ (taut e₁ e₂ b - taut e₁ e₂ c) * G φ e₁ e₂ (taut e₁ e₂ c - taut e₁ e₂ b)) *
              q (Finsupp.single lam 1) mu) ∧
        ((∀ c, ¬ AddsBox lam mu c) →
          (diagonal (tangentClass φ e₁ e₂) ∘ₗ q ∘ₗ diagonal (fun lam => (tangentClass φ e₁ e₂ lam)⁻¹))
              (Finsupp.single lam 1) mu = 0)) ∧
    (∀ x, todd x ≠ 0) := by
  sorry

end OMA.S_mo_267043
