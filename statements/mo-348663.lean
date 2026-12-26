import Mathlib

/-!
# Vafa-Witten invariants of rank one: a finite count and the modular transformation for K3 surfaces

Source: https://mathoverflow.net/questions/348663

The post asks what the Vafa-Witten invariants mean for mathematicians, given that the count of solutions seems to give
infinity. According to Vafa and Witten the generating series of the invariants is a modular form.

In rank one the invariant of charge n of a surface X is, up to sign, the Euler number of the Hilbert scheme of n points of X.
When X is a toric surface with e fixed points of the torus, this number is a finite count: it is the number of fixed points
of the torus on the Hilbert scheme, which are families of e monomial ideals in two variables, that is e Young diagrams, with
n boxes in total. By the formula of Göttsche the answer depends only on the Euler number e of X. `VW e n` is this count. For a K3
surface e = 24.

`main` states:
1. The count is finite.
2. (Formula of Göttsche for the count.) The generating series of `VW e` is the inverse of the product of (1 - X^k)^e, k ≥ 1.
   This is stated for the coefficients up to N, with the factors k ≤ N.
3. The first values, for the projective plane (e = 3) and for K3 surfaces (e = 24).
4. For e = 24 and τ in the upper half plane, the series Z(τ) = q^(-1) (sum of VW 24 n q^n), with q = exp(2 π i τ), converges
   absolutely, and Z(τ) is the inverse of the modular discriminant.
5. (S-duality.) Z(τ + 1) = Z(τ) and Z(-1/τ) = τ^(-12) Z(τ).
-/

namespace OMA.S_mo_348663

open UpperHalfPlane

/-- The number of families of `e` Young diagrams with `n` boxes in total. -/
noncomputable def VW (e n : ℕ) : ℕ := Nat.card {μ : Fin e → YoungDiagram // ∑ i, (μ i).card = n}

/-- The parameter `q = exp(2 π i τ)`. -/
noncomputable def nome (τ : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)

/-- The partition function for K3 surfaces in rank one. -/
noncomputable def Z (τ : ℂ) : ℂ := (nome τ)⁻¹ * ∑' n : ℕ, (VW 24 n : ℂ) * nome τ ^ n

theorem main :
    -- 1. the count is finite
    (∀ e n : ℕ, Finite {μ : Fin e → YoungDiagram // ∑ i, (μ i).card = n}) ∧
    -- 2. the generating series
    (∀ e N n : ℕ, n ≤ N → PowerSeries.coeff n ((PowerSeries.mk fun n => (VW e n : ℤ)) *
      ∏ k ∈ Finset.range N, (1 - PowerSeries.X ^ (k + 1)) ^ e) = if n = 0 then 1 else 0) ∧
    -- 3. first values
    ((VW 3 0 = 1 ∧ VW 3 1 = 3 ∧ VW 3 2 = 9 ∧ VW 3 3 = 22 ∧ VW 3 4 = 51) ∧
      (VW 24 0 = 1 ∧ VW 24 1 = 24 ∧ VW 24 2 = 324 ∧ VW 24 3 = 3200 ∧ VW 24 4 = 25650)) ∧
    -- 4. convergence, and the modular discriminant
    (∀ τ : ℍ, Summable (fun n : ℕ => ‖(VW 24 n : ℂ) * nome τ ^ n‖) ∧ Z τ = (ModularForm.discriminant τ)⁻¹) ∧
    -- 5. modular transformations
    (∀ τ : ℂ, 0 < τ.im → Z (τ + 1) = Z τ ∧ Z (-1 / τ) = (τ ^ 12)⁻¹ * Z τ) := by
  sorry

end OMA.S_mo_348663
