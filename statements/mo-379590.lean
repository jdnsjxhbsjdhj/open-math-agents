import Mathlib

/-!
# A zeta regularised Euler class which gives the Todd class for loop spaces

Source: https://mathoverflow.net/questions/379590
Credit: @Kay0k1

The post asks for a rigorous notion of regularised Euler class that is the usual Euler class for finite dimensional bundles and that
gives the Todd class for the normal bundle of `X` in its loop space `LX`.

By the splitting principle a bundle is described by its Chern roots.  The restriction of `T(LX)` to the constant loops `X` splits
into Fourier modes: for each Chern root `x` of `T X` and each integer `n` there is a line bundle with equivariant first Chern class
`x + n u`, where `u` is the generator for the rotation of loops, here normalised to `u = 2 π i`.  The mode `n = 0` is `T X`, the modes
`n ≠ 0` form the normal bundle.

For a family `w` of nonzero numbers (values of the roots) `IsRegEuler w e` says that `e` is the zeta regularised product: the series
`∑ w_i ^ (-s)` converges for `Re s` large to an entire function `Z`, and `e = exp (- Z' 0)`.  Powers use the principal branch.

(1) The value `e` is determined by `w`.
(2) For a finite family it is the product, that is the usual Euler class (top Chern class) in terms of the roots.
(3) It is multiplicative for direct sums.
(4) For roots `x_1, ..., x_r` with positive real part the regularised Euler class of `T(LX)` on `X` is `∏ (1 - exp (- x_j))`.
(5) The regularised Euler class of the normal bundle is the inverse of `∏ x_j / (1 - exp (- x_j))`, that is of the Todd class.
(6) The function `x / (1 - exp (- x))` is given for `0 < |x| < 2π` by a power series with constant term `1`.  This power series
    in the Chern roots is the Todd class in cohomology.
-/

namespace OMA.S_mo_379590

/-- `e` is the zeta regularised product of the family `w`. -/
def IsRegEuler {ι : Type} (w : ι → ℂ) (e : ℂ) : Prop :=
  (∀ i, w i ≠ 0) ∧ ∃ (σ : ℝ) (Z : ℂ → ℂ), Differentiable ℂ Z ∧
    (∀ s : ℂ, σ < s.re → HasSum (fun i => w i ^ (-s)) (Z s)) ∧ e = Complex.exp (-deriv Z 0)

/-- The weight of the Fourier mode `n` for the Chern root `x`. -/
noncomputable def mode (x : ℂ) (n : ℤ) : ℂ := x + 2 * Real.pi * Complex.I * n

theorem main :
    -- (1)
    (∀ (ι : Type) (w : ι → ℂ) (e e' : ℂ), IsRegEuler w e → IsRegEuler w e' → e = e') ∧
    -- (2)
    (∀ (ι : Type) [Fintype ι] (w : ι → ℂ), (∀ i, w i ≠ 0) → IsRegEuler w (∏ i, w i)) ∧
    -- (3)
    (∀ (ι κ : Type) (w : ι → ℂ) (w' : κ → ℂ) (e e' : ℂ), IsRegEuler w e → IsRegEuler w' e' →
      IsRegEuler (Sum.elim w w') (e * e')) ∧
    -- (4)
    (∀ (r : ℕ) (x : Fin r → ℂ), (∀ j, 0 < (x j).re) →
      IsRegEuler (fun p : Fin r × ℤ => mode (x p.1) p.2) (∏ j, (1 - Complex.exp (-x j)))) ∧
    -- (5)
    (∀ (r : ℕ) (x : Fin r → ℂ), (∀ j, 0 < (x j).re) →
      IsRegEuler (fun p : Fin r × {n : ℤ | n ≠ 0} => mode (x p.1) p.2) (∏ j, x j / (1 - Complex.exp (-x j)))⁻¹) ∧
    -- (6)
    (∃ T : ℕ → ℂ, T 0 = 1 ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ < 2 * Real.pi →
      HasSum (fun n => T n * x ^ n) (x / (1 - Complex.exp (-x)))) := by
  sorry

end OMA.S_mo_379590
