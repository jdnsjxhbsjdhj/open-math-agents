import Mathlib

/-!
# Maass cusp-form eigenvalues and periods

Source: https://mathoverflow.net/questions/331892
Credit: @bUbUsHeD

This is the source's conjecture about Laplace eigenvalues, not Hecke eigenvalues.
Maass waveforms have weight zero. Dirichlet characters are allowed, as in the
examples in the source-linked notes by Kevin Buzzard:
https://www.ma.imperial.ac.uk/~buzzard/maths/research/notes/explicit_maass_forms.pdf

The positive hyperbolic Laplacian is `-y^2 (d_x^2 + d_y^2)`. Cuspidality means
vanishing constant terms at every cusp, together with moderate growth. After
an arbitrary integral change of cusp, `N` is a period (it need not be the
least period), so the constant-term integral is over `[0,N]`.

Periods use the absolutely convergent integral definition of Kontsevich--Zagier:
https://repo-archives.ihes.fr/FONDS_IHES/I_Prepublications/KONTSEVICH/Depuis_1994/M_01_22/M_01_22_web.pdf
The rational semialgebraic sets below are finite unions of basic sets defined
by polynomial equalities and strict inequalities. Removing the denominator's
zero set does not alter an absolutely convergent period integral. Complex
periods have real and imaginary parts which are real periods. Their fraction
field consists of quotients with nonzero denominator.
-/

open Set MeasureTheory
open scoped ContDiff MatrixGroups

namespace OMA.S_mo_331892

noncomputable def polyValue {n : ℕ} (p : MvPolynomial (Fin n) ℚ)
    (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval₂ (algebraMap ℚ ℝ) x p

def IsRationalSemialgebraic {n : ℕ} (s : Set (Fin n → ℝ)) : Prop :=
  ∃ (m : ℕ) (p₀ p₁ : Fin m → Finset (MvPolynomial (Fin n) ℚ)),
    s = ⋃ i, {x | (∀ p ∈ p₀ i, polyValue p x = 0) ∧
      ∀ p ∈ p₁ i, 0 < polyValue p x}

def IsRealPeriod (r : ℝ) : Prop :=
  ∃ (n : ℕ) (s : Set (Fin n → ℝ)) (p q : MvPolynomial (Fin n) ℚ),
    IsRationalSemialgebraic s ∧
    (∀ x ∈ s, polyValue q x ≠ 0) ∧
    IntegrableOn (fun x => polyValue p x / polyValue q x) s ∧
    r = ∫ x in s, polyValue p x / polyValue q x

def IsPeriod (z : ℂ) : Prop :=
  IsRealPeriod z.re ∧ IsRealPeriod z.im

def InPeriodField (z : ℂ) : Prop :=
  ∃ p q : ℂ, IsPeriod p ∧ IsPeriod q ∧ q ≠ 0 ∧ z = p / q

noncomputable def mobius (g : SL(2, ℤ)) (z : ℂ) : ℂ :=
  ((g 0 0 : ℂ) * z + (g 0 1 : ℂ)) / ((g 1 0 : ℂ) * z + (g 1 1 : ℂ))

noncomputable def hyperbolicLaplacian (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(z.im ^ 2) • (fderiv ℝ (fun w => fderiv ℝ f w 1) z 1 +
    fderiv ℝ (fun w => fderiv ℝ f w Complex.I) z Complex.I)

def IsMaassCuspForm (N : ℕ) (χ : DirichletCharacter ℂ N)
    (eigenvalue : ℂ) (f : ℂ → ℂ) : Prop :=
  ContDiffOn ℝ ∞ f {z | 0 < z.im} ∧
  (∃ z : ℂ, 0 < z.im ∧ f z ≠ 0) ∧
  (∀ g : CongruenceSubgroup.Gamma0 N, ∀ z : ℂ, 0 < z.im →
    f (mobius g.1 z) = χ (CongruenceSubgroup.Gamma0Map N g) * f z) ∧
  (∀ z : ℂ, 0 < z.im → hyperbolicLaplacian f z = eigenvalue * f z) ∧
  (∀ g : SL(2, ℤ), ∃ (C : ℝ) (k : ℕ), 0 < C ∧
    ∀ x y : ℝ, 1 ≤ y → ‖f (mobius g ((x : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C * y ^ k) ∧
  (∀ g : SL(2, ℤ), ∀ y : ℝ, 0 < y →
    (∫ x : ℝ in 0..(N : ℝ), f (mobius g ((x : ℂ) + (y : ℂ) * Complex.I))) = 0)

/-- Every Laplace eigenvalue of a Maass cusp form on `Γ₀(N)` belongs to the
fraction field of the Kontsevich--Zagier periods. -/
theorem main :
    ∀ (N : ℕ), 0 < N → ∀ (χ : DirichletCharacter ℂ N) (eigenvalue : ℂ) (f : ℂ → ℂ),
      IsMaassCuspForm N χ eigenvalue f → InPeriodField eigenvalue := by
  sorry

end OMA.S_mo_331892
