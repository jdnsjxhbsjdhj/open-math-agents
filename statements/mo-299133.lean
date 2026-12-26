import Mathlib

/-!
Source: https://mathoverflow.net/questions/299133
Credit: @Kay0k1

Isn't the quantomorphism group really just the WKB-quantomorphism group? The quantomorphism group
integrates the Poisson algebra of a symplectic vector space, while strict quantization uses the
commutator of the star product. The post suggests that the Poisson bracket only sees the leading
semiclassical (WKB) order.

Scope: polynomial observables on the plane with coordinates q, p. The Moyal star product is defined
by its explicit bidifferential formula. The result says that the star commutator is i ħ times the
Poisson bracket up to a remainder divisible by ħ^3, that the remainder vanishes whenever the first
observable has degree at most two (the Heisenberg and metaplectic part), and that the two differ for
q^3 and p^3 at every nonzero ħ. This is an infinitesimal (Lie algebra) statement: no group is integrated, no
general symplectic manifold is treated, and no statement about wave functions is made.
-/

namespace OMA.S_mo_299133

open MvPolynomial

/-- Polynomial observables on the phase plane. -/
abbrev Obs := MvPolynomial (Fin 2) ℂ

/-- The position coordinate. -/
noncomputable def q : Obs := X 0

/-- The momentum coordinate. -/
noncomputable def p : Obs := X 1

/-- The derivative in the position coordinate. -/
noncomputable def dq (f : Obs) : Obs := pderiv 0 f

/-- The derivative in the momentum coordinate. -/
noncomputable def dp (f : Obs) : Obs := pderiv 1 f

/-- The Poisson bracket. -/
noncomputable def poisson (f g : Obs) : Obs := dq f * dp g - dp f * dq g

/-- The n-th power of the Poisson bidifferential operator. -/
noncomputable def bidiff (n : ℕ) (f g : Obs) : Obs :=
  ∑ k ∈ Finset.range (n + 1),
    C ((-1) ^ k * (n.choose k : ℂ)) * (dq^[n - k] (dp^[k] f) * dq^[k] (dp^[n - k] g))

/-- The Moyal star product: the sum over n of (i ħ / 2)^n / n! times the n-th bidifferential
operator. The terms with n above the sum of the total degrees vanish, so the sum is finite. -/
noncomputable def star (ħ : ℂ) (f g : Obs) : Obs :=
  ∑ n ∈ Finset.range (f.totalDegree + g.totalDegree + 2),
    C ((Complex.I * ħ / 2) ^ n / (n.factorial : ℂ)) * bidiff n f g

/-- The commutator of the star product. -/
noncomputable def moyal (ħ : ℂ) (f g : Obs) : Obs := star ħ f g - star ħ g f

theorem main :
    (∀ f g : Obs, ∃ (N : ℕ) (R : ℕ → Obs), ∀ ħ : ℂ,
      moyal ħ f g = C (Complex.I * ħ) * poisson f g +
        C (ħ ^ 3) * ∑ j ∈ Finset.range N, C (ħ ^ j) * R j) ∧
    (∀ (ħ : ℂ) (f g : Obs), f.totalDegree ≤ 2 →
      moyal ħ f g = C (Complex.I * ħ) * poisson f g) ∧
    (∀ ħ : ℂ, moyal ħ (q ^ 3) (p ^ 3) =
      C (Complex.I * ħ) * poisson (q ^ 3) (p ^ 3) - C (3 / 2 * Complex.I * ħ ^ 3)) ∧
    (∀ ħ : ℂ, ħ ≠ 0 →
      moyal ħ (q ^ 3) (p ^ 3) ≠ C (Complex.I * ħ) * poisson (q ^ 3) (p ^ 3)) := by
  sorry

end OMA.S_mo_299133
