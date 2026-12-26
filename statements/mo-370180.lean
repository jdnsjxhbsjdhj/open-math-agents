import Mathlib

/-!
# What a quantization of all polynomial observables can and cannot do

Source: https://mathoverflow.net/questions/370180
Credit: @Kay0k1

The post recalls the obstruction of Groenewold and asks for the limitations and the status of quantization procedures.  The theorem
locates the obstruction for the phase space with coordinates `q, p`.  Write `c = i ħ`, a complex number that is not zero.
A Dirac quantization is a linear map `Q` from polynomial observables to a complex algebra with `Q 1 = 1` and
`Q f Q g - Q g Q f = c Q {f, g}` for all `f, g`.

(1) Such a map exists for all polynomial observables: `preQ` below is the Kostant-Souriau prequantization, the first step of
    geometric quantization.  It acts on functions of both `q` and `p`.
(2) The price is reducibility: the operator `p + c ∂/∂q` commutes with `Q q` and `Q p` and is not a scalar.
(3) No Dirac quantization in any nontrivial algebra is irreducible, in the sense that only scalars commute with `Q q` and `Q p`.
    The commutator rule is only used for observables of degree at most three.
(4) The condition in (3) holds for the Schrödinger operators `q` and `-c d/dq` on polynomials in one variable.  So it is not an empty
    condition, and no Dirac quantization of all polynomials extends them.

So with the full commutator rule one has to give up either irreducibility, or part of the observables, or the exact rule (as in
deformation quantization, where it holds only up to higher order in `ħ`).
-/

namespace OMA.S_mo_370180

open MvPolynomial

/-- Polynomial observables in `q = X 0` and `p = X 1`. -/
abbrev Obs : Type := MvPolynomial (Fin 2) ℂ

/-- The Poisson bracket with `{q, p} = 1`. -/
noncomputable def pb (f g : Obs) : Obs := pderiv 0 f * pderiv 1 g - pderiv 1 f * pderiv 0 g

/-- The Dirac conditions for observables of degree at most `d`. -/
def IsDirac {A : Type} [Ring A] [Algebra ℂ A] (c : ℂ) (d : ℕ) (Q : Obs →ₗ[ℂ] A) : Prop :=
  Q 1 = 1 ∧ ∀ f g : Obs, f.totalDegree ≤ d → g.totalDegree ≤ d → Q f * Q g - Q g * Q f = c • Q (pb f g)

/-- Only scalars commute with `Q q` and `Q p`. -/
def Irred {A : Type} [Ring A] [Algebra ℂ A] (x p : A) : Prop :=
  ∀ T : A, T * x = x * T → T * p = p * T → ∃ z : ℂ, T = algebraMap ℂ A z

/-- The Kostant-Souriau operator `φ ↦ c {f, φ} + (f - p ∂f/∂p) φ`. -/
noncomputable def preQ (c : ℂ) : Obs →ₗ[ℂ] Module.End ℂ Obs :=
  LinearMap.mk₂ ℂ (fun f φ => c • pb f φ + (f - X 1 * pderiv 1 f) * φ)
    (fun f g φ => by simp only [pb, map_add, smul_eq_C_mul]; ring)
    (fun z f φ => by simp only [pb, smul_eq_C_mul, pderiv_C_mul]; ring)
    (fun f φ ψ => by simp only [pb, map_add, smul_eq_C_mul]; ring)
    (fun z f φ => by simp only [pb, smul_eq_C_mul, pderiv_C_mul]; ring)

theorem main :
    -- (1)
    (∀ (c : ℂ) (d : ℕ), IsDirac c d (preQ c)) ∧
    -- (2)
    (∀ c : ℂ, ¬ Irred (preQ c (X 0)) (preQ c (X 1))) ∧
    -- (3)
    (∀ (A : Type) [Ring A] [Algebra ℂ A] [Nontrivial A] (c : ℂ), c ≠ 0 → ∀ Q : Obs →ₗ[ℂ] A,
      IsDirac c 3 Q → ¬ Irred (Q (X 0)) (Q (X 1))) ∧
    -- (4)
    (∀ c : ℂ, c ≠ 0 →
      Irred (LinearMap.mulLeft ℂ (Polynomial.X : Polynomial ℂ)) ((-c) • (Polynomial.derivative : Module.End ℂ (Polynomial ℂ))) ∧
      ¬ ∃ Q : Obs →ₗ[ℂ] Module.End ℂ (Polynomial ℂ), IsDirac c 3 Q ∧
        Q (X 0) = LinearMap.mulLeft ℂ (Polynomial.X : Polynomial ℂ) ∧
        Q (X 1) = (-c) • (Polynomial.derivative : Module.End ℂ (Polynomial ℂ))) := by
  sorry

end OMA.S_mo_370180
