import Mathlib

/-!
Source: https://mathoverflow.net/questions/324307
Credit: @Kay0k1

Relate two different mod 2 indices: the eta invariant and the number of zero modes of the Dirac
operator, associated to SU(2), and the local density built from the second Chern class.

Scope: a finite dimensional model. The Dirac operator is a Hermitian matrix D which anticommutes
with a Hermitian involution Γ (chirality), and eta is the Atiyah-Patodi-Singer invariant
(dimension of the kernel plus signature) / 2. The result proves that exp(2 π i eta) is the parity
of the number of zero modes and also the parity of the chiral index, that the chiral index is the
trace of Γ, and that for a traceless 2 by 2 curvature matrix F with entries in a commutative
algebra (the even forms) the second Chern class det(i F / 2 π) is tr(F F) / (8 π^2). If the
chiral index equals the integrated second Chern class, which is the analytic index formula and is
an explicit hypothesis here, then the eta phase, the parity of zero modes and the exponential of
the local density coincide. Not covered: the analysis of the Dirac operator on a 4-manifold, the
index formula itself, the Pin-SU(2) bordism invariants of the post and the class w_2(V_SO(3)).
-/

namespace OMA.S_mo_324307

open Matrix

/-- The space of zero modes of the matrix D. -/
noncomputable def zeroModes {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) : Submodule ℂ (Fin n → ℂ) :=
  LinearMap.ker D.mulVecLin

/-- The states of chirality s (s = 1 or s = -1). -/
noncomputable def chiral {n : ℕ} (Γ : Matrix (Fin n) (Fin n) ℂ) (s : ℂ) :
    Submodule ℂ (Fin n → ℂ) :=
  LinearMap.ker (Γ - s • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin

/-- The number of zero modes. -/
noncomputable def numZero {n : ℕ} (D : Matrix (Fin n) (Fin n) ℂ) : ℕ :=
  Module.finrank ℂ (zeroModes D)

/-- The chiral index: zero modes of chirality 1 minus zero modes of chirality -1. -/
noncomputable def index {n : ℕ} (D Γ : Matrix (Fin n) (Fin n) ℂ) : ℤ :=
  (Module.finrank ℂ (zeroModes D ⊓ chiral Γ 1 : Submodule ℂ (Fin n → ℂ)) : ℤ) -
    (Module.finrank ℂ (zeroModes D ⊓ chiral Γ (-1) : Submodule ℂ (Fin n → ℂ)) : ℤ)

/-- The eta invariant: half of the number of zero modes plus the sum of the signs of the
eigenvalues (counted with multiplicity). -/
noncomputable def eta {n : ℕ} {D : Matrix (Fin n) (Fin n) ℂ} (hD : D.IsHermitian) : ℝ :=
  ((numZero D : ℝ) + ∑ i, (SignType.sign (hD.eigenvalues i) : ℝ)) / 2

/-- The second Chern form of a rank two curvature matrix: the determinant of i F / (2 π). -/
noncomputable def c2 {R : Type} [CommRing R] [Algebra ℂ R] (F : Matrix (Fin 2) (Fin 2) R) : R :=
  ((Complex.I / (2 * Real.pi) : ℂ) • F).det

theorem main :
    (∀ (n : ℕ) (D Γ : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian), Γ.IsHermitian →
      Γ * Γ = 1 → Γ * D = -(D * Γ) →
        Complex.exp (2 * Real.pi * Complex.I * (eta hD : ℂ)) = (-1) ^ numZero D ∧
        (-1 : ℂ) ^ numZero D = Complex.exp (Complex.I * Real.pi * (index D Γ : ℂ)) ∧
        (index D Γ : ℂ) = Γ.trace) ∧
    (∀ (R : Type) [CommRing R] [Algebra ℂ R] (F : Matrix (Fin 2) (Fin 2) R), F.trace = 0 →
      c2 F = (1 / (8 * Real.pi ^ 2) : ℂ) • (F * F).trace ∧
      (1 + (Complex.I / (2 * Real.pi) : ℂ) • F).det = 1 + c2 F) ∧
    (∀ (n : ℕ) (D Γ : Matrix (Fin n) (Fin n) ℂ) (hD : D.IsHermitian), Γ.IsHermitian →
      Γ * Γ = 1 → Γ * D = -(D * Γ) →
      ∀ (R : Type) [CommRing R] [Algebra ℂ R] (F : Matrix (Fin 2) (Fin 2) R) (integral : R →ₗ[ℂ] ℂ),
        F.trace = 0 → (index D Γ : ℂ) = integral (c2 F) →
          Complex.exp (2 * Real.pi * Complex.I * (eta hD : ℂ)) =
            Complex.exp (Complex.I * Real.pi / (8 * Real.pi ^ 2) * integral (F * F).trace) ∧
          (-1 : ℂ) ^ numZero D =
            Complex.exp (Complex.I * Real.pi / (8 * Real.pi ^ 2) * integral (F * F).trace)) := by
  sorry

end OMA.S_mo_324307
