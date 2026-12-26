import Mathlib

/-!
# Ideal sheaves of points on `ℂ³` as solutions of perturbed Hermitian Yang-Mills equations

Source: https://mathoverflow.net/questions/359847
Credit: @Kay0k1

The post asks, as its first question, for a version of the (perturbed) Hermitian Yang-Mills equations whose
solutions recover the Donaldson-Thomas invariants of ideal sheaves.  An ideal sheaf is not a vector
bundle, so rank one connections on the manifold itself do not suffice.

The theorem confirms the known proposal in the basic local case: the space `ℂ³`, and ideal sheaves of
`n` points.  On a noncommutative deformation of `ℂ³`, with parameter `ζ > 0`, the equations for a rank one
instanton of charge `n` become equations for three `n × n` matrices `B₀, B₁, B₂` and a vector `v`.
* `IsInstanton`: `[Bᵢ, Bⱼ] = 0` (the curvature has type `(1,1)`) and `∑ [Bᵢ, Bᵢ*] + v v* = ζ` (the Hermitian
  Yang-Mills equation, a moment map equation for the unitary group).
* `IsPerturbed`: the elliptic system with one more field `φ`, which corresponds to a `(0,3)`-form:
  `[Bᵢ, Bᵢ₊₁] + [Bᵢ₊₂*, φ] = 0`, `∑ [Bᵢ, Bᵢ*] + [φ*, φ] + v v* = ζ` and `φ* v = 0`.
* `Corresponds J B v`: for the ideal `J` of `ℂ[x₀, x₁, x₂]` there is an isomorphism of `ℂ[x₀, x₁, x₂] / J`
  with `ℂⁿ` which maps `1` to `v` and multiplication by `xᵢ` to `Bᵢ`.

(1) Each solution of the Hermitian Yang-Mills equations corresponds to exactly one ideal.
(2) An ideal arises in this way if and only if its quotient has dimension `n`, that is if it is the ideal
    of a subscheme of length `n`.
(3) Two solutions correspond to the same ideal if and only if they are gauge equivalent, that is
    conjugate under the unitary group.
(4) The perturbed equations have the same solutions, with `φ = 0`.

So the moduli space of solutions modulo gauge is, as a set, the Hilbert scheme of `n` points on `ℂ³`.  This
is the moduli space of ideal sheaves whose invariants are the Donaldson-Thomas invariants of `ℂ³`.

Caveats: the derivation of the matrix equations from gauge theory is cited, not formalized.  The
bijection is one of sets; the virtual counts themselves and ideal sheaves of curves are not treated.  The
sign of `[φ*, φ]` depends on conventions in the literature, and (4) is for the sign written here.  The second
question of the post, on symplectic or almost complex manifolds, is not treated.
-/

namespace OMA.S_mo_359847

open Matrix

/-- The ring of functions on `ℂ³`. -/
abbrev Fun3 := MvPolynomial (Fin 3) ℂ

variable {n : ℕ}

/-- The commutator. -/
def brk (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := A * B - B * A

/-- The Hermitian Yang-Mills equations for a rank one instanton of charge `n`. -/
structure IsInstanton (ζ : ℝ) (B : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : Prop where
  flat : ∀ i j, brk (B i) (B j) = 0
  moment : ∑ i, brk (B i) (B i)ᴴ + vecMulVec v (star v) = (ζ : ℂ) • 1

/-- The perturbed equations with the additional field `φ`. -/
structure IsPerturbed (ζ : ℝ) (B : Fin 3 → Matrix (Fin n) (Fin n) ℂ)
    (φ : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : Prop where
  flat : ∀ i : Fin 3, brk (B i) (B (i + 1)) + brk (B (i + 2))ᴴ φ = 0
  moment : ∑ i, brk (B i) (B i)ᴴ + brk φᴴ φ + vecMulVec v (star v) = (ζ : ℂ) • 1
  framing : φᴴ *ᵥ v = 0

/-- `(ℂⁿ, B, v)` is isomorphic to the quotient by `J` with multiplication by the coordinates and `1`. -/
def Corresponds (J : Ideal Fun3) (B : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : Prop :=
  ∃ π : Fun3 →ₗ[ℂ] (Fin n → ℂ), π 1 = v ∧ (∀ i p, π (MvPolynomial.X i * p) = B i *ᵥ π p) ∧
    Function.Surjective π ∧ ∀ p, p ∈ J ↔ π p = 0

theorem main :
    ∀ (ζ : ℝ), 0 < ζ → ∀ n : ℕ,
      -- (1)
      (∀ (B : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ), IsInstanton ζ B v →
        ∃! J, Corresponds J B v) ∧
      -- (2)
      (∀ J : Ideal Fun3, (∃ (B : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
          IsInstanton ζ B v ∧ Corresponds J B v) ↔
        Module.Finite ℂ (Fun3 ⧸ J) ∧ Module.finrank ℂ (Fun3 ⧸ J) = n) ∧
      -- (3)
      (∀ (J : Ideal Fun3) (B B' : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (v v' : Fin n → ℂ),
        IsInstanton ζ B v → IsInstanton ζ B' v' → Corresponds J B v →
          (Corresponds J B' v' ↔ ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ,
            (∀ i, B' i = U * B i * Uᴴ) ∧ v' = U *ᵥ v)) ∧
      -- (4)
      (∀ (B : Fin 3 → Matrix (Fin n) (Fin n) ℂ) (φ : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ),
        IsPerturbed ζ B φ v ↔ IsInstanton ζ B v ∧ φ = 0) := by
  sorry

end OMA.S_mo_359847
