import Mathlib

/-!
MathOverflow 110625: Jones Polynomial and Quantum Field Theory.

Formalizes the exact Kauffman bracket and Temperley-Lieb algebraic model underlying
Witten's Chern-Simons computation of the Jones polynomial for 2- and 3-strand braids.
Over any commutative ring R and unit A in R:
  - loop value d = -(A^2 + A^(-2)),
  - braid generators sigma_i = A * 1 + A^(-1) * e_i and inverses A^(-1) * 1 + A * e_i
    in any R-algebra H where e_1, e_2 satisfy e_i^2 = d * e_i and e_1 e_2 e_1 = e_1,
    e_2 e_1 e_2 = e_2.
Establishes Reidemeister II (invertibility), Reidemeister III (braid / Yang-Baxter relation),
the Conway-Jones skein relation, the Reidemeister I writhe identities, and the explicit
Kauffman bracket and writhe-normalized Jones polynomial of the positive trefoil closure
of sigma_1^3: V(3_1) = A^(-4) + A^(-12) - A^(-16) (i.e. t + t^3 - t^4 for t = A^(-4)).

Scope note: formalizes the exact finite algebraic skein model (Temperley-Lieb / Kauffman
bracket and trefoil evaluation) rather than the path integral of 3D Chern-Simons theory.
-/

namespace OMA.S_mo_110625

/-- Kauffman bracket loop value d = -(A^2 + A^(-2)). -/
def loopVal {R : Type*} [CommRing R] (A : Rˣ) : R :=
  -((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2)

/-- Positive braid generator sigma = A * 1 + A^(-1) * e in a Temperley-Lieb algebra. -/
def braidGen {R H : Type*} [CommRing R] [Ring H] [Algebra R H] (A : Rˣ) (e : H) : H :=
  algebraMap R H (A : R) + algebraMap R H ((A⁻¹ : Rˣ) : R) * e

/-- Inverse braid generator sigma^(-1) = A^(-1) * 1 + A * e in a Temperley-Lieb algebra. -/
def braidInv {R H : Type*} [CommRing R] [Ring H] [Algebra R H] (A : Rˣ) (e : H) : H :=
  algebraMap R H ((A⁻¹ : Rˣ) : R) + algebraMap R H (A : R) * e

/-- Exact algebraic skein relations and positive trefoil Jones polynomial computation. -/
theorem main :
    ∀ {R H : Type*} [CommRing R] [Ring H] [Algebra R H]
      (A : Rˣ) (e₁ e₂ : H),
      e₁ * e₁ = algebraMap R H (loopVal A) * e₁ →
      e₂ * e₂ = algebraMap R H (loopVal A) * e₂ →
      e₁ * e₂ * e₁ = e₁ →
      e₂ * e₁ * e₂ = e₂ →
      braidGen A e₁ * braidInv A e₁ = 1 ∧
      braidInv A e₁ * braidGen A e₁ = 1 ∧
      braidGen A e₁ * braidGen A e₂ * braidGen A e₁ =
        braidGen A e₂ * braidGen A e₁ * braidGen A e₂ ∧
      algebraMap R H (A : R) * braidGen A e₁ -
        algebraMap R H ((A⁻¹ : Rˣ) : R) * braidInv A e₁ =
        algebraMap R H ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ∧
      (A : R) * loopVal A + ((A⁻¹ : Rˣ) : R) = -((A : R) ^ 3) ∧
      ((A⁻¹ : Rˣ) : R) * loopVal A + (A : R) = -(((A⁻¹ : Rˣ) : R) ^ 3) ∧
      ∃ (c₀ c₁ : R),
        braidGen A e₁ * braidGen A e₁ * braidGen A e₁ =
          algebraMap R H c₀ + algebraMap R H c₁ * e₁ ∧
        c₀ = (A : R) ^ 3 ∧
        c₁ = (A : R) - ((A⁻¹ : Rˣ) : R) ^ 3 + ((A⁻¹ : Rˣ) : R) ^ 7 ∧
        c₀ * loopVal A + c₁ =
          -((A : R) ^ 5) - ((A⁻¹ : Rˣ) : R) ^ 3 + ((A⁻¹ : Rˣ) : R) ^ 7 ∧
        (-(((A⁻¹ : Rˣ) : R) ^ 3)) ^ 3 * (c₀ * loopVal A + c₁) =
          ((A⁻¹ : Rˣ) : R) ^ 4 + ((A⁻¹ : Rˣ) : R) ^ 12 - ((A⁻¹ : Rˣ) : R) ^ 16 := by
  sorry

end OMA.S_mo_110625
