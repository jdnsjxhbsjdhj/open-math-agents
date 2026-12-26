import Mathlib

/-!
# Direct image of O_N box F along an action map, for N the additive group

Source: https://mathoverflow.net/questions/379475

The question asks how to compute the D-module direct image of O_N box F along the action map
act : N x X -> X. Here N is the additive group over a field k of characteristic zero and
X = Spec R is affine. The action is a coaction rho : R -> R[t], and F is a module M over R with a
flat connection, that is a left D-module when X is smooth. The direct image is computed by the
relative de Rham complex of act, which has two terms and one differential. The theorem identifies
the relative vector field, the differential on M[t], its kernel (degree -1) and its cokernel
(degree 0) in terms of the single operator by which the generator of the action acts on M.
-/

namespace OMA.S_mo_379475

open Polynomial

/-- The algebra map rho : R -> R[t] is the comorphism of an action of the additive group:
the function r goes to the function r(t . x), with 0 . x = x and s . (t . x) = (s + t) . x. -/
structure IsAdditiveGroupAction {k R : Type} [Field k] [CommRing R] [Algebra k R]
    (rho : R →ₐ[k] R[X]) : Prop where
  zero_act : ∀ r : R, (rho r).eval 0 = r
  add_act : ∀ r : R, (rho r).map (rho : R →+* R[X]) =
    (rho r).eval₂ ((C : R[X] →+* R[X][X]).comp (C : R →+* R[X])) (X + C X)

/-- A flat connection on an R-module M: every k-derivation of R acts on M, R-linearly in the
derivation, with the Leibniz rule and compatibly with brackets. For R smooth this is the same as a
left module over the ring of differential operators. -/
structure FlatConnection (k R M : Type) [Field k] [CommRing R] [Algebra k R]
    [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M] where
  nabla : Derivation k R R →ₗ[R] Module.End k M
  leibniz : ∀ (D : Derivation k R R) (r : R) (m : M),
    nabla D (r • m) = D r • m + r • nabla D m
  flat : ∀ (D E : Derivation k R R) (m : M),
    nabla ⁅D, E⁆ m = nabla D (nabla E m) - nabla E (nabla D m)

theorem main : ∀ (k R : Type) [Field k] [CharZero k] [CommRing R] [Algebra k R]
    (rho : R →ₐ[k] R[X]), IsAdditiveGroupAction rho →
    -- the infinitesimal generator D of the action
    ∃ D : Derivation k R R, (∀ r, D r = (rho r).coeff 1) ∧
    -- the vector field d/dt - D on N x X spans the vector fields along the fibres of act
    ∃ theta : Derivation k R[X] R[X],
      (∀ (n : ℕ) (a : R), theta (monomial n a) = n • monomial (n - 1) a - monomial n (D a)) ∧
      theta X = 1 ∧ (∀ r, theta (rho r) = 0) ∧
      (∀ E : Derivation k R[X] R[X], (∀ r, E (rho r) = 0) → E = E X • theta) ∧
    ∀ (M : Type) [AddCommGroup M] [Module k M] [Module R M] [IsScalarTower k R M]
      (F : FlatConnection k R M),
      -- the differential of the relative de Rham complex of O_N box M, which is M[t] -> M[t]
      ∃ d : PolynomialModule R M →ₗ[k] PolynomialModule R M,
        (∀ (n : ℕ) (m : M), d (PolynomialModule.single R n m) =
          n • PolynomialModule.single R (n - 1) m - PolynomialModule.single R n (F.nabla D m)) ∧
        (∀ (f : R[X]) (v : PolynomialModule R M), d (f • v) = theta f • v + f • d v) ∧
        (∀ (r : R) (v : PolynomialModule R M), d (rho r • v) = rho r • d v) ∧
        -- degree -1: restriction to t = 0 maps the kernel isomorphically onto the elements of M
        -- killed by a power of the generator, compatibly with the functions on X
        (∃ e : LinearMap.ker d ≃ₗ[k] Module.End.maxGenEigenspace (F.nabla D) 0,
          ∀ v, (e v : M) = PolynomialModule.eval (0 : R) (v : PolynomialModule R M)) ∧
        (∀ (r : R) (v : PolynomialModule R M), PolynomialModule.eval (0 : R) (rho r • v) =
          r • PolynomialModule.eval (0 : R) v) ∧
        -- degree 0: every class is the class of some m t^n, and such a class vanishes exactly when
        -- m / D^(n+1) lies in the image of M in the localization M[1/D]; so H^0 = M[1/D] / M
        (∀ v : PolynomialModule R M, ∃ (n : ℕ) (m : M),
          v - PolynomialModule.single R n m ∈ LinearMap.range d) ∧
        (∀ (n : ℕ) (m : M), PolynomialModule.single R n m ∈ LinearMap.range d ↔
          ∃ (j : ℕ) (x : M), (F.nabla D ^ j) m = (F.nabla D ^ (j + n + 1)) x) := by
  sorry

end OMA.S_mo_379475
