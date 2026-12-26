import Mathlib

/-!
# Chevalley-twisted dual versus naive dual of a Lie algebra representation

Source: https://mathoverflow.net/questions/115880
Credit: @Kay0k1

Algebraic mechanism behind the two dualities on category O that the question compares with
duality of D-modules. Let rho be a representation of a Lie algebra L on M and tau a linear
anti-involution-type map of L (tau [x,y] = [tau y, tau x], e.g. the Chevalley transpose).
(1) The twisted dual action (x . f) = f o rho (tau x) on linear functionals is again a
representation. (2) If tau fixes h, a functional of weight mu for h in the twisted dual kills
every vector of weight lam for h unless lam = mu: the twisted dual has the same weights, so it
stays in category O for the same Borel. (3) The naive dual action (x . f) = - f o rho x is a
representation, and (4) there a functional of weight mu kills weight lam vectors unless
lam = - mu: weights are negated, which is the passage to the opposite Borel mentioned in the
question. Scope: only this linear-algebra mechanism; D-modules, localization, twists and the
comparison with Verdier duality are not formalized. Weak fit: the post is a reference request.
-/

namespace OMA.S_mo_115880

theorem main :
    ∀ (K L M : Type) [Field K] [LieRing L] [LieAlgebra K L] [AddCommGroup M] [Module K M]
      (ρ : L →ₗ[K] Module.End K M) (τ : L →ₗ[K] L),
      (∀ x y : L, ρ ⁅x, y⁆ = ρ x * ρ y - ρ y * ρ x) →
      (∀ x y : L, τ ⁅x, y⁆ = ⁅τ y, τ x⁆) →
      (∀ (x y : L) (f : M →ₗ[K] K),
          f.comp (ρ (τ ⁅x, y⁆)) = (f.comp (ρ (τ y))).comp (ρ (τ x)) - (f.comp (ρ (τ x))).comp (ρ (τ y))) ∧
      (∀ (h : L) (lam mu : K) (m : M) (f : M →ₗ[K] K), τ h = h → ρ h m = lam • m →
          f.comp (ρ (τ h)) = mu • f → lam ≠ mu → f m = 0) ∧
      (∀ (x y : L) (f : M →ₗ[K] K),
          -(f.comp (ρ ⁅x, y⁆)) = -((-(f.comp (ρ y))).comp (ρ x)) - -((-(f.comp (ρ x))).comp (ρ y))) ∧
      (∀ (h : L) (lam mu : K) (m : M) (f : M →ₗ[K] K), ρ h m = lam • m →
          -(f.comp (ρ h)) = mu • f → lam ≠ -mu → f m = 0) := by
  sorry

end OMA.S_mo_115880
