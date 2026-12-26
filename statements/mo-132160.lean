import Mathlib

/-!
# The decomposition theorem near a critical value of a Lefschetz pencil

Source: https://mathoverflow.net/questions/132160
Credit: @Kay0k1

Near a critical value s of rho the perverse sheaf in the middle degree of R rho_* IC lives on a
disc with one special point. Perverse sheaves on a disc, stratified by the center and the
punctured disc, are equivalent to quadruples (Psi, Phi, can, var) of finite dimensional vector
spaces (nearby cycles Psi, vanishing cycles Phi) with can : Psi -> Phi, var : Phi -> Psi, the local
monodromy on Psi being T = 1 + var o can (Beilinson, Galligo-Granger-Maisonobe; quoted). In this
description, for the local system L = (Psi, T) the intermediate extension IC(L) is the quadruple
(Psi, im(T - 1), T - 1, inclusion), and a skyscraper K^m at the center is (0, K^m, 0, 0). So
IC(L) + K^m is the quadruple icCan / icVar below, and isomorphism of quadruples is IsoQuad.

The decomposition theorem says that the relevant perverse sheaf is semisimple, i.e. of the form
IC(L) + skyscraper. Theorem main determines exactly when this holds and what the summands are:
1. a quadruple is isomorphic to IC(L) + K^m for some m iff Phi = im(can) + ker(var) (direct sum);
2. then m = dim ker(var): the skyscraper summand is ker(var);
3. for the Lefschetz node, Phi = K, can x = B(x, delta), var t = t delta, so that
   T x = x + B(x, delta) delta is the Picard-Lefschetz formula (B the intersection form on the
   nearby fiber cohomology with coefficients, delta the vanishing cycle):
   a. delta nonzero and B( -, delta) nonzero: the summand is IC(L) = j_* L, no skyscraper;
   b. delta = 0: the summand is the constant sheaf plus a skyscraper K at s;
   c. delta nonzero but B( -, delta) = 0: no such decomposition exists (the extension does not split);
   d. if B is nondegenerate (Poincare duality) the decomposition always exists, so case c never
      occurs and the summands are those of a or b.
-/

namespace OMA.S_mo_132160

variable {K Ψ Φ Ψ₂ Φ₂ : Type} [Field K] [AddCommGroup Ψ] [Module K Ψ] [AddCommGroup Φ]
  [Module K Φ] [AddCommGroup Ψ₂] [Module K Ψ₂] [AddCommGroup Φ₂] [Module K Φ₂]

/-- Isomorphism of quadruples (Psi, Phi, can, var). -/
def IsoQuad (c : Ψ →ₗ[K] Φ) (v : Φ →ₗ[K] Ψ) (c₂ : Ψ₂ →ₗ[K] Φ₂) (v₂ : Φ₂ →ₗ[K] Ψ₂) : Prop :=
  ∃ (e : Ψ ≃ₗ[K] Ψ₂) (f : Φ ≃ₗ[K] Φ₂), (∀ x, f (c x) = c₂ (e x)) ∧ (∀ y, e (v y) = v₂ (f y))

/-- can of IC(L) + K^m, where T - 1 = var o can. -/
def icCan (c : Ψ →ₗ[K] Φ) (v : Φ →ₗ[K] Ψ) (m : ℕ) :
    Ψ →ₗ[K] (LinearMap.range (v ∘ₗ c)) × (Fin m → K) :=
  LinearMap.prod (v ∘ₗ c).rangeRestrict 0

/-- var of IC(L) + K^m. -/
def icVar (c : Ψ →ₗ[K] Φ) (v : Φ →ₗ[K] Ψ) (m : ℕ) :
    (LinearMap.range (v ∘ₗ c)) × (Fin m → K) →ₗ[K] Ψ :=
  (LinearMap.range (v ∘ₗ c)).subtype ∘ₗ LinearMap.fst K _ _

theorem main :
    ∀ (K Ψ Φ : Type) [Field K] [AddCommGroup Ψ] [Module K Ψ] [AddCommGroup Φ] [Module K Φ]
      [FiniteDimensional K Φ] (c : Ψ →ₗ[K] Φ) (v : Φ →ₗ[K] Ψ),
      ((∃ m : ℕ, IsoQuad c v (icCan c v m) (icVar c v m)) ↔
          IsCompl (LinearMap.range c) (LinearMap.ker v)) ∧
      (∀ m : ℕ, IsoQuad c v (icCan c v m) (icVar c v m) →
          m = Module.finrank K (LinearMap.ker v)) ∧
      (∀ (H : Type) [AddCommGroup H] [Module K H] (B : LinearMap.BilinForm K H) (δ : H),
        let cL : H →ₗ[K] K := B.flip δ
        let vL : K →ₗ[K] H := LinearMap.toSpanSingleton K H δ
        (∀ x, x + vL (cL x) = x + B x δ • δ) ∧
        (δ ≠ 0 → (∃ x, B x δ ≠ 0) → IsoQuad cL vL (icCan cL vL 0) (icVar cL vL 0)) ∧
        (δ = 0 → IsoQuad cL vL (icCan cL vL 1) (icVar cL vL 1)) ∧
        (δ ≠ 0 → (∀ x, B x δ = 0) → ¬ ∃ m : ℕ, IsoQuad cL vL (icCan cL vL m) (icVar cL vL m)) ∧
        ((∀ y, (∀ x, B x y = 0) → y = 0) →
          ∃ m : ℕ, IsoQuad cL vL (icCan cL vL m) (icVar cL vL m))) := by
  sorry

end OMA.S_mo_132160
