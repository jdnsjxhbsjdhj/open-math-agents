/-
Failure of base change for H^0 vs right-exactness of top cohomology H^1 and chi invariance

Source: https://mathoverflow.net/questions/256060
The question asks whether all cohomology theories (with respect to Zariski,
analytic, etale, fppf, or Nisnevich topologies) satisfy smooth proper base
change. A comment answers: definitely no for the first part.

We formalize the exact homological mechanism (Hartshorne III.12 / cohomology
and base change for a flat 2-term complex of finite free modules, modeling
Zariski/coherent cohomology of a flat family over A^1_K = Spec K[t]):
1. Euler characteristic invariance (rank-nullity): for ANY field K, finite-
   dimensional K-vector spaces V0, V1, and ANY K-linear map d : V0 ->ₗ[K] V1,
   (finrank K (ker d) : Z) - finrank K (V1 / range d) = finrank K V0 - finrank K V1.
2. Exact failure of base change for H^0 = ker (over R = Polynomial K):
   Let d : R ->ₗ[R] R be multiplication by X = t, and let pi : R ->ₐ[K] K be
   evaluation at t = 0 (making K an R-algebra, modeling the special fiber s = 0).
   - Over R: H^0 = ker d = ⊥ (so (ker d) ⊗[R] K is a subsingleton, finrank = 0).
   - After base change to K (s = 0): d_0 = d ⊗ id_K : K ->ₗ[K] K is the zero map,
     so H^0(d_0) = ker d_0 = ⊤ (finrank = 1).
   - Therefore (ker d) ⊗[R] K is NOT linearly equivalent to ker (d ⊗ id_K)
     (0 != 1): H^0 fails base change!
   - By contrast, the generic fiber d_gen : K(t) -> K(t) (multiplication by X
     in RatFunc K) has finrank (ker d_gen) = 0 and finrank (coker d_gen) = 0,
     while at s = 0 both jump to 1 (preserving chi = 0).
3. Top-degree base change (right exactness of coker):
   For the same map d = (·X) : R ->ₗ[R] R, H^1 = coker d = R / (X) satisfies
   (R / (X)) ⊗[R] K ≃ₗ[K] K ≃ₗ[K] (K / range d_0), so top-degree cohomology
   DOES commute with base change at s = 0!
4. Non-example of global sections jumping on P^1 (O(1) ⊕ O(-1) ⇝ O ⊕ O):
   for d : Nat, h^0 = d + 1, h^1 = d - 1 (for d >= 1) and for d = 0, h^0 = 2,
   h^1 = 0, preserving chi = h^0 - h^1 = 2 while h^0 and h^1 jump.

Not formalized: comparison with smooth proper base change for torsion etale sheaves.

Conventions: Explicit universe u; R = Polynomial K; K acts as R-module via
evaluation at 0 (Algebra.ofId / RingHom.toAlgebra).
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_256060

universe u

open scoped TensorProduct

/-- Multiplication by X on K[X] as a K[X]-linear map. -/
noncomputable def mulX (K : Type u) [Field K] :
    Polynomial K →ₗ[Polynomial K] Polynomial K :=
  LinearMap.lsmul (Polynomial K) (Polynomial K) Polynomial.X

/-- Special-fiber K[X]-module structure on K given by evaluation at X = 0. -/
noncomputable def eval0Alg (K : Type u) [Field K] : Algebra (Polynomial K) K :=
  (Polynomial.evalRingHom (0 : K)).toAlgebra

/-- Base change of mulX along a K[X]-algebra S (acting via s • x). -/
noncomputable def mulXBase (K : Type u) [Field K] (S : Type u) [CommRing S]
    [Algebra (Polynomial K) S] : S →ₗ[S] S :=
  LinearMap.lsmul S S (algebraMap (Polynomial K) S Polynomial.X)

theorem main : (∀ (K : Type u) [Field K] (V0 V1 : Type u) [AddCommGroup V0] [Module K V0] [FiniteDimensional K V0] [AddCommGroup V1] [Module K V1] [FiniteDimensional K V1] (d : V0 →ₗ[K] V1), (Module.finrank K (LinearMap.ker d) : ℤ) - (Module.finrank K (V1 ⧸ LinearMap.range d) : ℤ) = (Module.finrank K V0 : ℤ) - (Module.finrank K V1 : ℤ)) ∧ (∀ (K : Type u) [Field K], letI := eval0Alg K; LinearMap.ker (mulX K) = ⊥ ∧ Subsingleton (LinearMap.ker (mulX K) ⊗[Polynomial K] K) ∧ mulXBase K K = 0 ∧ LinearMap.ker (mulXBase K K) = ⊤ ∧ Module.finrank K (LinearMap.ker (mulXBase K K)) = 1 ∧ ¬ Nonempty ((LinearMap.ker (mulX K) ⊗[Polynomial K] K) ≃ₗ[K] LinearMap.ker (mulXBase K K)) ∧ Nonempty (((Polynomial K ⧸ LinearMap.range (mulX K)) ⊗[Polynomial K] K) ≃ₗ[K] (K ⧸ LinearMap.range (mulXBase K K))) ∧ (LinearMap.ker (mulXBase K (RatFunc K)) = ⊥ ∧ LinearMap.range (mulXBase K (RatFunc K)) = ⊤)) ∧ (∀ d : ℕ, 1 ≤ d → ((d + 1 : ℤ) - ((d - 1 : ℕ) : ℤ) = 2) ∧ ((2 : ℤ) - 0 = 2)) := by sorry

end OMA.S_mo_256060
