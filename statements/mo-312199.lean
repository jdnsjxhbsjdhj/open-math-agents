import Mathlib

namespace OMA.S_mo_312199

/-!
# Almost product (J^2 = id) vs almost dual-number (J^2 = 0) structures on vector bundles

Source: https://mathoverflow.net/q/312199 (question body contrasts almost product structures
J in End(TM) with J^2 = id and almost dual-number structures J in End(TM) with J^2 = 0, and
asks about holomorphic almost dual-number structures on complex manifolds).

Formalized here are the exact linear-algebraic and ring-theoretic structure theorems:
(1) almost product decomposition (char K != 2): if J : V ->_K V satisfies J o J = id, then
    P_+ = (id + J)/2 and P_- = (id - J)/2 are complementary idempotent projectors
    (P_+^2 = P_+, P_-^2 = P_-, P_+ o P_- = P_- o P_+ = 0, P_+ + P_- = id, P_+ - P_- = J),
    splitting V into +1 and -1 eigenspaces;
(2) almost dual-number structure J o J = 0: range J <= ker J, hence in finite dimensions
    2 * finrank (range J) <= finrank V (with even dimension finrank V = 2 * finrank (ker J) in
    the regular case range J = ker J!); moreover the affine family a * id + b * J multiplies
    exactly like dual numbers R[eps]/(eps^2), and exp(t * J) = id + t * J is a 1-parameter
    additive group of automorphisms (id + t*J) o (id + s*J) = id + (t + s)*J with inverse
    id - t*J;
(3) mutual exclusion and concrete 2x2 realizations: over any field of characteristic != 2 on a
    nontrivial space, no J satisfies both J^2 = id and J^2 = 0; while ![![1, 0], ![0, -1]]
    realizes J^2 = id (J != +-id) and ![![0, 1], ![0, 0]] realizes J^2 = 0 (J != 0).

Not formalized: integrability (Nijenhuis tensor vanishing) of holomorphic almost dual-number
structures on complex 4n-manifolds or references in mathematical physics.

Credit: @yhay81
-/

universe u v

def prodJ : Matrix (Fin 2) (Fin 2) ℚ := ![![1, 0], ![0, -1]]
def dualJ : Matrix (Fin 2) (Fin 2) ℚ := ![![0, 1], ![0, 0]]

theorem main : (∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] (J : V →ₗ[K] V), (2 : K) ≠ 0 → J.comp J = LinearMap.id → let Pp : V →ₗ[K] V := ((2 : K)⁻¹) • (LinearMap.id + J); let Pm : V →ₗ[K] V := ((2 : K)⁻¹) • (LinearMap.id - J); Pp.comp Pp = Pp ∧ Pm.comp Pm = Pm ∧ Pp.comp Pm = 0 ∧ Pm.comp Pp = 0 ∧ Pp + Pm = LinearMap.id ∧ Pp - Pm = J) ∧ (∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V] (J : V →ₗ[K] V), J.comp J = 0 → LinearMap.range J ≤ LinearMap.ker J ∧ 2 * Module.finrank K (LinearMap.range J) ≤ Module.finrank K V ∧ (LinearMap.range J = LinearMap.ker J → Module.finrank K V = 2 * Module.finrank K (LinearMap.ker J))) ∧ (∀ (K : Type u) [CommRing K] (V : Type v) [AddCommGroup V] [Module K V] (J : V →ₗ[K] V) (a b c d : K), J.comp J = 0 → (a • LinearMap.id + b • J).comp (c • LinearMap.id + d • J) = (a * c) • LinearMap.id + (a * d + b * c) • J ∧ (LinearMap.id + a • J).comp (LinearMap.id + (-a) • J) = LinearMap.id) ∧ (∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] [Nontrivial V] (J : V →ₗ[K] V), ¬(J.comp J = LinearMap.id ∧ J.comp J = 0)) ∧ (prodJ * prodJ = 1 ∧ prodJ ≠ 1 ∧ prodJ ≠ -1 ∧ dualJ * dualJ = 0 ∧ dualJ ≠ 0) := by sorry

end OMA.S_mo_312199
