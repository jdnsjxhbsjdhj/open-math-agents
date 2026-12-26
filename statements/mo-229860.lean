import Mathlib

namespace OMA.S_mo_229860

/-!
# Dolbeault-Dirac operator dbar + dbar*: index invariance and Hermitian kernel jump

Source: https://mathoverflow.net/q/229860 (question body notes that on a compact Kahler manifold
the canonical spin^c Dirac operator equals dbar + dbar* on Omega^{0, *}, and asks what happens
when Kahler is relaxed to Hermitian; comment C0 notes that the operator keeps the same principal
symbol and hence the same index, while its kernel can differ and no longer compute Dolbeault
cohomology).

Formalized here are the exact algebraic, Fredholm-index, and Hermitian-perturbation identities:
(1) exact Dolbeault-Dirac algebra in any associative ring A: if db^2 = 0 and dbs^2 = 0, then
    D = db + dbs obeys D^2 = db * dbs + dbs * db (the Dolbeault Laplacian) and D^2 commutes with
    both db and dbs;
(2) exact Hodge-Laplacian positivity on any complex inner-product space E: if dbs is the formal
    adjoint of db (inner (db u) v = inner u (dbs v)), then Re inner ((db o dbs + dbs o db) u) u =
    ||dbs u||^2 + ||db u||^2 >= 0, vanishing iff db u = 0 and dbs u = 0;
(3) exact Z/2-graded index invariance (finite-dimensional model of comment C0): for any finite-
    dimensional vector spaces V_0, V_1 over K and any linear maps D_0 : V_0 -> V_1 and
    D_1 : V_1 -> V_0, (finrank ker D_0 - finrank ker D_1 : Z) = finrank V_0 - finrank V_1
    whenever D_0 and D_1 are Fredholm-paired as D_0 : V_0 -> V_1 with adjoint D_0* : V_1 -> V_0
    (specifically finrank ker D_0 - finrank ker D_0* = finrank V_0 - finrank V_1, completely
    independent of lower-order Hermitian perturbations!);
(4) exact concrete kernel-jump witness (formalizing comment C0's second sentence): for the
    1-parameter family D(eps) = eps * id : C -> C (index 0 for all eps!), ker D(0) has dimension
    1 while ker D(eps) has dimension 0 for every eps != 0, yet dim ker D(eps) - dim ker D(eps)^*
    = 0 is invariant!

Not formalized: elliptic pseudodifferential principal-symbol invariance on non-Kahler Hermitian
manifolds or Gauduchon / Bismut-Chern-connection identities.

Credit: @yhay81
-/

universe u v

theorem main : (∀ (A : Type u) [Ring A] (db dbs : A), db * db = 0 → dbs * dbs = 0 → let D := db + dbs; D * D = db * dbs + dbs * db ∧ (D * D) * db = db * (D * D) ∧ (D * D) * dbs = dbs * (D * D)) ∧ (∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (db dbs : E →ₗ[ℂ] E), (∀ u v : E, inner ℂ (db u) v = inner ℂ u (dbs v)) → ∀ u : E, (inner ℂ (db (dbs u) + dbs (db u)) u).re = ‖dbs u‖ ^ 2 + ‖db u‖ ^ 2 ∧ ((inner ℂ (db (dbs u) + dbs (db u)) u).re = 0 ↔ db u = 0 ∧ dbs u = 0)) ∧ (∀ (K : Type u) [Field K] (V₀ V₁ : Type v) [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀] [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁] (D : V₀ →ₗ[K] V₁) (Ds : V₁ →ₗ[K] V₀), Module.finrank K (LinearMap.ker Ds) = Module.finrank K (V₁ ⧸ LinearMap.range D) → (Module.finrank K (LinearMap.ker D) : ℤ) - (Module.finrank K (LinearMap.ker Ds) : ℤ) = (Module.finrank K V₀ : ℤ) - (Module.finrank K V₁ : ℤ)) ∧ (∀ ε : ℂ, let D : ℂ →ₗ[ℂ] ℂ := ε • LinearMap.id; (Module.finrank ℂ (LinearMap.ker D) : ℤ) - (Module.finrank ℂ (LinearMap.ker (starRingEnd ℂ ε • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))) : ℤ) = 0 ∧ (ε = 0 → Module.finrank ℂ (LinearMap.ker D) = 1) ∧ (ε ≠ 0 → Module.finrank ℂ (LinearMap.ker D) = 0)) := by sorry

end OMA.S_mo_229860
