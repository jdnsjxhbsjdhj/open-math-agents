import Mathlib

/-!
# DVR Completion Properties and Valuative Integrality

Source: https://mathoverflow.net/questions/286023 (question body on formal
schemes over `Spf(R)` for a complete DVR `R` and algebraizability of proper
models).

For any discrete valuation ring `R` with maximal ideal `m = IsLocalRing.maximalIdeal R`
and fraction field `K = FractionRing R`:
1. The canonical map `AdicCompletion.of m R : R →ₗ[R] AdicCompletion m R` is
   injective (Krull intersection theorem: `R` is `m`-adically Hausdorff).
2. For every `k : ℕ`, the reduction map
   `AdicCompletion.eval m R k : AdicCompletion m R →ₗ[R] R ⧸ (m ^ k • ⊤)` is
   surjective (every infinitesimal thickening lifts to `R`).
3. Valuative integrality (properness core): every element `α ∈ K` satisfying
   a monic polynomial equation `P.eval α = 0` over `R` lies in the image of
   `algebraMap R K` (since a DVR is integrally closed).

What is not formalized: Grothendieck's formal existence theorem (GFGA) or
algebraizability of smooth proper formal schemes over `Spf(R)`.

Credit: @yhay81
-/

namespace OMA.S_mo_286023

theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R], let m := IsLocalRing.maximalIdeal R; Function.Injective (AdicCompletion.of m R) ∧ (∀ k : ℕ, Function.Surjective (AdicCompletion.eval m R k)) ∧ (∀ (α : FractionRing R) (P : Polynomial R), P.Monic → Polynomial.aeval α P = 0 → ∃ r : R, algebraMap R (FractionRing R) r = α) := by sorry

end OMA.S_mo_286023
