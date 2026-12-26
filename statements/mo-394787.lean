import Mathlib

/-!
# Lifting solutions to higher dimensions: when it is a theorem and when it fails

Source: https://mathoverflow.net/questions/394787
Credit: @Kay0k1

The post asks whether the word lifting, for a solution in few dimensions that is lifted to a theory in more dimensions, has a
precise mathematical meaning.  One precise meaning is this: there is a map (an ansatz) from the fields of the small theory to the
fields of the large theory, and a field solves the small equations if and only if its image solves the large equations.
The physical name is a consistent truncation.  This is a property that can be proved or refuted.

(1) Symmetric truncations are consistent (principle of symmetric criticality of Palais, for linear isometric actions on a Hilbert
    space).  Let `S` be an action functional that is invariant under a group `G`.  A `G`-invariant field that is stationary
    for `G`-invariant variations is stationary for all variations.
(2) This is not automatic.  For a linear action of the group `ℝ` on the plane that is not isometric it is false.
(3) Kaluza-Klein: `boxTot` is the Laplacian of the product of `ℝ^n` with a line (or a circle, for functions that are periodic in
    the last variable).  The field `u(x) cos(k θ)` solves the equation with mass squared `m` in the total space if and only if
    `u` solves the equation with mass squared `m + k²` on `ℝ^n`.
(4) For each nonlinearity `F` the constant mode `u(x)` solves the large equation if and only if `u` solves the small one.
(5) For the cubic equation and `k ≠ 0` the mode `u(x) cos(k θ)` does not give a consistent truncation: only `u = 0` lifts.
-/

namespace OMA.S_mo_394787

open InnerProductSpace

/-- The Laplacian of the product of `ℝ^n` with a line. -/
noncomputable def boxTot {n : ℕ} (U : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (θ : ℝ) : ℝ :=
  Laplacian.laplacian (fun y => U y θ) x + deriv (deriv (fun φ => U x φ)) θ

theorem main :
    -- (1)
    (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (G : Type) [Group G]
      (ρ : G →* (H ≃ₗᵢ[ℝ] H)) (S : H → ℝ), (∀ g x, S (ρ g x) = S x) →
      ∀ x, (∀ g, ρ g x = x) → DifferentiableAt ℝ S x →
        (∀ v, (∀ g, ρ g v = v) → fderiv ℝ S x v = 0) → fderiv ℝ S x = 0) ∧
    -- (2)
    (∃ (ρ : ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ)) (S : ℝ × ℝ → ℝ) (x : ℝ × ℝ),
      ρ 0 = ContinuousLinearMap.id ℝ (ℝ × ℝ) ∧ (∀ s t, ρ (s + t) = (ρ s).comp (ρ t)) ∧
      ContDiff ℝ ⊤ S ∧ (∀ t y, S (ρ t y) = S y) ∧ (∀ t, ρ t x = x) ∧
      (∀ v, (∀ t, ρ t v = v) → fderiv ℝ S x v = 0) ∧ fderiv ℝ S x ≠ 0) ∧
    -- (3)
    (∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 2 u → ∀ k m : ℝ,
      (∀ x θ, boxTot (fun y φ => u y * Real.cos (k * φ)) x θ = m * (u x * Real.cos (k * θ))) ↔
        ∀ x, Laplacian.laplacian u x = (m + k ^ 2) * u x) ∧
    -- (4)
    (∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (F : ℝ → ℝ),
      (∀ x θ, boxTot (fun y _ => u y) x θ = F (u x)) ↔ ∀ x, Laplacian.laplacian u x = F (u x)) ∧
    -- (5)
    (∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ 2 u → ∀ k : ℝ, k ≠ 0 →
      (∀ x θ, boxTot (fun y φ => u y * Real.cos (k * φ)) x θ = (u x * Real.cos (k * θ)) ^ 3) → ∀ x, u x = 0) := by
  sorry

end OMA.S_mo_394787
