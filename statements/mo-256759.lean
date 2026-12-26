import Mathlib

/-!
# The nonlinear term of the Navier-Stokes equation as a map on L⁴, its Lipschitz bounds, and its truncation

Source: https://mathoverflow.net/questions/256759
Credit: @Kay0k1

The post asks how to define the nonlinear part F(u) = P_H (u · ∇) u of the drift for fields u that are not smooth, such that it is
Lipschitz from H_γ to H_α with γ - α < 1.  The answer in main: define F(u) as the functional

  ⟨F(u), w⟩ = - ∫ ⟨u, (u · ∇) w⟩ dx

on divergence free fields w with gradient in L².  This needs only u in L⁴.  F is Lipschitz on bounded sets of L⁴, it is not
globally Lipschitz for any choice of norms, and its truncation at any radius is globally Lipschitz.

* IsTest Λ u says that u is in the space 𝒱 of the post: smooth, with compact support in Λ, and divergence free.
* (u · ∇) w at x is the derivative of w at x in the direction u x.
-/

namespace OMA.S_mo_256759

open MeasureTheory

/-- The space ℝᵈ. -/
abbrev E (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The divergence. -/
noncomputable def div {d : ℕ} (u : E d → E d) (x : E d) : ℝ := ∑ i, (fderiv ℝ u x (EuclideanSpace.single i 1)) i

/-- Smooth divergence free fields with compact support in Λ. -/
def IsTest {d : ℕ} (Λ : Set (E d)) (u : E d → E d) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧ HasCompactSupport u ∧ tsupport u ⊆ Λ ∧ ∀ x, div u x = 0

/-- The functional F(u), evaluated at w. -/
noncomputable def F {d : ℕ} (u w : E d → E d) : ℝ := -∫ x, inner ℝ (u x) (fderiv ℝ w x (u x))

/-- The norm of L⁴. -/
noncomputable def norm4 {d : ℕ} (u : E d → E d) : ℝ := (eLpNorm u 4 volume).toReal

/-- The norm of the gradient in L². -/
noncomputable def gradNorm {d : ℕ} (w : E d → E d) : ℝ := (eLpNorm (fderiv ℝ w) 2 volume).toReal

/-- The radial truncation of u to the ball of radius R in L⁴. -/
noncomputable def cut {d : ℕ} (R : ℝ) (u : E d → E d) : E d → E d :=
  (if norm4 u ≤ R then 1 else R / norm4 u) • u

theorem main :
    ∀ (d : ℕ) (Λ : Set (E d)),
      -- on 𝒱 the functional F(u) is given by (u · ∇) u, and it does no work on u
      (∀ u w, IsTest Λ u → IsTest Λ w →
        ∫ x, inner ℝ (fderiv ℝ u x (u x)) (w x) = F u w ∧ F u u = 0) ∧
      -- F is defined on L⁴ and is Lipschitz on bounded sets, with values in the dual of the gradient norm
      (∀ u v w : E d → E d, MemLp u 4 volume → MemLp v 4 volume → MemLp (fderiv ℝ w) 2 volume →
        Integrable (fun x => inner ℝ (u x) (fderiv ℝ w x (u x))) volume ∧
          |F u w - F v w| ≤ (norm4 u + norm4 v) * norm4 (u - v) * gradNorm w) ∧
      -- F is not globally Lipschitz for any norm N on the fields u and any norm M on the fields w, unless F = 0 on 𝒱
      (∀ N M : (E d → E d) → ℝ, (∀ (c : ℝ) u, N (c • u) = |c| * N u) →
        (∀ u v w, IsTest Λ u → IsTest Λ v → IsTest Λ w → |F u w - F v w| ≤ N (u - v) * M w) →
          ∀ u w, IsTest Λ u → IsTest Λ w → F u w = 0) ∧
      -- the truncated map agrees with F on the ball of radius R and is globally Lipschitz
      (∀ R : ℝ, 0 < R → ∀ u v w : E d → E d, MemLp u 4 volume → MemLp v 4 volume → MemLp (fderiv ℝ w) 2 volume →
        (norm4 u ≤ R → F (cut R u) w = F u w) ∧
          |F (cut R u) w - F (cut R v) w| ≤ 4 * R * norm4 (u - v) * gradNorm w) := by
  sorry

end OMA.S_mo_256759
