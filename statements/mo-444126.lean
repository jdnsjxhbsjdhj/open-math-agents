import Mathlib

/-!
# Function-theoretic models of quotients forget the stabilisers

Source: https://mathoverflow.net/questions/444126

The question asks whether stacks and stratified models of singular quotients are equivalent. Stratifolds and
the reduced spaces of singular reduction describe a quotient by its underlying space together with an algebra
of functions. The theorem shows that for the orthogonal group acting on any nonzero real inner product space V
this data does not depend on V: the orbits are the spheres and the smooth invariant functions are exactly
g(norm v) for g a smooth even function on the line. The stabiliser of the origin is the whole orthogonal group,
which differs between dimensions (finite on the line, infinite on the plane), and the quotient stacks remember
it.
-/

namespace OMA.S_mo_444126

open scoped ContDiff

theorem main :
    (∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V],
      -- the orbit space is the half line, through the norm
      (∀ v w : V, (∃ e : V ≃ₗᵢ[ℝ] V, e v = w) ↔ ‖v‖ = ‖w‖) ∧
      (∀ r : ℝ, 0 ≤ r → ∃ v : V, ‖v‖ = r) ∧
      -- smooth invariant functions are smooth even functions of the norm
      (∀ F : V → ℝ, (ContDiff ℝ ∞ F ∧ ∀ (e : V ≃ₗᵢ[ℝ] V) (v : V), F (e v) = F v) ↔
        ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, g (-t) = g t) ∧ ∀ v, F v = g ‖v‖) ∧
      -- and the even function is determined by F
      (∀ g h : ℝ → ℝ, (∀ t, g (-t) = g t) → (∀ t, h (-t) = h t) →
        (∀ v : V, g ‖v‖ = h ‖v‖) → g = h)) ∧
    -- the stabilisers of the origin differ
    Finite (ℝ ≃ₗᵢ[ℝ] ℝ) ∧ Infinite (ℂ ≃ₗᵢ[ℝ] ℂ) := by
  sorry

end OMA.S_mo_444126
