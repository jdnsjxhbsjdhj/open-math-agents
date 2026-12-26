import Mathlib

/-!
Source: https://mathoverflow.net/questions/103440
Credit: @Kay0k1

Conditional surjectivity via the coset cover. Given positive mutually orthogonal lift classes indexed by cosets and an intersection pairing nonpositive on a hyperplane, the image is all of the ambient group. Existence of these classes and the index bound for the relevant cover are additional hypotheses, not established for general symplectic divisors.
-/

namespace OMA.S_mo_103440

theorem main :
  ∀ (H G : Type) [Group H] [Group G] (f : H →* G)
    (V : Type) [AddCommGroup V] [Module ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (L : V →ₗ[ℝ] ℝ),
    (∀ x, L x = 0 → B x x ≤ 0) →
    ∀ c : G → V, (∀ g, 0 < B (c g) (c g)) →
    (∀ g h, g⁻¹ * h ∉ f.range → B (c g) (c h) = 0) →
    Function.Surjective f := by
  sorry

end OMA.S_mo_103440
