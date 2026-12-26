import Mathlib

namespace OMA.S_mo_352569

-- The normalized adjacency eigenvalue of any nonconstant real eigenfunction on the first factor survives paired generators. Thus the product spectral gap is bounded above by the factor gap. No uniform lower bound is proved.

noncomputable def walk {G I : Type} [Group G] [Fintype I] (s : I → G) (f : G → ℝ) (x : G) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * ∑ i, f (x * s i)

theorem main : ∀ {G H I : Type} [Group G] [Group H] [Fintype I] [Nonempty I]
    (s : I → G) (t : I → H) (f : G → ℝ) (r δ : ℝ),
    (∃ x y, f x ≠ f y) → (∀ x, walk s f x = r * f x) →
    (∀ (u : G × H → ℝ) (a : ℝ), (∃ x y, u x ≠ u y) →
      (∀ x, walk (fun i => (s i, t i)) u x = a * u x) → |a| ≤ 1 - δ) →
    δ ≤ 1 - |r| := by
  sorry

end OMA.S_mo_352569
