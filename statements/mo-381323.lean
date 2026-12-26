import Mathlib

/- Smooth dual cells, local model in one top simplex. The dual cell of a face consists of the barycentric points whose coordinates agree on the face and are maximal there. It is a convex flat cell, meets the face only in its barycentre, reverses inclusions, and its tangent directions are complementary to those of the face. Scope: one simplex with its affine structure; smoothing the corners where neighbouring top simplices of a manifold meet is not addressed. -/
namespace OMA.S_mo_381323

def dualCell (n : ℕ) (s : Finset (Fin (n + 1))) : Set (Fin (n + 1) → ℝ) :=
  {l | l ∈ stdSimplex ℝ (Fin (n + 1)) ∧ ∀ i ∈ s, ∀ k, l k ≤ l i}

noncomputable def bary (n : ℕ) (s : Finset (Fin (n + 1))) : Fin (n + 1) → ℝ :=
  fun k => if k ∈ s then (s.card : ℝ)⁻¹ else 0

theorem main : ∀ (n : ℕ) (s : Finset (Fin (n + 1))), s.Nonempty →
    Convex ℝ (dualCell n s) ∧
    dualCell n s ∩ {l | ∀ k, k ∉ s → l k = 0} = {bary n s} ∧
    (∀ t, s ⊆ t → dualCell n t ⊆ dualCell n s) ∧
    (∀ v : Fin (n + 1) → ℝ, ∑ k, v k = 0 →
      ∃! a : Fin (n + 1) → ℝ, (∀ k, k ∉ s → a k = 0) ∧ ∑ k, a k = 0 ∧
        ∀ i ∈ s, ∀ j ∈ s, v i - a i = v j - a j) ∧
    (∀ l ∈ stdSimplex ℝ (Fin (n + 1)), ∃ i, l ∈ dualCell n {i}) := by
  sorry

end OMA.S_mo_381323
