import Mathlib

/- Numerical obstruction to descending a contraction. For a crepant linear projection with a nonzero effective exceptional class, every pulled back supporting form vanishing on a negative ray also kills a class outside that ray. No geometric contraction is constructed. -/
namespace OMA.S_mo_392328

theorem main :
    ∀ (V W : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
      (π : V →ₗ[ℚ] W) (K H : W →ₗ[ℚ] ℚ) (C : Set V) (r e : V),
      e ∈ C → e ≠ 0 → π e = 0 → K (π r) < 0 → H (π r) = 0 →
      ∃ x ∈ C, H (π x) = H (π r) ∧ ¬ ∃ a : ℚ, 0 ≤ a ∧ x = a • r := by
  sorry

end OMA.S_mo_392328
