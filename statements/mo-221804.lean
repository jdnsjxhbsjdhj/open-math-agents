import Mathlib

namespace OMA.S_mo_221804

-- For the projective line, with degree m+k-p, compute the Laurent Cech obstruction to splitting a cocycle into the two chart sections. The bundle identification and comparison with sheaf cohomology are external. No higher rank claim.

theorem main : ∀ (m k p : ℕ) (c : ℤ → ℂ), (Function.support c).Finite →
    let d := (m : ℤ) + k - p
    (∃ a b : ℤ → ℂ, (Function.support a).Finite ∧ (Function.support b).Finite ∧
      (∀ i, i < 0 → a i = 0) ∧ (∀ i, d < i → b i = 0) ∧ c = a + b) ↔
    ∀ i, d < i → i < 0 → c i = 0 := by
  sorry

end OMA.S_mo_221804
