import Mathlib

namespace OMA.S_mo_452201

/- Sharp two-chart Cech calculation for the blowup of the affine plane at the origin. In the first frame of O(kE), overlap monomials x^a t^b extend on the first chart for b ≥ 0 and on the second for b ≤ a-k. Every finite Laurent sum splits exactly for k ≤ 1, the relative nef threshold for L-K. The chart model is explicit. No comparison to derived pushforwards or general F-regular pairs is formalized. -/
abbrev Laurent (K : Type) [Field K] := (ℕ × ℤ) →₀ K

def splits (K : Type) [Field K] (k : ℤ) : Prop :=
  ∀ f : Laurent K, ∃ u v : Laurent K, f = u + v ∧
    (∀ a b, b < 0 → u (a,b) = 0) ∧
    (∀ (a : ℕ) (b : ℤ), (a : ℤ) - k < b → v (a,b) = 0)

theorem main : ∀ (K : Type) [Field K] (k : ℤ), splits K k ↔ k ≤ 1 := by
  sorry

end OMA.S_mo_452201
