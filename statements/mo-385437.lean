import Mathlib

namespace OMA.S_mo_385437

/- In a common local trivialization retain only the original hyperplane coordinates multiplied by the kth power of the exceptional section and one extra section nonzero along E. The resulting projective coordinates identify exactly the exceptional locus and separate all other points assuming the original embedding. No smoothness or immersion assertion. -/

theorem main : ∀ (X I K : Type) [Field K] (s a : X → K) (h : X → I → K) (k : ℕ),
    0 < k → (∀ x, s x = 0 → a x ≠ 0) → (∀ x, ∃ i, h x i ≠ 0) →
    (∀ x y c, c ≠ 0 → (∀ i, h x i = c * h y i) → x = y) →
    ∀ x y, (∃ c : K, c ≠ 0 ∧ a x = c * a y ∧
      ∀ i, s x ^ k * h x i = c * (s y ^ k * h y i)) ↔
        x = y ∨ (s x = 0 ∧ s y = 0) := by sorry

end OMA.S_mo_385437
