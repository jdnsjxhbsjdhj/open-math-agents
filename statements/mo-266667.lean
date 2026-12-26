import Mathlib

/-!
Source: https://mathoverflow.net/questions/266667
Credit: @Kay0k1

Worked example over any field with 2 invertible: the nodal cubic y^2 = x^2 (x+1) is singular only at the origin, and one blow up of that point gives in both charts the exceptional line with multiplicity two times a strict transform that is smooth along the exceptional line and crosses it transversally in exactly two distinct points. So the reduced preimage has two components with simple normal crossings. This is one explicit plane curve in coordinates; the general normal crossings case, higher dimension and irreducibility of the cubic are not proved.
-/

namespace OMA.S_mo_266667

theorem main :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 →
    (∀ x y : K, y ^ 2 - x ^ 2 * (x + 1) = 0 → 2 * y = 0 → 3 * x ^ 2 + 2 * x = 0 → x = 0 ∧ y = 0) ∧
    (∀ x t : K, (x * t) ^ 2 - x ^ 2 * (x + 1) = x ^ 2 * (t ^ 2 - x - 1)) ∧
    (∀ s y : K, y ^ 2 - (s * y) ^ 2 * (s * y + 1) = y ^ 2 * (1 - s ^ 2 - s ^ 3 * y)) ∧
    (∀ t : K, t ^ 2 - 0 - 1 = 0 ↔ t = 1 ∨ t = -1) ∧
    ((1 : K) ≠ -1) ∧
    (∀ t : K, t ^ 2 - 0 - 1 = 0 → 2 * t ≠ 0) ∧
    (∀ s y : K, 1 - s ^ 2 - s ^ 3 * y = 0 → s ^ 3 ≠ 0) := by
  sorry

end OMA.S_mo_266667
