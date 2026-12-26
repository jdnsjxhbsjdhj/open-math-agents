import Mathlib

/-!
Source: https://mathoverflow.net/questions/396881
Credit: @Kay0k1

Normalized integral cochains of the ordered interval. The Alexander–Whitney
product has a two-sided unit, obeys Leibniz and admits an explicit bilinear
homotopy from multiplication to graded opposite multiplication in total
degree one. The final witness detects failure of strict commutativity.
Only the first coherence is treated, without a spectrum construction.
-/

namespace OMA.S_mo_396881

theorem main :
  let d := fun a : ℤ × ℤ => a.2 - a.1
  let cup := fun a b : ℤ × ℤ => (a.1*b.1,a.2*b.2)
  let l := fun (a : ℤ × ℤ) (x : ℤ) => a.1*x
  let r := fun (x : ℤ) (a : ℤ × ℤ) => x*a.2
  ∃ H : ℤ → ℤ → ℤ,
    (∀ a, cup (1,1) a = a ∧ cup a (1,1) = a) ∧
    (∀ a b, d (cup a b) = r (d a) b + l a (d b)) ∧
    (∀ x y z, H (x+y) z = H x z + H y z ∧ H x (y+z) = H x y + H x z) ∧
    (∀ a x, l a x - r x a = H (d a) x ∧ r x a - l a x = -H x (d a)) ∧
    ∃ a x, l a x ≠ r x a := by
  sorry

end OMA.S_mo_396881
