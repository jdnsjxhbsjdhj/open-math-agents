import Mathlib

/-!
Source: https://mathoverflow.net/questions/435353
Credit: @Kay0k1

Unpointed unknot and a positive curl, forgetting quantum grading. The
two-term merge complex A tensor A to A for A = Z[X]/X² retracts onto
the crossingless group A. Transporting multiplication via the displayed
projection and inclusion gives an associative nonunital DGA (products
involving degree one vanish, and the differential kills all products).
This supplies a strict special case, without general link invariance.
-/

namespace OMA.S_mo_435353

theorem main :
  let mul := fun a b : ℤ × ℤ => (a.1*b.1,a.1*b.2+a.2*b.1)
  let d := fun v : ℤ × ℤ × ℤ × ℤ => (v.1,v.2.1+v.2.2.1)
  let i := fun a : ℤ × ℤ => (0,a.1,-a.1,a.2)
  let p := fun v : ℤ × ℤ × ℤ × ℤ => (v.2.1,v.2.2.2)
  let h := fun a : ℤ × ℤ => (a.1,0,a.2,0)
  let m := fun v w => i (mul (p v) (p w))
  (∀ a, p (i a) = a ∧ d (i a) = 0 ∧ d (h a) = a) ∧
  (∀ v, i (p v) + h (d v) = v) ∧
  (∀ v w, d (m v w) = 0 ∧ p (m v w) = mul (p v) (p w)) ∧
  (∀ u v w, m (m u v) w = m u (m v w)) := by
  sorry

end OMA.S_mo_435353
