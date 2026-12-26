import Mathlib

/-!
Source: https://mathoverflow.net/questions/248852
Credit: @Kay0k1

Zeroth Postnikov invariant only. On the fixed additive group of integers underlying π₀ MU, classify all biadditive unital multiplications including variable unit. Both signs yield the ordinary ring up to additive change of coordinates. Higher coherences remain unresolved.
-/

namespace OMA.S_mo_248852

theorem main :
  ∀ (m : ℤ → ℤ → ℤ) (e : ℤ),
    (∀ a b c, m (a+b) c = m a c + m b c) →
    (∀ a b c, m a (b+c) = m a b + m a c) → (∀ a, m e a = a) →
    (e = 1 ∨ e = -1) ∧ (∀ a b, m a b = e*a*b) ∧
    Function.Bijective (fun a : ℤ => e*a) ∧ (∀ a b, e*m a b = (e*a)*(e*b)) := by
  sorry

end OMA.S_mo_248852
