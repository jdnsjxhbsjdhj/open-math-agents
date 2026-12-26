import Mathlib

/-!
Source: https://mathoverflow.net/questions/71384
Credit: @Kay0k1

For C₂ with trivial Weyl action and both orbit groups ℤ, restriction by m permits a Mackey transfer exactly when m divides 2. The transfer is then unique. This is the coefficient-level obstruction, with no realization of non-ordinary theories.
-/

namespace OMA.S_mo_71384

theorem main :
  ∀ m : ℤ, (∃! t : ℤ →+ ℤ, ∀ b, m * t b = b + b) ↔ m ∣ 2 := by
  sorry

end OMA.S_mo_71384
