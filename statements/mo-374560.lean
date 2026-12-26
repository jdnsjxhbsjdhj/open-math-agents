import Mathlib

/-!
Source: https://mathoverflow.net/questions/374560
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Reflection law as a uniqueness statement for the boundary half-space: a covector with the same tangential part and same symbol value (energy) as an incoming covector, and outgoing normal direction, must be the mirror reflection. This is the rule selecting the reflected bicharacteristic.
-/

namespace OMA.S_mo_374560

theorem main :
    ∀ (a b c d : ℝ) (hb : b < 0),
    (c = a ∧ c^2 + d^2 = a^2 + b^2 ∧ 0 < d) ↔ (c = a ∧ d = -b) := by
  sorry

end OMA.S_mo_374560
