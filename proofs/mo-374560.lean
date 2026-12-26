import OMAStatements.S_mo_374560

/-!
Source: https://mathoverflow.net/questions/374560
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Reflection law as a uniqueness statement for the boundary half-space: a covector with the same tangential part and same symbol value (energy) as an incoming covector, and outgoing normal direction, must be the mirror reflection. This is the rule selecting the reflected bicharacteristic.
-/

theorem OMA.aux_374560 (a b c d : ℝ) (hb : b < 0) :
    (c = a ∧ c^2 + d^2 = a^2 + b^2 ∧ 0 < d) ↔ (c = a ∧ d = -b) := by
  constructor
  · rintro ⟨rfl, h, hd⟩
    refine ⟨rfl, ?_⟩
    have : (d - (-b)) * (d + (-b)) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h1 | h1 <;> nlinarith
  · rintro ⟨rfl, rfl⟩; exact ⟨rfl, by ring, by linarith⟩

theorem OMA.solution : type_of% @OMA.S_mo_374560.main := @OMA.aux_374560
