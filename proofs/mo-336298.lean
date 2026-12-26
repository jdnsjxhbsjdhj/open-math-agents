import OMAStatements.S_mo_336298

/-!
Source: https://mathoverflow.net/questions/336298
Credit: @Kay0k1

Algebraic core of the asymptotic uniqueness used in the Devinatz-Hopkins-Smith nilpotence machinery (and the reason nilpotent thickenings are invisible to Frobenius, as in the crystalline setting): in a commutative ring of characteristic p, two elements that agree modulo a nilpotent have equal p^M-th powers for all large M. Scope: commutative-ring statement only; no spectra, formal-group stacks or crystals are formalized.
-/

theorem OMA.solution : type_of% @OMA.S_mo_336298.main := by
  intro R _ p hp _ x y hnil
  obtain ⟨k, hk⟩ := hnil
  refine ⟨k, fun M hM => ?_⟩
  have hlt : M < p ^ M := Nat.lt_pow_self hp.out.one_lt
  have hz : (x - y) ^ (p ^ M) = 0 := pow_eq_zero_of_le (by omega) hk
  rw [sub_pow_char_pow] at hz
  exact sub_eq_zero.mp hz
