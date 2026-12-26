import OMAStatements.S_mo_500173

/-!
Source: https://mathoverflow.net/questions/500173
Credit: @Kay0k1

Component-level Picard calculation. In the monoid of module isomorphism classes, one-sided inverses on opposite sides determine a unique inverse and invertibles are closed under products. A unital interchange operation on units forces commutativity. No spectral braiding asserted.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_500173.main := by
  intro M _
  refine ⟨?_, ?_, ?_⟩
  · intro a b c hb hc
    have e : b = c := by rw [← one_mul c, ← hb, mul_assoc, hc, mul_one]
    exact ⟨e, e.symm ▸ hc⟩
  · intro a b c d h k s t
    constructor
    · rw [← mul_assoc, mul_assoc a, s, mul_one, h]
    · rw [← mul_assoc, mul_assoc d, k, mul_one, t]
  · intro f hr hl e a b
    have h := e a 1 1 b
    have k := e 1 a b 1
    simp only [one_mul, mul_one, hr, hl] at h k
    exact h.symm.trans k
