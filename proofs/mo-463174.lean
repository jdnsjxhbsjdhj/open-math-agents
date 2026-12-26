import OMAStatements.S_mo_463174

/-!
Source: https://mathoverflow.net/questions/463174
Credit: @Kay0k1

First two columns for a coinduced coefficient module in the proposed
second-stage group cohomology. With translation on the G argument and
arbitrary additive coefficients, invariants are exactly constant functions
and every inhomogeneous 1-cocycle has an explicit primitive. A commuting
action on a second coordinate is allowed via arbitrary function coefficients.
No identification of Morava coefficients or spectral sequence convergence.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_463174.main := by
  intro G _ _ A _
  constructor
  · intro f
    exact ⟨fun h => ⟨f 1,fun x => by simpa using h x 1⟩, by
      rintro ⟨a,h⟩ g x
      rw [h,h]⟩
  · intro c
    constructor
    · intro h
      refine ⟨fun x => c x 1, ?_, ?_, ?_⟩
      · have e := h 1 1 1
        simpa using e.symm
      · intro g x
        dsimp only
        rw [h, one_mul]
        abel
      · intro d hd x
        dsimp only
        rw [hd,one_mul]
        abel
    · rintro ⟨b,_,hb,_⟩ g k x
      rw [hb,hb,hb,mul_assoc]
      abel
