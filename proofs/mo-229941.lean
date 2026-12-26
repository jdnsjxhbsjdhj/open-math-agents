import OMAStatements.S_mo_229941

/-!
Source: https://mathoverflow.net/questions/229941
Credit: @Kay0k1

For trivial coefficients, continuous left-invariant homogeneous one-cocycles correspond uniquely to continuous additive characters of a topological group. This compares the two bar descriptions in degree one only, without a model structure.
-/

open OMA.S_mo_229941

theorem OMA.solution : type_of% @OMA.S_mo_229941.main := by
  intro G A _ _ _ _ _ _ F
  constructor
  · rintro ⟨hc,hi,hd⟩
    refine ⟨fun y => F (1,y), ⟨hc.comp (continuous_const.prodMk continuous_id), ?_, ?_⟩, ?_⟩
    · intro x y
      have h := hi x 1 y
      rw [mul_one] at h
      change F (1,x*y) = F (1,x) + F (1,y)
      rw [← hd 1 x (x*y), h]
    · intro x y
      simpa using (hi x⁻¹ x y).symm
    · intro f hf
      funext y
      simpa using (hf.2.2 1 y).symm
  · rintro ⟨f,⟨hc,hm,hf⟩,_⟩
    have e : F = fun p => f (p.1⁻¹*p.2) := funext fun p => hf _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [e]
      exact hc.comp (continuous_fst.inv.mul continuous_snd)
    · intro g x y
      rw [hf,hf,mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    · intro x y z
      rw [hf,hf,hf,← hm,mul_assoc,mul_inv_cancel_left]
