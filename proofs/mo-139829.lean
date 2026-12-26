import OMAStatements.S_mo_139829

/-!
Source: https://mathoverflow.net/questions/139829
Credit: @Kay0k1

Affine-local algebra of scheme-theoretic images: for a ring map f from A to B the image of Spec B in Spec A is Spec of A modulo ker f, and it is reduced whenever B is reduced; in particular nilpotents of the target do not pass to the image (Z/4 is non-reduced, yet the image of Spec Z/2 in it is reduced). So non-reducedness of the Hilbert scheme alone cannot force a non-reduced image; one needs nilpotents on the flag Hilbert scheme surviving the projection. Commutative algebra only; Hilbert schemes of space curves are not constructed and the specific question stays open here.
-/

theorem OMA.solution : type_of% @OMA.S_mo_139829.main := by
  have ha : ∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B),
      IsReduced B → IsReduced (A ⧸ RingHom.ker f) := by
    intro A B _ _ f hB
    exact isReduced_of_injective (RingHom.kerLift f) (RingHom.kerLift_injective f)
  refine ⟨ha, ?_, ?_⟩
  · intro h
    have h2 : (2 : ZMod 4) = 0 := h.eq_zero 2 ⟨2, by decide⟩
    revert h2
    decide
  · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact ha _ _ _ inferInstance
