import OMAStatements.S_mo_508077

/-!
Source: https://mathoverflow.net/questions/508077
Credit: @Kay0k1

Support lemma for the Milnor commutator construction on a 4 + 3 dimensional chart. Two fiber rotations preserving the separate radii have commutator supported in the product of closed unit balls. This gives a chart homeomorphism for continuous rotation families packaged as homeomorphisms. Smoothness and a nonzero mapping class are not proved.
-/

open OMA.S_mo_508077

theorem OMA.solution : type_of% @OMA.S_mo_508077.main := by
  intro E F _ _ A B ha hb fa fb p h
  have nc : B (A p) ≠ A (B p) := by
    intro e
    apply h
    change B.symm (A.symm (B (A p))) = p
    rw [e, A.symm_apply_apply, B.symm_apply_apply]
  constructor
  · by_contra! h₁
    apply nc
    rw [fa p h₁, fa (B p) (by rwa [hb])]
  · by_contra! h₂
    apply nc
    rw [fb p h₂, fb (A p) (by rwa [ha])]
