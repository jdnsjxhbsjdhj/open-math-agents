import Mathlib

/-!
Source: https://mathoverflow.net/questions/139829
Credit: @Kay0k1

Affine-local algebra of scheme-theoretic images: for a ring map f from A to B the image of Spec B in Spec A is Spec of A modulo ker f, and it is reduced whenever B is reduced; in particular nilpotents of the target do not pass to the image (Z/4 is non-reduced, yet the image of Spec Z/2 in it is reduced). So non-reducedness of the Hilbert scheme alone cannot force a non-reduced image; one needs nilpotents on the flag Hilbert scheme surviving the projection. Commutative algebra only; Hilbert schemes of space curves are not constructed and the specific question stays open here.
-/

namespace OMA.S_mo_139829

theorem main :
  (∀ (A B : Type) [CommRing A] [CommRing B] (f : A →+* B),
      IsReduced B → IsReduced (A ⧸ RingHom.ker f)) ∧
    (¬ IsReduced (ZMod 4) ∧
      IsReduced (ZMod 4 ⧸ RingHom.ker (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)))) := by
  sorry

end OMA.S_mo_139829
