import Mathlib

/-!
Source: https://mathoverflow.net/questions/312013
Credit: @Kay0k1

Signed trajectory complex on finite intersection generators. A sign-reversing pairing of broken trajectories forces the signed counting matrix to square to zero over the integers. The pairing is the compactified boundary input. No construction of gradient flow or compactification.
-/

namespace OMA.S_mo_312013

theorem main :
  ∀ (X T : Type) [Fintype X] [Fintype T] (w : X → X → T → ℤ),
    (∀ x z, ∃ e : Equiv.Perm (X × T × T), ∀ p : X × T × T,
      w x (e p).1 (e p).2.1 * w (e p).1 z (e p).2.2 =
        -(w x p.1 p.2.1 * w p.1 z p.2.2)) →
    let D : Matrix X X ℤ := Matrix.of fun x y => ∑ t, w x y t
    D * D = 0 := by
  sorry

end OMA.S_mo_312013
