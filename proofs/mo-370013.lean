import OMAStatements.S_mo_370013

/-!
Source: https://mathoverflow.net/questions/370013
Credit: @Kay0k1

Characteristic-two cup-i squares on an ungraded cochain model. The cup-i boundary identity makes the square of a cycle closed and gives an explicit boundary for changing representatives. This is the cochain descent step only, without an infinity-operad comparison.
-/

-- Shorter proof by KoaOkano.
theorem OMA.solution : type_of% @OMA.S_mo_370013.main := by
  intro C _ two d s t hd hs ht x hx
  constructor
  · simp [hs,hx,two]
  · intro a
    refine ⟨s x a + s a x + s a (d a) + t a a,?_⟩
    simp only [map_add,AddMonoidHom.add_apply,hs,ht,hd,hx,map_zero,
      AddMonoidHom.zero_apply,add_zero,zero_add]
    let z := t x a + t a x + t a (d a) + t (d a) a
    symm
    apply sub_eq_zero.mp
    exact Eq.trans (by unfold z; abel : _ = z + z) (two z)
