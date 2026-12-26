import OMAStatements.S_mo_433846

open OMA.S_mo_433846

theorem OMA.solution : type_of% @OMA.S_mo_433846.main := by
  intro G X H _ _ _ o r ro hr F coc norm
  have one : F 1 o = 1 := by simpa only [ro] using norm o
  let f : MulAction.stabilizer G o →* H :=
    { toFun := fun h => F h.val o
      map_one' := one
      map_mul' := by
        intro a b
        change F (a.val*b.val) o = F a.val o * F b.val o
        have hb : b.val • o = o := b.property
        rw [coc, hb] }
  refine ⟨f, ?_, ?_⟩
  · intro g x h he
    have hh : h.val • o = o := h.property
    have eq : r (g • x) * h.val = g * r x := by rw [he]; group
    have z := congrArg (fun k => F k o) eq
    rw [coc, coc, hh, hr, norm, norm, one_mul, mul_one] at z
    exact z
  · intro k hk
    ext h
    have hh : h.val • o = o := h.property
    exact hk h.val o h (by rw [hh, ro, inv_one, one_mul, mul_one])
