import OMAStatements.S_mo_394473

/-!
Source: https://mathoverflow.net/questions/394473
Credit: @Kay0k1

Degree zero with compact supports. On spaces with open path components, compactly supported functions constant along paths (singular zero cocycles) are exactly compactly supported locally constant functions (Cech degree zero). Compact support means vanishing off some compact set. The reverse direction uses connectedness of the unit interval. No higher degrees or claims about the topology of a particular stable set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_394473.main := by
  intro X A _ _ ho f
  apply and_congr_right
  intro _
  constructor
  · intro h S
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    exact ⟨{y | Joined x y}, fun y hy => show f y ∈ S from (h x y hy) ▸ (show f x ∈ S from hx),
      ho x, Joined.refl x⟩
  · rintro h x y ⟨p⟩
    have g : IsLocallyConstant (f ∘ p) := fun S => (h S).preimage p.continuous
    simpa using g.apply_eq_of_preconnectedSpace 0 1
