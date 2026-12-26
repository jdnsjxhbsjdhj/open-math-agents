import OMAReductions.R_Erdos78_erdos_78_variants_li_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R3_H2_R1.H1 := by
  intro n k s hs
  let e := s.orderEmbOfFin rfl
  let lo : Fin k → Fin s.card := fun i => ⟨i.val, by omega⟩
  let hi : Fin k → Fin s.card := fun j => ⟨s.card - k + j.val, by omega⟩
  refine ⟨e ∘ lo, e ∘ hi, e.injective.comp ?_, e.injective.comp ?_, ?_, ?_, ?_⟩
  · intro i j h
    exact Fin.ext (congrArg (@Fin.val s.card) h)
  · intro i j h
    exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  · intro i
    exact s.orderEmbOfFin_mem rfl (lo i)
  · intro j
    exact s.orderEmbOfFin_mem rfl (hi j)
  · intro i j
    apply e.strictMono
    change i.val < s.card - k + j.val
    omega
