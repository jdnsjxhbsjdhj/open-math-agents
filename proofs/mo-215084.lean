import OMAStatements.S_mo_215084

open OMA.S_mo_215084

private def toySystem : SurgerySystem where
  Knot := Bool
  Manifold3 := Unit
  unknot := false
  Conc a b := a = b
  HomCob _ _ := True
  surg _ _ _ := ()
  conc_refl _ := rfl
  conc_symm h := h.symm
  conc_trans h1 h2 := h1.trans h2
  homcob_refl _ := trivial
  homcob_symm _ := trivial
  homcob_trans _ _ := trivial
  conc_imp_surg _ _ _ := trivial

theorem OMA.solution : type_of% @OMA.S_mo_215084.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro S K₁ K₂ h p q _
    exact S.conc_imp_surg h p q
  · intro S K₁ K₂ h n
    exact h n 1 (by decide)
  · intro S K₁ K₂ K₃ h12 h23 n
    exact S.homcob_trans (h12 n) (h23 n)
  · intro S P hnc hs
    exact ⟨P S.unknot, S.unknot, hs, hnc⟩
  · exact ⟨toySystem, true, false, fun _ _ _ => trivial, fun h => Bool.noConfusion h⟩
