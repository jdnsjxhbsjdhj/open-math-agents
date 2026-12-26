import OMAStatements.S_mo_438627
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_438627.main := by
  intro G R _ _ ρ
  dsimp only
  refine ⟨inferInstance, ?_, ?_⟩
  · intro g hg
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply] at hg
    have hv := congrArg Units.val hg
    exact hv
  · intro hfin
    have : Finite (Matrix.GeneralLinearGroup.det.comp ρ).range := hfin
    refine ⟨?_⟩
    rw [Subgroup.index_eq_card]
    have hcard : Nat.card (G ⧸ (Matrix.GeneralLinearGroup.det.comp ρ).ker) =
        Nat.card (Matrix.GeneralLinearGroup.det.comp ρ).range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange _).toEquiv
    rw [hcard]
    have hpos : 0 < Nat.card (Matrix.GeneralLinearGroup.det.comp ρ).range := Nat.card_pos
    exact hpos.ne'
