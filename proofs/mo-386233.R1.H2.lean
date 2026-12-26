import OMAReductions.R_mo_386233_R1
import Mathlib

open Matrix GeneralLinearGroup MatrixGroups Subgroup Nat in
theorem OMA.solution : OMA.R_mo_386233_R1.H2 := by
  intro F _ _
  have := Fintype.ofFinite F
  let K := (det : GL (Fin 2) F →* _).ker
  have h := K.card_mul_index
  rw [card_congr (⟨fun g => ⟨g.1, congrArg (·.1) g.2⟩, fun A => ⟨A, Units.ext A.2⟩,
      fun _ => by ext; rfl, fun _ => rfl⟩ : K ≃ SL(2, F)),
    ← (center SL(2, F)).card_mul_index,
    card_congr (SpecialLinearGroup.center_equiv_rootsOfUnity' 0).toEquiv,
    rootsOfUnity_eq_ker, IsCyclic.card_powMonoidHom_ker, card_units, Nat.gcd_comm,
    index_ker, MonoidHom.range_eq_top.2 det_surjective, card_top, card_GL_field] at h
  refine Nat.eq_div_of_mul_eq_right (by simp)
    (eq_of_mul_eq_mul_right card_pos (h.trans ?_))
  simp [card_units, sq, ← Nat.mul_sub_one]
  ring
