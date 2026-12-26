import OMAStatements.S_mo_508088
import Mathlib

namespace OMA.P_mo_508088

open OMA.S_mo_508088

lemma b0 : bernQ 0 = 1 := by simp [bernQ]
lemma b1 : bernQ 1 = -1 / 2 := by rw [bernQ, Fin.sum_univ_one]; simp only [Fin.val_zero, b0]; norm_num [Nat.choose]
lemma b2 : bernQ 2 = 1 / 6 := by
  rw [bernQ, Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one, b0, b1]; norm_num [Nat.choose]
lemma b3 : bernQ 3 = 0 := by
  rw [bernQ, Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, b0, b1, b2]; norm_num [Nat.choose]
lemma b4 : bernQ 4 = -1 / 30 := by
  rw [bernQ, Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, b0, b1, b2, b3,
    show (3 : Fin 4).val = 3 from rfl]; norm_num [Nat.choose]
lemma b5 : bernQ 5 = 0 := by
  rw [bernQ, Fin.sum_univ_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, b0, b1, b2, b3, b4,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl]; norm_num [Nat.choose]
lemma b6 : bernQ 6 = 1 / 42 := by
  rw [bernQ, Fin.sum_univ_six]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, b0, b1, b2, b3, b4, b5,
    show (3 : Fin 6).val = 3 from rfl, show (4 : Fin 6).val = 4 from rfl,
    show (5 : Fin 6).val = 5 from rfl]; norm_num [Nat.choose]
lemma b7 : bernQ 7 = 0 := by
  rw [bernQ, Fin.sum_univ_seven]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, b0, b1, b2, b3, b4, b5, b6,
    show (3 : Fin 7).val = 3 from rfl, show (4 : Fin 7).val = 4 from rfl,
    show (5 : Fin 7).val = 5 from rfl, show (6 : Fin 7).val = 6 from rfl]; norm_num [Nat.choose]
lemma b8 : bernQ 8 = -1 / 30 := by
  rw [bernQ, Fin.sum_univ_eight]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, b0, b1, b2, b3, b4, b5, b6, b7,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]; norm_num [Nat.choose]
lemma b9 : bernQ 9 = 0 := by
  rw [bernQ, Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_eight]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, Nat.choose]
lemma b10 : bernQ 10 = 5 / 66 := by
  rw [bernQ, Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Fin.val_succ]
  rw [Fin.sum_univ_eight]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl]
  norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, Nat.choose]

end OMA.P_mo_508088

open OMA.P_mo_508088 OMA.S_mo_508088 in
theorem OMA.solution : type_of% @OMA.S_mo_508088.main := by
  intro n
  have hbp2 : bPOrder 2 = 28 := by unfold bPOrder; rw [b4]; norm_num
  have hbp3 : bPOrder 3 = 992 := by unfold bPOrder; rw [b6]; norm_num
  have hbp4 : bPOrder 4 = 8128 := by unfold bPOrder; rw [b8]; norm_num
  have hbp5 : bPOrder 5 = 261632 := by unfold bPOrder; rw [b10]; norm_num
  refine ⟨⟨rfl, fun h => by simp [piTOPPLOrder, h]⟩,
    fun h => by simp [piPLOOrder]; omega,
    rfl,
    ?_,
    ⟨hbp2, hbp3, hbp4, hbp5⟩,
    ⟨by norm_num, by norm_num, by norm_num,
      fun h => by have := h.eq_one_or_self_of_dvd 7 (by norm_num); norm_num at this⟩,
    by decide,
    by decide,
    by rw [hbp2]; rfl⟩
  unfold piTOPPLOrder piPLOOrder
  split_ifs <;> omega
