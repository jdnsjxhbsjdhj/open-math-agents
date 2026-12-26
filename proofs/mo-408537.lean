import OMAStatements.S_mo_408537
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_408537

variable {G M : Type} [Monoid G] [AddCommGroup M] [DistribMulAction G M]

lemma face_lt (n : ℕ) (i : Fin (n + 2)) (hi : i.val < n + 1) (g : Fin (n + 2) → G) (m : M) :
    barFace n i (Finsupp.single g m) = Finsupp.single (mulAdj ⟨i.val, hi⟩ g) m := by
  simp [barFace, hi]

lemma face_last (n : ℕ) (i : Fin (n + 2)) (hi : ¬ i.val < n + 1) (g : Fin (n + 2) → G) (m : M) :
    barFace n i (Finsupp.single g m)
      = Finsupp.single (fun k => g k.castSucc) (g (Fin.last (n + 1)) • m) := by
  simp [barFace, hi]

lemma extra_single (n : ℕ) (g : Fin (n + 1) → G) (m : M) :
    barExtra n (Finsupp.single g m) = Finsupp.single (Fin.cons (1 : G) g : Fin (n + 2) → G) m := by
  simp [barExtra]

lemma act_single (n : ℕ) (h : G) (g : Fin (n + 1) → G) (m : M) :
    barAct h (Finsupp.single g m) = Finsupp.single (Function.update g 0 (h * g 0)) m := by
  simp [barAct]

lemma aug_single (g : Fin 1 → G) (m : M) :
    barAug (Finsupp.single g m) = g 0 • m := by
  simp [barAug]

lemma sec_apply (m : M) :
    barSec (G := G) m = Finsupp.single (fun _ => (1 : G)) m := rfl

lemma diff_apply (n : ℕ) (x : barObj G M (n + 1)) :
    barDiff n x = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ i.val) • barFace n i x := by
  simp [barDiff, AddMonoidHom.finset_sum_apply]

lemma face_extra_zero (n : ℕ) (x : barObj G M n) : barFace n 0 (barExtra n x) = x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | single g m =>
    rw [extra_single, face_lt n 0 (by simp)]
    congr 1
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [mulAdj]
    · simp [mulAdj]

lemma face_extra_succ (n : ℕ) (i : Fin (n + 2)) (x : barObj G M (n + 1)) :
    barFace (n + 1) i.succ (barExtra (n + 1) x) = barExtra n (barFace n i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g m =>
    rw [extra_single]
    by_cases hi : i.val < n + 1
    · rw [face_lt (n + 1) i.succ (by simpa using hi), face_lt n i hi, extra_single]
      congr 1
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [mulAdj]
      · simp [mulAdj, ← Fin.succ_castSucc]
    · rw [face_last (n + 1) i.succ (by simpa using hi), face_last n i hi, extra_single]
      congr 1
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp
      · simp [← Fin.succ_castSucc]

lemma face_act (n : ℕ) (i : Fin (n + 2)) (h : G) (x : barObj G M (n + 1)) :
    barFace n i (barAct h x) = barAct h (barFace n i x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single g m =>
    rw [act_single]
    by_cases hi : i.val < n + 1
    · rw [face_lt n i hi, face_lt n i hi, act_single]
      congr 1
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · by_cases h0 : 0 < i.val
        · simp [mulAdj, h0]
        · have h1 : i.val = 0 := by omega
          simp [mulAdj, h1, mul_assoc]
      · have h2 : (j.succ.castSucc : Fin (n + 2)) ≠ 0 := by simp [Fin.ext_iff]
        simp [mulAdj, Function.update_of_ne h2]
    · rw [face_last n i hi, face_last n i hi, act_single]
      have h3 : Fin.last (n + 1) ≠ 0 := by simp [Fin.ext_iff]
      rw [Function.update_of_ne h3]
      congr 1
      funext k
      refine Fin.cases ?_ (fun j => ?_) k
      · simp
      · have h2 : (j.succ.castSucc : Fin (n + 2)) ≠ 0 := by simp [Fin.ext_iff]
        simp [Function.update_of_ne h2]

end OMA_Helpers

open OMA.S_mo_408537 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_408537.main := by
  intro G M _ _ _
  refine ⟨fun m => ?_, fun x => ?_, fun x => ?_, fun n x => ?_, fun h x => ?_, fun n h x => ?_⟩
  · rw [sec_apply, aug_single, one_smul]
  · induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | single g m =>
      rw [diff_apply, Fin.sum_univ_two, face_lt 0 0 (by simp), face_last 0 1 (by simp)]
      simp [aug_single, mulAdj, mul_smul]
  · rw [diff_apply, Fin.sum_univ_two, face_extra_zero]
    have key : barFace 0 1 (barExtra 0 x) = barSec (barAug x) := by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single g m =>
        rw [extra_single, face_last 0 1 (by simp), aug_single, sec_apply]
        congr 1
        funext k
        fin_cases k
        rfl
    rw [key]
    simp
  · rw [diff_apply, Fin.sum_univ_succ, face_extra_zero, diff_apply, map_sum]
    simp only [face_extra_succ, map_zsmul, Fin.val_succ, pow_succ]
    simp
  · induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
    | single g m =>
      rw [act_single, aug_single, aug_single]
      simp [mul_smul]
  · rw [diff_apply, diff_apply, map_sum]
    simp only [face_act, map_zsmul]
