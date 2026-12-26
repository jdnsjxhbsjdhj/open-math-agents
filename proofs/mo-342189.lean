import OMAStatements.S_mo_342189
import Mathlib

namespace OMA.P_mo_342189

open OMA.S_mo_342189 CategoryTheory CategoryTheory.Limits

end OMA.P_mo_342189

open OMA.P_mo_342189 OMA.S_mo_342189 CategoryTheory CategoryTheory.Limits
open scoped ZeroObject in
theorem OMA.solution : type_of% @OMA.S_mo_342189.main := by
  intro C _ _ _ X Y A _ x y z d α l lll
  refine ⟨?_, ?_, ⟨fun f => PEmpty.elim (f PUnit.unit)⟩, ?_, by norm_num,
    ⟨by unfold commBracket; noncomm_ring,
     by unfold commBracket; noncomm_ring,
     by unfold commBracket; noncomm_ring⟩,
    ⟨?_, by simp [List.singleton], ?_⟩⟩
  · intro hstrict
    haveI : IsIso (0 : X ⟶ (0 : C)) := hstrict X 0
    haveI : IsIso (0 : Y ⟶ (0 : C)) := hstrict Y 0
    refine ⟨⟨asIso (0 : X ⟶ (0 : C))⟩, ?_⟩
    constructor
    intro f g
    have hf : f ≫ (0 : Y ⟶ (0 : C)) = 0 := by simp
    have hg : g ≫ (0 : Y ⟶ (0 : C)) = 0 := by simp
    exact (cancel_mono (0 : Y ⟶ (0 : C))).mp (hf.trans hg.symm)
  · intro Z f
    exact ⟨⟨f, PEmpty.elim, fun z => PEmpty.elim (f z), fun e => PEmpty.elim e⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · refine ⟨2 * m ^ 2 - m, ?_⟩
        cases m with
        | zero => simp
        | succ m =>
          zify [show m + 1 ≤ 2 * (m + 1) ^ 2 from le_trans (Nat.le_self_pow (by norm_num) _) (Nat.le_mul_of_pos_left _ (by norm_num)),
                show (m + 1) + (m + 1) ≤ ((m + 1) + (m + 1)) ^ 2 from Nat.le_self_pow (by norm_num) _]
          ring
      · refine ⟨2 * m ^ 2 + m, ?_⟩
        cases m with
        | zero => simp
        | succ m =>
          zify [show 2 * (m + 1) + 1 ≤ (2 * (m + 1) + 1) ^ 2 from Nat.le_self_pow (by norm_num) _]
          ring
    · have hmod := Nat.div_add_mod d 3
      set q := d / 3; set r := d % 3
      have hr : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr with hr | hr | hr
      · rw [hr, add_zero] at hmod; rw [← hmod]
        refine ⟨9 * q ^ 3 - q, ?_⟩
        cases q with
        | zero => simp
        | succ q =>
          zify [show q + 1 ≤ 9 * (q + 1) ^ 3 from le_trans (Nat.le_self_pow (by norm_num) _) (Nat.le_mul_of_pos_left _ (by norm_num)),
                show 3 * (q + 1) ≤ (3 * (q + 1)) ^ 3 from Nat.le_self_pow (by norm_num) _]
          ring
      · rw [hr] at hmod; rw [← hmod]
        refine ⟨9 * q ^ 3 + 9 * q ^ 2 + 2 * q, ?_⟩
        cases q with
        | zero => simp
        | succ q =>
          zify [show 3 * (q + 1) + 1 ≤ (3 * (q + 1) + 1) ^ 3 from Nat.le_self_pow (by norm_num) _]
          ring
      · rw [hr] at hmod; rw [← hmod]
        refine ⟨9 * q ^ 3 + 18 * q ^ 2 + 11 * q + 2, ?_⟩
        cases q with
        | zero => simp
        | succ q =>
          zify [show 3 * (q + 1) + 2 ≤ (3 * (q + 1) + 2) ^ 3 from Nat.le_self_pow (by norm_num) _]
          ring
    · rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · refine ⟨4 * m ^ 4 - m ^ 2, ?_⟩
        cases m with
        | zero => simp
        | succ m =>
          zify [show (m + 1) ^ 2 ≤ 4 * (m + 1) ^ 4 from le_trans (Nat.pow_le_pow_right (Nat.succ_pos m) (by norm_num)) (Nat.le_mul_of_pos_left _ (by norm_num)),
                show ((m + 1) + (m + 1)) ^ 2 ≤ ((m + 1) + (m + 1)) ^ 4 from Nat.pow_le_pow_right (by omega) (by norm_num)]
          ring
      · refine ⟨4 * m ^ 4 + 8 * m ^ 3 + 5 * m ^ 2 + m, ?_⟩
        cases m with
        | zero => simp
        | succ m =>
          zify [show (2 * (m + 1) + 1) ^ 2 ≤ (2 * (m + 1) + 1) ^ 4 from Nat.pow_le_pow_right (by omega) (by norm_num)]
          ring
  · induction l with
    | nil => rfl
    | cons a t ih => simp [List.singleton, ih]
  · induction lll with
    | nil => rfl
    | cons ll t ih =>
      simp only [List.map_cons, List.flatten_cons, List.flatten_append, ih]
