import OMAReductions.R_oeis_a023037_R1_H2_R1
import Mathlib

open OMA.S_oeis_a023037

private lemma b0 : bell 0 = 1 := by rw [bell]
private lemma b1 : bell 1 = 1 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0]
private lemma b2 : bell 2 = 2 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0, b1]
private lemma b3 : bell 3 = 5 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0, b1, b2]
private lemma b4 : bell 4 = 15 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0, b1, b2, b3]
private lemma b5 : bell 5 = 52 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0, b1, b2, b3, b4]
private lemma b6 : bell 6 = 203 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0, b1, b2, b3, b4, b5]
private lemma b7 : bell 7 = 877 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0, b1, b2, b3, b4, b5, b6]
private lemma b8 : bell 8 = 4140 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0, b1, b2, b3, b4, b5, b6, b7]
private lemma b9 : bell 9 = 21147 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0, b1, b2, b3, b4, b5, b6, b7, b8]
private lemma b10 : bell 10 = 115975 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9]
private lemma b11 : bell 11 = 678570 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]
private lemma b12 : bell 12 = 4213597 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11]
private lemma b13 : bell 13 = 27644437 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]
private lemma b14 : bell 14 = 190899322 := by
  rw [bell]; simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ]; norm_num [Nat.choose, b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]

theorem OMA.solution : OMA.R_oeis_a023037_R1_H2_R1.H1 := by
  intro p hp hle d hd1 hd2
  have hp2 : 2 ≤ p := hp.two_le
  interval_cases p
  · have ha2 : aSeq 2 = 3 := by unfold aSeq; norm_num [Finset.sum_range_succ]
    rw [ha2] at hd2
    interval_cases d
    · refine ⟨1, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
    · refine ⟨0, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
  · have ha3 : aSeq 3 = 13 := by unfold aSeq; norm_num [Finset.sum_range_succ]
    rw [ha3] at hd2
    interval_cases d
    · refine ⟨1, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
    · refine ⟨0, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
    · refine ⟨0, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
    · refine ⟨0, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
    · refine ⟨1, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
    · refine ⟨0, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
    · refine ⟨1, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
    · refine ⟨0, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
    · refine ⟨0, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
    · refine ⟨1, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
    · refine ⟨0, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
    · refine ⟨2, ?_⟩; rw [Nat.ModEq]; norm_num [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14]
