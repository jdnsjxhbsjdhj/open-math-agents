import OMAReductions.R_oeis_a389790_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a389790.R1.H2.R1.H2.R1.H2.R1 at n = 1300 (cases in [1151, 1300]). -/

namespace OMA.R_oeis_a389790_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a389790

private theorem exists_1151 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1151 = p + p' + q + q' := by
  refine ⟨43, 1103, 47, 1109, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1104 ∨ s = 1105 ∨ s = 1106 ∨ s = 1107 ∨ s = 1108 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1152 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1152 = p + p' + q + q' := by
  refine ⟨59, 1091, 61, 1093, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1092 := by omega
    subst hs
    norm_num
private theorem exists_1153 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1153 = p + p' + q + q' := by
  refine ⟨61, 1087, 67, 1091, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1088 ∨ s = 1089 ∨ s = 1090 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1154 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1154 = p + p' + q + q' := by
  refine ⟨31, 1117, 37, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1155 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1155 = p + p' + q + q' := by
  refine ⟨59, 1093, 61, 1097, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1094 ∨ s = 1095 ∨ s = 1096 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1156 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1156 = p + p' + q + q' := by
  refine ⟨3, 1151, 5, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1157 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1157 = p + p' + q + q' := by
  refine ⟨383, 769, 389, 773, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 384 ∨ s = 385 ∨ s = 386 ∨ s = 387 ∨ s = 388 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 770 ∨ s = 771 ∨ s = 772 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1158 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1158 = p + p' + q + q' := by
  refine ⟨5, 1151, 7, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1159 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1159 = p + p' + q + q' := by
  refine ⟨37, 1117, 41, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1160 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1160 = p + p' + q + q' := by
  refine ⟨31, 1123, 37, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1161 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1161 = p + p' + q + q' := by
  refine ⟨7, 1151, 11, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1162 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1162 = p + p' + q + q' := by
  refine ⟨41, 1117, 43, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1163 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1163 = p + p' + q + q' := by
  refine ⟨251, 907, 257, 911, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 252 ∨ s = 253 ∨ s = 254 ∨ s = 255 ∨ s = 256 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 908 ∨ s = 909 ∨ s = 910 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1164 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1164 = p + p' + q + q' := by
  refine ⟨11, 1151, 13, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1165 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1165 = p + p' + q + q' := by
  refine ⟨37, 1123, 41, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1166 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1166 = p + p' + q + q' := by
  refine ⟨59, 1103, 61, 1109, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1104 ∨ s = 1105 ∨ s = 1106 ∨ s = 1107 ∨ s = 1108 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1167 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1167 = p + p' + q + q' := by
  refine ⟨13, 1151, 17, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1168 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1168 = p + p' + q + q' := by
  refine ⟨41, 1123, 43, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1169 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1169 = p + p' + q + q' := by
  refine ⟨67, 1097, 71, 1103, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1098 ∨ s = 1099 ∨ s = 1100 ∨ s = 1101 ∨ s = 1102 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1170 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1170 = p + p' + q + q' := by
  refine ⟨17, 1151, 19, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1171 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1171 = p + p' + q + q' := by
  refine ⟨43, 1123, 47, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1172 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1172 = p + p' + q + q' := by
  refine ⟨71, 1097, 73, 1103, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1098 ∨ s = 1099 ∨ s = 1100 ∨ s = 1101 ∨ s = 1102 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1173 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1173 = p + p' + q + q' := by
  refine ⟨19, 1151, 23, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1174 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1174 = p + p' + q + q' := by
  refine ⟨107, 1063, 109, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1175 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1175 = p + p' + q + q' := by
  refine ⟨67, 1103, 71, 1109, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1104 ∨ s = 1105 ∨ s = 1106 ∨ s = 1107 ∨ s = 1108 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1176 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1176 = p + p' + q + q' := by
  refine ⟨347, 827, 349, 829, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 348 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 828 := by omega
    subst hs
    norm_num
private theorem exists_1177 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1177 = p + p' + q + q' := by
  refine ⟨109, 1063, 113, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 110 ∨ s = 111 ∨ s = 112 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1178 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1178 = p + p' + q + q' := by
  refine ⟨23, 1151, 29, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1179 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1179 = p + p' + q + q' := by
  refine ⟨127, 1049, 131, 1051, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 128 ∨ s = 129 ∨ s = 130 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1050 := by omega
    subst hs
    norm_num
private theorem exists_1180 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1180 = p + p' + q + q' := by
  refine ⟨59, 1117, 61, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1181 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1181 = p + p' + q + q' := by
  refine ⟨79, 1097, 83, 1103, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 80 ∨ s = 81 ∨ s = 82 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1098 ∨ s = 1099 ∨ s = 1100 ∨ s = 1101 ∨ s = 1102 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1182 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1182 = p + p' + q + q' := by
  refine ⟨29, 1151, 31, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1183 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1183 = p + p' + q + q' := by
  refine ⟨271, 907, 277, 911, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 272 ∨ s = 273 ∨ s = 274 ∨ s = 275 ∨ s = 276 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 908 ∨ s = 909 ∨ s = 910 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1184 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1184 = p + p' + q + q' := by
  refine ⟨61, 1117, 67, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 62 ∨ s = 63 ∨ s = 64 ∨ s = 65 ∨ s = 66 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1185 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1185 = p + p' + q + q' := by
  refine ⟨163, 1019, 167, 1021, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 164 ∨ s = 165 ∨ s = 166 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1020 := by omega
    subst hs
    norm_num
private theorem exists_1186 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1186 = p + p' + q + q' := by
  refine ⟨31, 1151, 37, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1187 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1187 = p + p' + q + q' := by
  refine ⟨79, 1103, 83, 1109, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 80 ∨ s = 81 ∨ s = 82 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1104 ∨ s = 1105 ∨ s = 1106 ∨ s = 1107 ∨ s = 1108 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1188 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1188 = p + p' + q + q' := by
  refine ⟨137, 1049, 139, 1051, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 138 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1050 := by omega
    subst hs
    norm_num
private theorem exists_1189 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1189 = p + p' + q + q' := by
  refine ⟨67, 1117, 71, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1190 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1190 = p + p' + q + q' := by
  refine ⟨5, 1181, 7, 1187, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1182 ∨ s = 1183 ∨ s = 1184 ∨ s = 1185 ∨ s = 1186 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1191 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1191 = p + p' + q + q' := by
  refine ⟨37, 1151, 41, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1192 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1192 = p + p' + q + q' := by
  refine ⟨71, 1117, 73, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1193 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1193 = p + p' + q + q' := by
  refine ⟨7, 1181, 11, 1187, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1182 ∨ s = 1183 ∨ s = 1184 ∨ s = 1185 ∨ s = 1186 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1194 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1194 = p + p' + q + q' := by
  refine ⟨41, 1151, 43, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1195 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1195 = p + p' + q + q' := by
  refine ⟨67, 1123, 71, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1196 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1196 = p + p' + q + q' := by
  refine ⟨5, 1187, 7, 1193, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1188 ∨ s = 1189 ∨ s = 1190 ∨ s = 1191 ∨ s = 1192 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1197 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1197 = p + p' + q + q' := by
  refine ⟨43, 1151, 47, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1198 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1198 = p + p' + q + q' := by
  refine ⟨71, 1123, 73, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1199 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1199 = p + p' + q + q' := by
  refine ⟨7, 1187, 11, 1193, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1188 ∨ s = 1189 ∨ s = 1190 ∨ s = 1191 ∨ s = 1192 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1200 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1200 = p + p' + q + q' := by
  refine ⟨107, 1091, 109, 1093, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1092 := by omega
    subst hs
    norm_num
private theorem exists_1201 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1201 = p + p' + q + q' := by
  refine ⟨79, 1117, 83, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 80 ∨ s = 81 ∨ s = 82 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1202 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1202 = p + p' + q + q' := by
  refine ⟨11, 1187, 13, 1193, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1188 ∨ s = 1189 ∨ s = 1190 ∨ s = 1191 ∨ s = 1192 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1203 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1203 = p + p' + q + q' := by
  refine ⟨107, 1093, 109, 1097, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1094 ∨ s = 1095 ∨ s = 1096 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1204 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1204 = p + p' + q + q' := by
  refine ⟨137, 1063, 139, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 138 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1205 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1205 = p + p' + q + q' := by
  refine ⟨13, 1187, 17, 1193, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1188 ∨ s = 1189 ∨ s = 1190 ∨ s = 1191 ∨ s = 1192 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1206 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1206 = p + p' + q + q' := by
  refine ⟨347, 857, 349, 859, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 348 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 858 := by omega
    subst hs
    norm_num
private theorem exists_1207 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1207 = p + p' + q + q' := by
  refine ⟨79, 1123, 83, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 80 ∨ s = 81 ∨ s = 82 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1208 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1208 = p + p' + q + q' := by
  refine ⟨17, 1187, 19, 1193, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1188 ∨ s = 1189 ∨ s = 1190 ∨ s = 1191 ∨ s = 1192 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1209 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1209 = p + p' + q + q' := by
  refine ⟨197, 1009, 199, 1013, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 198 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1010 ∨ s = 1011 ∨ s = 1012 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1210 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1210 = p + p' + q + q' := by
  refine ⟨23, 1181, 29, 1187, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1182 ∨ s = 1183 ∨ s = 1184 ∨ s = 1185 ∨ s = 1186 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1211 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1211 = p + p' + q + q' := by
  refine ⟨19, 1187, 23, 1193, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1188 ∨ s = 1189 ∨ s = 1190 ∨ s = 1191 ∨ s = 1192 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1212 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1212 = p + p' + q + q' := by
  refine ⟨59, 1151, 61, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1213 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1213 = p + p' + q + q' := by
  refine ⟨271, 937, 277, 941, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 272 ∨ s = 273 ∨ s = 274 ∨ s = 275 ∨ s = 276 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 938 ∨ s = 939 ∨ s = 940 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1214 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1214 = p + p' + q + q' := by
  refine ⟨29, 1181, 31, 1187, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1182 ∨ s = 1183 ∨ s = 1184 ∨ s = 1185 ∨ s = 1186 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1215 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1215 = p + p' + q + q' := by
  refine ⟨163, 1049, 167, 1051, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 164 ∨ s = 165 ∨ s = 166 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1050 := by omega
    subst hs
    norm_num
private theorem exists_1216 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1216 = p + p' + q + q' := by
  refine ⟨23, 1187, 29, 1193, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1188 ∨ s = 1189 ∨ s = 1190 ∨ s = 1191 ∨ s = 1192 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1217 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1217 = p + p' + q + q' := by
  refine ⟨109, 1103, 113, 1109, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 110 ∨ s = 111 ∨ s = 112 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1104 ∨ s = 1105 ∨ s = 1106 ∨ s = 1107 ∨ s = 1108 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1218 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1218 = p + p' + q + q' := by
  refine ⟨197, 1019, 199, 1021, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 198 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1020 := by omega
    subst hs
    norm_num
private theorem exists_1219 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1219 = p + p' + q + q' := by
  refine ⟨3, 1213, 5, 1217, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1214 ∨ s = 1215 ∨ s = 1216 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1220 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1220 = p + p' + q + q' := by
  refine ⟨29, 1187, 31, 1193, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1188 ∨ s = 1189 ∨ s = 1190 ∨ s = 1191 ∨ s = 1192 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1221 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1221 = p + p' + q + q' := by
  refine ⟨5, 1213, 7, 1217, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1214 ∨ s = 1215 ∨ s = 1216 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1222 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1222 = p + p' + q + q' := by
  refine ⟨101, 1117, 103, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 102 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1223 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1223 = p + p' + q + q' := by
  refine ⟨37, 1181, 41, 1187, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1182 ∨ s = 1183 ∨ s = 1184 ∨ s = 1185 ∨ s = 1186 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1224 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1224 = p + p' + q + q' := by
  refine ⟨71, 1151, 73, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1225 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1225 = p + p' + q + q' := by
  refine ⟨97, 1123, 101, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 98 ∨ s = 99 ∨ s = 100 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1226 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1226 = p + p' + q + q' := by
  refine ⟨5, 1217, 7, 1223, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1218 ∨ s = 1219 ∨ s = 1220 ∨ s = 1221 ∨ s = 1222 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1227 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1227 = p + p' + q + q' := by
  refine ⟨11, 1213, 13, 1217, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1214 ∨ s = 1215 ∨ s = 1216 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1228 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1228 = p + p' + q + q' := by
  refine ⟨73, 1151, 79, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1229 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1229 = p + p' + q + q' := by
  refine ⟨7, 1217, 11, 1223, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1218 ∨ s = 1219 ∨ s = 1220 ∨ s = 1221 ∨ s = 1222 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1230 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1230 = p + p' + q + q' := by
  refine ⟨137, 1091, 139, 1093, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 138 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1092 := by omega
    subst hs
    norm_num
private theorem exists_1231 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1231 = p + p' + q + q' := by
  refine ⟨103, 1123, 107, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 104 ∨ s = 105 ∨ s = 106 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1232 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1232 = p + p' + q + q' := by
  refine ⟨5, 1223, 7, 1229, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1224 ∨ s = 1225 ∨ s = 1226 ∨ s = 1227 ∨ s = 1228 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1233 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1233 = p + p' + q + q' := by
  refine ⟨17, 1213, 19, 1217, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1214 ∨ s = 1215 ∨ s = 1216 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1234 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1234 = p + p' + q + q' := by
  refine ⟨3, 1229, 5, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1235 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1235 = p + p' + q + q' := by
  refine ⟨7, 1223, 11, 1229, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1224 ∨ s = 1225 ∨ s = 1226 ∨ s = 1227 ∨ s = 1228 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1236 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1236 = p + p' + q + q' := by
  refine ⟨5, 1229, 7, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1237 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1237 = p + p' + q + q' := by
  refine ⟨109, 1123, 113, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 110 ∨ s = 111 ∨ s = 112 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1124 ∨ s = 1125 ∨ s = 1126 ∨ s = 1127 ∨ s = 1128 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1238 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1238 = p + p' + q + q' := by
  refine ⟨3, 1231, 5, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1232 ∨ s = 1233 ∨ s = 1234 ∨ s = 1235 ∨ s = 1236 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1239 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1239 = p + p' + q + q' := by
  refine ⟨7, 1229, 11, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1240 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1240 = p + p' + q + q' := by
  refine ⟨5, 1231, 7, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1232 ∨ s = 1233 ∨ s = 1234 ∨ s = 1235 ∨ s = 1236 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1241 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1241 = p + p' + q + q' := by
  refine ⟨13, 1223, 17, 1229, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1224 ∨ s = 1225 ∨ s = 1226 ∨ s = 1227 ∨ s = 1228 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1242 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1242 = p + p' + q + q' := by
  refine ⟨11, 1229, 13, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1243 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1243 = p + p' + q + q' := by
  refine ⟨7, 1231, 11, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1232 ∨ s = 1233 ∨ s = 1234 ∨ s = 1235 ∨ s = 1236 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1244 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1244 = p + p' + q + q' := by
  refine ⟨17, 1223, 19, 1229, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1224 ∨ s = 1225 ∨ s = 1226 ∨ s = 1227 ∨ s = 1228 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1245 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1245 = p + p' + q + q' := by
  refine ⟨13, 1229, 17, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1246 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1246 = p + p' + q + q' := by
  refine ⟨11, 1231, 13, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1232 ∨ s = 1233 ∨ s = 1234 ∨ s = 1235 ∨ s = 1236 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1247 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1247 = p + p' + q + q' := by
  refine ⟨19, 1223, 23, 1229, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1224 ∨ s = 1225 ∨ s = 1226 ∨ s = 1227 ∨ s = 1228 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1248 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1248 = p + p' + q + q' := by
  refine ⟨17, 1229, 19, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1249 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1249 = p + p' + q + q' := by
  refine ⟨13, 1231, 17, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1232 ∨ s = 1233 ∨ s = 1234 ∨ s = 1235 ∨ s = 1236 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1250 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1250 = p + p' + q + q' := by
  refine ⟨29, 1217, 31, 1223, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1218 ∨ s = 1219 ∨ s = 1220 ∨ s = 1221 ∨ s = 1222 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1251 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1251 = p + p' + q + q' := by
  refine ⟨19, 1229, 23, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1252 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1252 = p + p' + q + q' := by
  refine ⟨17, 1231, 19, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1232 ∨ s = 1233 ∨ s = 1234 ∨ s = 1235 ∨ s = 1236 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1253 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1253 = p + p' + q + q' := by
  refine ⟨67, 1181, 71, 1187, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1182 ∨ s = 1183 ∨ s = 1184 ∨ s = 1185 ∨ s = 1186 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1254 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1254 = p + p' + q + q' := by
  refine ⟨101, 1151, 103, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 102 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1255 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1255 = p + p' + q + q' := by
  refine ⟨19, 1231, 23, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1232 ∨ s = 1233 ∨ s = 1234 ∨ s = 1235 ∨ s = 1236 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1256 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1256 = p + p' + q + q' := by
  refine ⟨23, 1229, 29, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 24 ∨ s = 25 ∨ s = 26 ∨ s = 27 ∨ s = 28 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1257 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1257 = p + p' + q + q' := by
  refine ⟨41, 1213, 43, 1217, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1214 ∨ s = 1215 ∨ s = 1216 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1258 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1258 = p + p' + q + q' := by
  refine ⟨137, 1117, 139, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 138 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1259 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1259 = p + p' + q + q' := by
  refine ⟨37, 1217, 41, 1223, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1218 ∨ s = 1219 ∨ s = 1220 ∨ s = 1221 ∨ s = 1222 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1260 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1260 = p + p' + q + q' := by
  refine ⟨29, 1229, 31, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1261 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1261 = p + p' + q + q' := by
  refine ⟨193, 1063, 197, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 194 ∨ s = 195 ∨ s = 196 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1262 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1262 = p + p' + q + q' := by
  refine ⟨41, 1217, 43, 1223, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1218 ∨ s = 1219 ∨ s = 1220 ∨ s = 1221 ∨ s = 1222 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1263 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1263 = p + p' + q + q' := by
  refine ⟨109, 1151, 113, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 110 ∨ s = 111 ∨ s = 112 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1264 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1264 = p + p' + q + q' := by
  refine ⟨29, 1231, 31, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1232 ∨ s = 1233 ∨ s = 1234 ∨ s = 1235 ∨ s = 1236 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1265 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1265 = p + p' + q + q' := by
  refine ⟨37, 1223, 41, 1229, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1224 ∨ s = 1225 ∨ s = 1226 ∨ s = 1227 ∨ s = 1228 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1266 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1266 = p + p' + q + q' := by
  refine ⟨379, 883, 383, 887, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 380 ∨ s = 381 ∨ s = 382 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 884 ∨ s = 885 ∨ s = 886 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1267 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1267 = p + p' + q + q' := by
  refine ⟨229, 1033, 233, 1039, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 230 ∨ s = 231 ∨ s = 232 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1034 ∨ s = 1035 ∨ s = 1036 ∨ s = 1037 ∨ s = 1038 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1268 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1268 = p + p' + q + q' := by
  refine ⟨31, 1231, 37, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1232 ∨ s = 1233 ∨ s = 1234 ∨ s = 1235 ∨ s = 1236 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1269 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1269 = p + p' + q + q' := by
  refine ⟨37, 1229, 41, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1270 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1270 = p + p' + q + q' := by
  refine ⟨47, 1217, 53, 1223, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1218 ∨ s = 1219 ∨ s = 1220 ∨ s = 1221 ∨ s = 1222 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1271 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1271 = p + p' + q + q' := by
  refine ⟨43, 1223, 47, 1229, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1224 ∨ s = 1225 ∨ s = 1226 ∨ s = 1227 ∨ s = 1228 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1272 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1272 = p + p' + q + q' := by
  refine ⟨41, 1229, 43, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1273 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1273 = p + p' + q + q' := by
  refine ⟨37, 1231, 41, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1232 ∨ s = 1233 ∨ s = 1234 ∨ s = 1235 ∨ s = 1236 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1274 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1274 = p + p' + q + q' := by
  refine ⟨151, 1117, 157, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 152 ∨ s = 153 ∨ s = 154 ∨ s = 155 ∨ s = 156 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1118 ∨ s = 1119 ∨ s = 1120 ∨ s = 1121 ∨ s = 1122 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1275 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1275 = p + p' + q + q' := by
  refine ⟨43, 1229, 47, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1276 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1276 = p + p' + q + q' := by
  refine ⟨41, 1231, 43, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1232 ∨ s = 1233 ∨ s = 1234 ∨ s = 1235 ∨ s = 1236 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1277 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1277 = p + p' + q + q' := by
  refine ⟨263, 1009, 269, 1013, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 264 ∨ s = 265 ∨ s = 266 ∨ s = 267 ∨ s = 268 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1010 ∨ s = 1011 ∨ s = 1012 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1278 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1278 = p + p' + q + q' := by
  refine ⟨227, 1049, 229, 1051, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 228 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1050 := by omega
    subst hs
    norm_num
private theorem exists_1279 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1279 = p + p' + q + q' := by
  refine ⟨43, 1231, 47, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1232 ∨ s = 1233 ∨ s = 1234 ∨ s = 1235 ∨ s = 1236 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1280 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1280 = p + p' + q + q' := by
  refine ⟨47, 1229, 53, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1281 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1281 = p + p' + q + q' := by
  refine ⟨127, 1151, 131, 1153, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 128 ∨ s = 129 ∨ s = 130 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1152 := by omega
    subst hs
    norm_num
private theorem exists_1282 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1282 = p + p' + q + q' := by
  refine ⟨3, 1277, 5, 1279, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1278 := by omega
    subst hs
    norm_num
private theorem exists_1283 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1283 = p + p' + q + q' := by
  refine ⟨97, 1181, 101, 1187, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 98 ∨ s = 99 ∨ s = 100 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1182 ∨ s = 1183 ∨ s = 1184 ∨ s = 1185 ∨ s = 1186 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1284 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1284 = p + p' + q + q' := by
  refine ⟨5, 1277, 7, 1279, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1278 := by omega
    subst hs
    norm_num
private theorem exists_1285 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1285 = p + p' + q + q' := by
  refine ⟨3, 1279, 5, 1283, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1280 ∨ s = 1281 ∨ s = 1282 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1286 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1286 = p + p' + q + q' := by
  refine ⟨53, 1229, 59, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1287 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1287 = p + p' + q + q' := by
  refine ⟨5, 1279, 7, 1283, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1280 ∨ s = 1281 ∨ s = 1282 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1288 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1288 = p + p' + q + q' := by
  refine ⟨31, 1249, 37, 1259, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 32 ∨ s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1250 ∨ s = 1251 ∨ s = 1252 ∨ s = 1253 ∨ s = 1254 ∨ s = 1255 ∨ s = 1256 ∨ s = 1257 ∨ s = 1258 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1289 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1289 = p + p' + q + q' := by
  refine ⟨67, 1217, 71, 1223, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1218 ∨ s = 1219 ∨ s = 1220 ∨ s = 1221 ∨ s = 1222 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1290 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1290 = p + p' + q + q' := by
  refine ⟨11, 1277, 13, 1279, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1278 := by omega
    subst hs
    norm_num
private theorem exists_1291 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1291 = p + p' + q + q' := by
  refine ⟨73, 1213, 79, 1217, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1214 ∨ s = 1215 ∨ s = 1216 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1292 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1292 = p + p' + q + q' := by
  refine ⟨5, 1283, 7, 1289, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1284 ∨ s = 1285 ∨ s = 1286 ∨ s = 1287 ∨ s = 1288 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1293 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1293 = p + p' + q + q' := by
  refine ⟨11, 1279, 13, 1283, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1280 ∨ s = 1281 ∨ s = 1282 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1294 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1294 = p + p' + q + q' := by
  refine ⟨3, 1289, 5, 1291, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1290 := by omega
    subst hs
    norm_num
private theorem exists_1295 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1295 = p + p' + q + q' := by
  refine ⟨7, 1283, 11, 1289, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1284 ∨ s = 1285 ∨ s = 1286 ∨ s = 1287 ∨ s = 1288 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1296 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1296 = p + p' + q + q' := by
  refine ⟨5, 1289, 7, 1291, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1290 := by omega
    subst hs
    norm_num
private theorem exists_1297 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1297 = p + p' + q + q' := by
  refine ⟨229, 1063, 233, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 230 ∨ s = 231 ∨ s = 232 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1064 ∨ s = 1065 ∨ s = 1066 ∨ s = 1067 ∨ s = 1068 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1298 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1298 = p + p' + q + q' := by
  refine ⟨3, 1291, 5, 1297, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1292 ∨ s = 1293 ∨ s = 1294 ∨ s = 1295 ∨ s = 1296 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1299 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1299 = p + p' + q + q' := by
  refine ⟨7, 1289, 11, 1291, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1290 := by omega
    subst hs
    norm_num
private theorem exists_1300 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1300 = p + p' + q + q' := by
  refine ⟨5, 1291, 7, 1297, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1292 ∨ s = 1293 ∨ s = 1294 ∨ s = 1295 ∨ s = 1296 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num

private theorem block_1151_1175 (n : ℕ) (hlo : 1151 ≤ n) (hhi : n ≤ 1175) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1151
  · exact exists_1152
  · exact exists_1153
  · exact exists_1154
  · exact exists_1155
  · exact exists_1156
  · exact exists_1157
  · exact exists_1158
  · exact exists_1159
  · exact exists_1160
  · exact exists_1161
  · exact exists_1162
  · exact exists_1163
  · exact exists_1164
  · exact exists_1165
  · exact exists_1166
  · exact exists_1167
  · exact exists_1168
  · exact exists_1169
  · exact exists_1170
  · exact exists_1171
  · exact exists_1172
  · exact exists_1173
  · exact exists_1174
  · exact exists_1175
private theorem block_1176_1200 (n : ℕ) (hlo : 1176 ≤ n) (hhi : n ≤ 1200) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1176
  · exact exists_1177
  · exact exists_1178
  · exact exists_1179
  · exact exists_1180
  · exact exists_1181
  · exact exists_1182
  · exact exists_1183
  · exact exists_1184
  · exact exists_1185
  · exact exists_1186
  · exact exists_1187
  · exact exists_1188
  · exact exists_1189
  · exact exists_1190
  · exact exists_1191
  · exact exists_1192
  · exact exists_1193
  · exact exists_1194
  · exact exists_1195
  · exact exists_1196
  · exact exists_1197
  · exact exists_1198
  · exact exists_1199
  · exact exists_1200
private theorem block_1201_1225 (n : ℕ) (hlo : 1201 ≤ n) (hhi : n ≤ 1225) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1201
  · exact exists_1202
  · exact exists_1203
  · exact exists_1204
  · exact exists_1205
  · exact exists_1206
  · exact exists_1207
  · exact exists_1208
  · exact exists_1209
  · exact exists_1210
  · exact exists_1211
  · exact exists_1212
  · exact exists_1213
  · exact exists_1214
  · exact exists_1215
  · exact exists_1216
  · exact exists_1217
  · exact exists_1218
  · exact exists_1219
  · exact exists_1220
  · exact exists_1221
  · exact exists_1222
  · exact exists_1223
  · exact exists_1224
  · exact exists_1225
private theorem block_1226_1250 (n : ℕ) (hlo : 1226 ≤ n) (hhi : n ≤ 1250) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1226
  · exact exists_1227
  · exact exists_1228
  · exact exists_1229
  · exact exists_1230
  · exact exists_1231
  · exact exists_1232
  · exact exists_1233
  · exact exists_1234
  · exact exists_1235
  · exact exists_1236
  · exact exists_1237
  · exact exists_1238
  · exact exists_1239
  · exact exists_1240
  · exact exists_1241
  · exact exists_1242
  · exact exists_1243
  · exact exists_1244
  · exact exists_1245
  · exact exists_1246
  · exact exists_1247
  · exact exists_1248
  · exact exists_1249
  · exact exists_1250
private theorem block_1251_1275 (n : ℕ) (hlo : 1251 ≤ n) (hhi : n ≤ 1275) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1251
  · exact exists_1252
  · exact exists_1253
  · exact exists_1254
  · exact exists_1255
  · exact exists_1256
  · exact exists_1257
  · exact exists_1258
  · exact exists_1259
  · exact exists_1260
  · exact exists_1261
  · exact exists_1262
  · exact exists_1263
  · exact exists_1264
  · exact exists_1265
  · exact exists_1266
  · exact exists_1267
  · exact exists_1268
  · exact exists_1269
  · exact exists_1270
  · exact exists_1271
  · exact exists_1272
  · exact exists_1273
  · exact exists_1274
  · exact exists_1275
private theorem block_1276_1300 (n : ℕ) (hlo : 1276 ≤ n) (hhi : n ≤ 1300) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1276
  · exact exists_1277
  · exact exists_1278
  · exact exists_1279
  · exact exists_1280
  · exact exists_1281
  · exact exists_1282
  · exact exists_1283
  · exact exists_1284
  · exact exists_1285
  · exact exists_1286
  · exact exists_1287
  · exact exists_1288
  · exact exists_1289
  · exact exists_1290
  · exact exists_1291
  · exact exists_1292
  · exact exists_1293
  · exact exists_1294
  · exact exists_1295
  · exact exists_1296
  · exact exists_1297
  · exact exists_1298
  · exact exists_1299
  · exact exists_1300

private theorem of_range (n : ℕ) (hlo : 1151 ≤ n) (hN : n ≤ 1300) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  rcases Nat.lt_or_ge n 1176 with h1176 | h1176
  · exact block_1151_1175 n hlo (Nat.lt_succ_iff.mp h1176) h0
  rcases Nat.lt_or_ge n 1201 with h1201 | h1201
  · exact block_1176_1200 n h1176 (Nat.lt_succ_iff.mp h1201) h0
  rcases Nat.lt_or_ge n 1226 with h1226 | h1226
  · exact block_1201_1225 n h1201 (Nat.lt_succ_iff.mp h1226) h0
  rcases Nat.lt_or_ge n 1251 with h1251 | h1251
  · exact block_1226_1250 n h1226 (Nat.lt_succ_iff.mp h1251) h0
  rcases Nat.lt_or_ge n 1276 with h1276 | h1276
  · exact block_1251_1275 n h1251 (Nat.lt_succ_iff.mp h1276) h0
  exact block_1276_1300 n h1276 hN h0

def H1 : Prop := ∀ n : ℕ, 1150 < n → n ≤ 1300 → 474 ≤ n → ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q'

def H2 : Prop := ∀ n : ℕ, 1300 < n → 474 ≤ n → ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q'

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1151 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a389790_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1300
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a389790_R1_H2_R1_H2_R1_H2_R1_H2_R1
