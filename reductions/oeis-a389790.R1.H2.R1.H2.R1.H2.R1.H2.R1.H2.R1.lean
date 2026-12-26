import OMAReductions.R_oeis_a389790_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a389790.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1450 (cases in [1301, 1450]). -/

namespace OMA.R_oeis_a389790_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a389790

private theorem exists_1301 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1301 = p + p' + q + q' := by
  refine ⟨13, 1283, 17, 1289, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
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
private theorem exists_1302 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1302 = p + p' + q + q' := by
  refine ⟨11, 1289, 13, 1291, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1290 := by omega
    subst hs
    norm_num
private theorem exists_1303 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1303 = p + p' + q + q' := by
  refine ⟨3, 1297, 5, 1301, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1298 ∨ s = 1299 ∨ s = 1300 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1304 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1304 = p + p' + q + q' := by
  refine ⟨17, 1283, 19, 1289, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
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
private theorem exists_1305 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1305 = p + p' + q + q' := by
  refine ⟨5, 1297, 7, 1301, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1298 ∨ s = 1299 ∨ s = 1300 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1306 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1306 = p + p' + q + q' := by
  refine ⟨3, 1301, 5, 1303, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1302 := by omega
    subst hs
    norm_num
private theorem exists_1307 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1307 = p + p' + q + q' := by
  refine ⟨19, 1283, 23, 1289, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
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
private theorem exists_1308 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1308 = p + p' + q + q' := by
  refine ⟨5, 1301, 7, 1303, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1302 := by omega
    subst hs
    norm_num
private theorem exists_1309 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1309 = p + p' + q + q' := by
  refine ⟨3, 1303, 5, 1307, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1304 ∨ s = 1305 ∨ s = 1306 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1310 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1310 = p + p' + q + q' := by
  refine ⟨73, 1231, 79, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1232 ∨ s = 1233 ∨ s = 1234 ∨ s = 1235 ∨ s = 1236 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1311 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1311 = p + p' + q + q' := by
  refine ⟨5, 1303, 7, 1307, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1304 ∨ s = 1305 ∨ s = 1306 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1312 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1312 = p + p' + q + q' := by
  refine ⟨17, 1291, 19, 1297, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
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
private theorem exists_1313 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1313 = p + p' + q + q' := by
  refine ⟨127, 1181, 131, 1187, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 128 ∨ s = 129 ∨ s = 130 := by omega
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
private theorem exists_1314 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1314 = p + p' + q + q' := by
  refine ⟨11, 1301, 13, 1303, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1302 := by omega
    subst hs
    norm_num
private theorem exists_1315 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1315 = p + p' + q + q' := by
  refine ⟨19, 1291, 23, 1297, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1292 ∨ s = 1293 ∨ s = 1294 ∨ s = 1295 ∨ s = 1296 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1316 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1316 = p + p' + q + q' := by
  refine ⟨23, 1289, 29, 1291, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1290 := by omega
    subst hs
    norm_num
private theorem exists_1317 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1317 = p + p' + q + q' := by
  refine ⟨11, 1303, 13, 1307, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1304 ∨ s = 1305 ∨ s = 1306 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1318 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1318 = p + p' + q + q' := by
  refine ⟨131, 1181, 137, 1187, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 132 ∨ s = 133 ∨ s = 134 ∨ s = 135 ∨ s = 136 := by omega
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
private theorem exists_1319 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1319 = p + p' + q + q' := by
  refine ⟨97, 1217, 101, 1223, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 98 ∨ s = 99 ∨ s = 100 := by omega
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
private theorem exists_1320 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1320 = p + p' + q + q' := by
  refine ⟨17, 1301, 19, 1303, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1302 := by omega
    subst hs
    norm_num
private theorem exists_1321 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1321 = p + p' + q + q' := by
  refine ⟨193, 1123, 197, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 194 ∨ s = 195 ∨ s = 196 := by omega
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
private theorem exists_1322 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1322 = p + p' + q + q' := by
  refine ⟨101, 1217, 103, 1223, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 102 := by omega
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
private theorem exists_1323 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1323 = p + p' + q + q' := by
  refine ⟨17, 1303, 19, 1307, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1304 ∨ s = 1305 ∨ s = 1306 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1324 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1324 = p + p' + q + q' := by
  refine ⟨3, 1319, 5, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1325 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1325 = p + p' + q + q' := by
  refine ⟨23, 1297, 29, 1301, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1298 ∨ s = 1299 ∨ s = 1300 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1326 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1326 = p + p' + q + q' := by
  refine ⟨5, 1319, 7, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1327 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1327 = p + p' + q + q' := by
  refine ⟨89, 1231, 97, 1237, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 90 ∨ s = 91 ∨ s = 92 ∨ s = 93 ∨ s = 94 ∨ s = 95 ∨ s = 96 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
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
private theorem exists_1328 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1328 = p + p' + q + q' := by
  refine ⟨3, 1321, 5, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1329 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1329 = p + p' + q + q' := by
  refine ⟨7, 1319, 11, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1330 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1330 = p + p' + q + q' := by
  refine ⟨5, 1321, 7, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1331 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1331 = p + p' + q + q' := by
  refine ⟨23, 1303, 29, 1307, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1304 ∨ s = 1305 ∨ s = 1306 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1332 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1332 = p + p' + q + q' := by
  refine ⟨11, 1319, 13, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1333 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1333 = p + p' + q + q' := by
  refine ⟨7, 1321, 11, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1334 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1334 = p + p' + q + q' := by
  refine ⟨53, 1277, 59, 1279, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1278 := by omega
    subst hs
    norm_num
private theorem exists_1335 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1335 = p + p' + q + q' := by
  refine ⟨13, 1319, 17, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1336 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1336 = p + p' + q + q' := by
  refine ⟨11, 1321, 13, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1337 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1337 = p + p' + q + q' := by
  refine ⟨53, 1279, 59, 1283, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1280 ∨ s = 1281 ∨ s = 1282 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1338 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1338 = p + p' + q + q' := by
  refine ⟨17, 1319, 19, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1339 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1339 = p + p' + q + q' := by
  refine ⟨13, 1321, 17, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1340 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1340 = p + p' + q + q' := by
  refine ⟨47, 1289, 53, 1291, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1290 := by omega
    subst hs
    norm_num
private theorem exists_1341 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1341 = p + p' + q + q' := by
  refine ⟨19, 1319, 23, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1342 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1342 = p + p' + q + q' := by
  refine ⟨17, 1321, 19, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1343 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1343 = p + p' + q + q' := by
  refine ⟨251, 1087, 257, 1091, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1088 ∨ s = 1089 ∨ s = 1090 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1344 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1344 = p + p' + q + q' := by
  refine ⟨41, 1301, 43, 1303, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1302 := by omega
    subst hs
    norm_num
private theorem exists_1345 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1345 = p + p' + q + q' := by
  refine ⟨19, 1321, 23, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1346 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1346 = p + p' + q + q' := by
  refine ⟨23, 1319, 29, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1347 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1347 = p + p' + q + q' := by
  refine ⟨41, 1303, 43, 1307, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1304 ∨ s = 1305 ∨ s = 1306 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1348 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1348 = p + p' + q + q' := by
  refine ⟨227, 1117, 229, 1123, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 228 := by omega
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
private theorem exists_1349 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1349 = p + p' + q + q' := by
  refine ⟨47, 1297, 53, 1301, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1298 ∨ s = 1299 ∨ s = 1300 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1350 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1350 = p + p' + q + q' := by
  refine ⟨29, 1319, 31, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1351 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1351 = p + p' + q + q' := by
  refine ⟨223, 1123, 227, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 224 ∨ s = 225 ∨ s = 226 := by omega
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
private theorem exists_1352 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1352 = p + p' + q + q' := by
  refine ⟨47, 1301, 53, 1303, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1302 := by omega
    subst hs
    norm_num
private theorem exists_1353 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1353 = p + p' + q + q' := by
  refine ⟨71, 1279, 73, 1283, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1280 ∨ s = 1281 ∨ s = 1282 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1354 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1354 = p + p' + q + q' := by
  refine ⟨29, 1321, 31, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1355 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1355 = p + p' + q + q' := by
  refine ⟨47, 1303, 53, 1307, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1304 ∨ s = 1305 ∨ s = 1306 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1356 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1356 = p + p' + q + q' := by
  refine ⟨499, 853, 503, 857, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 500 ∨ s = 501 ∨ s = 502 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 854 ∨ s = 855 ∨ s = 856 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1357 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1357 = p + p' + q + q' := by
  refine ⟨73, 1279, 79, 1283, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1280 ∨ s = 1281 ∨ s = 1282 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1358 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1358 = p + p' + q + q' := by
  refine ⟨31, 1321, 37, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1359 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1359 = p + p' + q + q' := by
  refine ⟨37, 1319, 41, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1360 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1360 = p + p' + q + q' := by
  refine ⟨131, 1223, 137, 1229, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 132 ∨ s = 133 ∨ s = 134 ∨ s = 135 ∨ s = 136 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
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
private theorem exists_1361 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1361 = p + p' + q + q' := by
  refine ⟨53, 1303, 59, 1307, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1304 ∨ s = 1305 ∨ s = 1306 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1362 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1362 = p + p' + q + q' := by
  refine ⟨41, 1319, 43, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1363 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1363 = p + p' + q + q' := by
  refine ⟨37, 1321, 41, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1364 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1364 = p + p' + q + q' := by
  refine ⟨83, 1277, 89, 1279, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1278 := by omega
    subst hs
    norm_num
private theorem exists_1365 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1365 = p + p' + q + q' := by
  refine ⟨43, 1319, 47, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1366 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1366 = p + p' + q + q' := by
  refine ⟨41, 1321, 43, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1367 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1367 = p + p' + q + q' := by
  refine ⟨79, 1283, 83, 1289, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 80 ∨ s = 81 ∨ s = 82 := by omega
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
private theorem exists_1368 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1368 = p + p' + q + q' := by
  refine ⟨137, 1229, 139, 1231, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 138 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1230 := by omega
    subst hs
    norm_num
private theorem exists_1369 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1369 = p + p' + q + q' := by
  refine ⟨43, 1321, 47, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1370 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1370 = p + p' + q + q' := by
  refine ⟨5, 1361, 7, 1367, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1362 ∨ s = 1363 ∨ s = 1364 ∨ s = 1365 ∨ s = 1366 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1371 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1371 = p + p' + q + q' := by
  refine ⟨67, 1301, 71, 1303, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1302 := by omega
    subst hs
    norm_num
private theorem exists_1372 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1372 = p + p' + q + q' := by
  refine ⟨83, 1283, 89, 1289, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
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
private theorem exists_1373 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1373 = p + p' + q + q' := by
  refine ⟨7, 1361, 11, 1367, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1362 ∨ s = 1363 ∨ s = 1364 ∨ s = 1365 ∨ s = 1366 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1374 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1374 = p + p' + q + q' := by
  refine ⟨71, 1301, 73, 1303, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1302 := by omega
    subst hs
    norm_num
private theorem exists_1375 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1375 = p + p' + q + q' := by
  refine ⟨73, 1297, 79, 1301, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1298 ∨ s = 1299 ∨ s = 1300 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1376 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1376 = p + p' + q + q' := by
  refine ⟨5, 1367, 7, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1377 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1377 = p + p' + q + q' := by
  refine ⟨71, 1303, 73, 1307, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1304 ∨ s = 1305 ∨ s = 1306 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1378 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1378 = p + p' + q + q' := by
  refine ⟨73, 1301, 79, 1303, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1302 := by omega
    subst hs
    norm_num
private theorem exists_1379 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1379 = p + p' + q + q' := by
  refine ⟨7, 1367, 11, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1380 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1380 = p + p' + q + q' := by
  refine ⟨59, 1319, 61, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1381 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1381 = p + p' + q + q' := by
  refine ⟨73, 1303, 79, 1307, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1304 ∨ s = 1305 ∨ s = 1306 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1382 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1382 = p + p' + q + q' := by
  refine ⟨11, 1367, 13, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1383 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1383 = p + p' + q + q' := by
  refine ⟨79, 1301, 83, 1303, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 80 ∨ s = 81 ∨ s = 82 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1302 := by omega
    subst hs
    norm_num
private theorem exists_1384 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1384 = p + p' + q + q' := by
  refine ⟨59, 1321, 61, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1385 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1385 = p + p' + q + q' := by
  refine ⟨13, 1367, 17, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 14 ∨ s = 15 ∨ s = 16 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1386 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1386 = p + p' + q + q' := by
  refine ⟨107, 1277, 109, 1279, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1278 := by omega
    subst hs
    norm_num
private theorem exists_1387 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1387 = p + p' + q + q' := by
  refine ⟨349, 1033, 353, 1039, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 350 ∨ s = 351 ∨ s = 352 := by omega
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
private theorem exists_1388 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1388 = p + p' + q + q' := by
  refine ⟨17, 1367, 19, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1389 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1389 = p + p' + q + q' := by
  refine ⟨67, 1319, 71, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1390 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1390 = p + p' + q + q' := by
  refine ⟨23, 1361, 29, 1367, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1362 ∨ s = 1363 ∨ s = 1364 ∨ s = 1365 ∨ s = 1366 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1391 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1391 = p + p' + q + q' := by
  refine ⟨19, 1367, 23, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 20 ∨ s = 21 ∨ s = 22 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1392 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1392 = p + p' + q + q' := by
  refine ⟨71, 1319, 73, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1393 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1393 = p + p' + q + q' := by
  refine ⟨67, 1321, 71, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1394 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1394 = p + p' + q + q' := by
  refine ⟨29, 1361, 31, 1367, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1362 ∨ s = 1363 ∨ s = 1364 ∨ s = 1365 ∨ s = 1366 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1395 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1395 = p + p' + q + q' := by
  refine ⟨103, 1289, 107, 1291, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 104 ∨ s = 105 ∨ s = 106 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1290 := by omega
    subst hs
    norm_num
private theorem exists_1396 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1396 = p + p' + q + q' := by
  refine ⟨23, 1367, 29, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1397 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1397 = p + p' + q + q' := by
  refine ⟨109, 1283, 113, 1289, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 110 ∨ s = 111 ∨ s = 112 := by omega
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
private theorem exists_1398 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1398 = p + p' + q + q' := by
  refine ⟨107, 1289, 109, 1291, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1290 := by omega
    subst hs
    norm_num
private theorem exists_1399 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1399 = p + p' + q + q' := by
  refine ⟨103, 1291, 107, 1297, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 104 ∨ s = 105 ∨ s = 106 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1292 ∨ s = 1293 ∨ s = 1294 ∨ s = 1295 ∨ s = 1296 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1400 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1400 = p + p' + q + q' := by
  refine ⟨29, 1367, 31, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 30 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1401 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1401 = p + p' + q + q' := by
  refine ⟨79, 1319, 83, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 80 ∨ s = 81 ∨ s = 82 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1402 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1402 = p + p' + q + q' := by
  refine ⟨107, 1291, 109, 1297, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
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
private theorem exists_1403 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1403 = p + p' + q + q' := by
  refine ⟨37, 1361, 41, 1367, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1362 ∨ s = 1363 ∨ s = 1364 ∨ s = 1365 ∨ s = 1366 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1404 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1404 = p + p' + q + q' := by
  refine ⟨101, 1301, 103, 1303, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 102 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1302 := by omega
    subst hs
    norm_num
private theorem exists_1405 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1405 = p + p' + q + q' := by
  refine ⟨79, 1321, 83, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 80 ∨ s = 81 ∨ s = 82 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1406 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1406 = p + p' + q + q' := by
  refine ⟨41, 1361, 43, 1367, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1362 ∨ s = 1363 ∨ s = 1364 ∨ s = 1365 ∨ s = 1366 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1407 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1407 = p + p' + q + q' := by
  refine ⟨101, 1303, 103, 1307, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 102 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1304 ∨ s = 1305 ∨ s = 1306 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1408 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1408 = p + p' + q + q' := by
  refine ⟨281, 1123, 283, 1129, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 282 := by omega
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
private theorem exists_1409 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1409 = p + p' + q + q' := by
  refine ⟨37, 1367, 41, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 38 ∨ s = 39 ∨ s = 40 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1410 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1410 = p + p' + q + q' := by
  refine ⟨107, 1301, 109, 1303, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1302 := by omega
    subst hs
    norm_num
private theorem exists_1411 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1411 = p + p' + q + q' := by
  refine ⟨673, 733, 677, 739, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 674 ∨ s = 675 ∨ s = 676 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 734 ∨ s = 735 ∨ s = 736 ∨ s = 737 ∨ s = 738 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1412 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1412 = p + p' + q + q' := by
  refine ⟨41, 1367, 43, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 42 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1413 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1413 = p + p' + q + q' := by
  refine ⟨107, 1303, 109, 1307, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1304 ∨ s = 1305 ∨ s = 1306 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1414 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1414 = p + p' + q + q' := by
  refine ⟨47, 1361, 53, 1367, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1362 ∨ s = 1363 ∨ s = 1364 ∨ s = 1365 ∨ s = 1366 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1415 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1415 = p + p' + q + q' := by
  refine ⟨43, 1367, 47, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 44 ∨ s = 45 ∨ s = 46 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1416 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1416 = p + p' + q + q' := by
  refine ⟨137, 1277, 139, 1279, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 138 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1278 := by omega
    subst hs
    norm_num
private theorem exists_1417 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1417 = p + p' + q + q' := by
  refine ⟨349, 1063, 353, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 350 ∨ s = 351 ∨ s = 352 := by omega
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
private theorem exists_1418 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1418 = p + p' + q + q' := by
  refine ⟨191, 1223, 193, 1229, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 192 := by omega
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
private theorem exists_1419 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1419 = p + p' + q + q' := by
  refine ⟨97, 1319, 101, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 98 ∨ s = 99 ∨ s = 100 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1420 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1420 = p + p' + q + q' := by
  refine ⟨47, 1367, 53, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1421 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1421 = p + p' + q + q' := by
  refine ⟨193, 1223, 197, 1229, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 194 ∨ s = 195 ∨ s = 196 := by omega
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
private theorem exists_1422 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1422 = p + p' + q + q' := by
  refine ⟨101, 1319, 103, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 102 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1423 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1423 = p + p' + q + q' := by
  refine ⟨97, 1321, 101, 1327, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 98 ∨ s = 99 ∨ s = 100 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1322 ∨ s = 1323 ∨ s = 1324 ∨ s = 1325 ∨ s = 1326 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1424 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1424 = p + p' + q + q' := by
  refine ⟨59, 1361, 61, 1367, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1362 ∨ s = 1363 ∨ s = 1364 ∨ s = 1365 ∨ s = 1366 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1425 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1425 = p + p' + q + q' := by
  refine ⟨103, 1319, 107, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 104 ∨ s = 105 ∨ s = 106 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1426 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1426 = p + p' + q + q' := by
  refine ⟨53, 1367, 59, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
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
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1427 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1427 = p + p' + q + q' := by
  refine ⟨563, 859, 569, 863, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 564 ∨ s = 565 ∨ s = 566 ∨ s = 567 ∨ s = 568 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 860 ∨ s = 861 ∨ s = 862 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1428 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1428 = p + p' + q + q' := by
  refine ⟨107, 1319, 109, 1321, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 108 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1320 := by omega
    subst hs
    norm_num
private theorem exists_1429 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1429 = p + p' + q + q' := by
  refine ⟨3, 1423, 5, 1427, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1424 ∨ s = 1425 ∨ s = 1426 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1430 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1430 = p + p' + q + q' := by
  refine ⟨59, 1367, 61, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 60 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1431 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1431 = p + p' + q + q' := by
  refine ⟨5, 1423, 7, 1427, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1424 ∨ s = 1425 ∨ s = 1426 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1432 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1432 = p + p' + q + q' := by
  refine ⟨3, 1427, 5, 1429, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1428 := by omega
    subst hs
    norm_num
private theorem exists_1433 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1433 = p + p' + q + q' := by
  refine ⟨67, 1361, 71, 1367, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1362 ∨ s = 1363 ∨ s = 1364 ∨ s = 1365 ∨ s = 1366 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1434 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1434 = p + p' + q + q' := by
  refine ⟨5, 1427, 7, 1429, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1428 := by omega
    subst hs
    norm_num
private theorem exists_1435 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1435 = p + p' + q + q' := by
  refine ⟨3, 1429, 5, 1433, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 4 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1430 ∨ s = 1431 ∨ s = 1432 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1436 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1436 = p + p' + q + q' := by
  refine ⟨71, 1361, 73, 1367, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 72 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1362 ∨ s = 1363 ∨ s = 1364 ∨ s = 1365 ∨ s = 1366 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1437 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1437 = p + p' + q + q' := by
  refine ⟨5, 1429, 7, 1433, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1430 ∨ s = 1431 ∨ s = 1432 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1438 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1438 = p + p' + q + q' := by
  refine ⟨157, 1277, 163, 1279, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 158 ∨ s = 159 ∨ s = 160 ∨ s = 161 ∨ s = 162 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1278 := by omega
    subst hs
    norm_num
private theorem exists_1439 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1439 = p + p' + q + q' := by
  refine ⟨67, 1367, 71, 1373, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 68 ∨ s = 69 ∨ s = 70 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1368 ∨ s = 1369 ∨ s = 1370 ∨ s = 1371 ∨ s = 1372 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1440 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1440 = p + p' + q + q' := by
  refine ⟨11, 1427, 13, 1429, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1428 := by omega
    subst hs
    norm_num
private theorem exists_1441 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1441 = p + p' + q + q' := by
  refine ⟨157, 1279, 163, 1283, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 158 ∨ s = 159 ∨ s = 160 ∨ s = 161 ∨ s = 162 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1280 ∨ s = 1281 ∨ s = 1282 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1442 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1442 = p + p' + q + q' := by
  refine ⟨5, 1433, 7, 1439, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 6 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1434 ∨ s = 1435 ∨ s = 1436 ∨ s = 1437 ∨ s = 1438 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1443 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1443 = p + p' + q + q' := by
  refine ⟨11, 1429, 13, 1433, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1430 ∨ s = 1431 ∨ s = 1432 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1444 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1444 = p + p' + q + q' := by
  refine ⟨149, 1291, 151, 1297, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 150 := by omega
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
private theorem exists_1445 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1445 = p + p' + q + q' := by
  refine ⟨7, 1433, 11, 1439, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 8 ∨ s = 9 ∨ s = 10 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1434 ∨ s = 1435 ∨ s = 1436 ∨ s = 1437 ∨ s = 1438 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1446 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1446 = p + p' + q + q' := by
  refine ⟨17, 1427, 19, 1429, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1428 := by omega
    subst hs
    norm_num
private theorem exists_1447 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1447 = p + p' + q + q' := by
  refine ⟨379, 1063, 383, 1069, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 380 ∨ s = 381 ∨ s = 382 := by omega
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
private theorem exists_1448 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1448 = p + p' + q + q' := by
  refine ⟨11, 1433, 13, 1439, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 12 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1434 ∨ s = 1435 ∨ s = 1436 ∨ s = 1437 ∨ s = 1438 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1449 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1449 = p + p' + q + q' := by
  refine ⟨17, 1429, 19, 1433, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 18 := by omega
    subst hs
    norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1430 ∨ s = 1431 ∨ s = 1432 := by omega
    rcases hs with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
private theorem exists_1450 :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * 1450 = p + p' + q + q' := by
  refine ⟨83, 1361, 89, 1367, by norm_num, by norm_num, by decide, ?_, ?_, by decide⟩
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · refine ⟨by norm_num, by decide, ?_⟩
    intro s hs1 hs2
    have hs : s = 1362 ∨ s = 1363 ∨ s = 1364 ∨ s = 1365 ∨ s = 1366 := by omega
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num

private theorem block_1301_1325 (n : ℕ) (hlo : 1301 ≤ n) (hhi : n ≤ 1325) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1301
  · exact exists_1302
  · exact exists_1303
  · exact exists_1304
  · exact exists_1305
  · exact exists_1306
  · exact exists_1307
  · exact exists_1308
  · exact exists_1309
  · exact exists_1310
  · exact exists_1311
  · exact exists_1312
  · exact exists_1313
  · exact exists_1314
  · exact exists_1315
  · exact exists_1316
  · exact exists_1317
  · exact exists_1318
  · exact exists_1319
  · exact exists_1320
  · exact exists_1321
  · exact exists_1322
  · exact exists_1323
  · exact exists_1324
  · exact exists_1325
private theorem block_1326_1350 (n : ℕ) (hlo : 1326 ≤ n) (hhi : n ≤ 1350) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1326
  · exact exists_1327
  · exact exists_1328
  · exact exists_1329
  · exact exists_1330
  · exact exists_1331
  · exact exists_1332
  · exact exists_1333
  · exact exists_1334
  · exact exists_1335
  · exact exists_1336
  · exact exists_1337
  · exact exists_1338
  · exact exists_1339
  · exact exists_1340
  · exact exists_1341
  · exact exists_1342
  · exact exists_1343
  · exact exists_1344
  · exact exists_1345
  · exact exists_1346
  · exact exists_1347
  · exact exists_1348
  · exact exists_1349
  · exact exists_1350
private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1351
  · exact exists_1352
  · exact exists_1353
  · exact exists_1354
  · exact exists_1355
  · exact exists_1356
  · exact exists_1357
  · exact exists_1358
  · exact exists_1359
  · exact exists_1360
  · exact exists_1361
  · exact exists_1362
  · exact exists_1363
  · exact exists_1364
  · exact exists_1365
  · exact exists_1366
  · exact exists_1367
  · exact exists_1368
  · exact exists_1369
  · exact exists_1370
  · exact exists_1371
  · exact exists_1372
  · exact exists_1373
  · exact exists_1374
  · exact exists_1375
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1376
  · exact exists_1377
  · exact exists_1378
  · exact exists_1379
  · exact exists_1380
  · exact exists_1381
  · exact exists_1382
  · exact exists_1383
  · exact exists_1384
  · exact exists_1385
  · exact exists_1386
  · exact exists_1387
  · exact exists_1388
  · exact exists_1389
  · exact exists_1390
  · exact exists_1391
  · exact exists_1392
  · exact exists_1393
  · exact exists_1394
  · exact exists_1395
  · exact exists_1396
  · exact exists_1397
  · exact exists_1398
  · exact exists_1399
  · exact exists_1400
private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1401
  · exact exists_1402
  · exact exists_1403
  · exact exists_1404
  · exact exists_1405
  · exact exists_1406
  · exact exists_1407
  · exact exists_1408
  · exact exists_1409
  · exact exists_1410
  · exact exists_1411
  · exact exists_1412
  · exact exists_1413
  · exact exists_1414
  · exact exists_1415
  · exact exists_1416
  · exact exists_1417
  · exact exists_1418
  · exact exists_1419
  · exact exists_1420
  · exact exists_1421
  · exact exists_1422
  · exact exists_1423
  · exact exists_1424
  · exact exists_1425
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  interval_cases n
  · exact exists_1426
  · exact exists_1427
  · exact exists_1428
  · exact exists_1429
  · exact exists_1430
  · exact exists_1431
  · exact exists_1432
  · exact exists_1433
  · exact exists_1434
  · exact exists_1435
  · exact exists_1436
  · exact exists_1437
  · exact exists_1438
  · exact exists_1439
  · exact exists_1440
  · exact exists_1441
  · exact exists_1442
  · exact exists_1443
  · exact exists_1444
  · exact exists_1445
  · exact exists_1446
  · exact exists_1447
  · exact exists_1448
  · exact exists_1449
  · exact exists_1450

private theorem of_range (n : ℕ) (hlo : 1301 ≤ n) (hN : n ≤ 1450) (h0 : 474 ≤ n) :
    ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q' := by
  rcases Nat.lt_or_ge n 1326 with h1326 | h1326
  · exact block_1301_1325 n hlo (Nat.lt_succ_iff.mp h1326) h0
  rcases Nat.lt_or_ge n 1351 with h1351 | h1351
  · exact block_1326_1350 n h1326 (Nat.lt_succ_iff.mp h1351) h0
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n h1351 (Nat.lt_succ_iff.mp h1376) h0
  rcases Nat.lt_or_ge n 1401 with h1401 | h1401
  · exact block_1376_1400 n h1376 (Nat.lt_succ_iff.mp h1401) h0
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact block_1401_1425 n h1401 (Nat.lt_succ_iff.mp h1426) h0
  exact block_1426_1450 n h1426 hN h0

def H1 : Prop := ∀ n : ℕ, 1300 < n → n ≤ 1450 → 474 ≤ n → ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q'

def H2 : Prop := ∀ n : ℕ, 1450 < n → 474 ≤ n → ∃ p q p' q' : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ IsNextPrime p p' ∧ IsNextPrime q q' ∧ 2 * n = p + p' + q + q'

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1301 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a389790_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1450
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a389790_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
