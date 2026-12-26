import OMAReductions.R_oeis_a144559_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a144559.R1.H2.R1.H2.R1 at n = 1454 (cases in [1305, 1454]). -/

namespace OMA.R_oeis_a144559_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1305 (_h4 : 4 < 1305) (_hlo : 1004 < 1305) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1305 := by
  refine ⟨1303, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1306 (_h4 : 4 < 1306) (_hlo : 1004 < 1306) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1306 := by
  refine ⟨1303, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1307 (_h4 : 4 < 1307) (_hlo : 1004 < 1307) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1307 := by
  refine ⟨1303, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1308 (_h4 : 4 < 1308) (_hlo : 1004 < 1308) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1308 := by
  refine ⟨1163, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1309 (_h4 : 4 < 1309) (_hlo : 1004 < 1309) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1309 := by
  refine ⟨1307, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1310 (_h4 : 4 < 1310) (_hlo : 1004 < 1310) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1310 := by
  refine ⟨1307, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1311 (_h4 : 4 < 1311) (_hlo : 1004 < 1311) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1311 := by
  refine ⟨1307, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1312 (_h4 : 4 < 1312) (_hlo : 1004 < 1312) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1312 := by
  refine ⟨1303, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1313 (_h4 : 4 < 1313) (_hlo : 1004 < 1313) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1313 := by
  refine ⟨1307, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1314 (_h4 : 4 < 1314) (_hlo : 1004 < 1314) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1314 := by
  refine ⟨1279, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1315 (_h4 : 4 < 1315) (_hlo : 1004 < 1315) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1315 := by
  refine ⟨1301, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1316 (_h4 : 4 < 1316) (_hlo : 1004 < 1316) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1316 := by
  refine ⟨1307, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1317 (_h4 : 4 < 1317) (_hlo : 1004 < 1317) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1317 := by
  refine ⟨1303, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1318 (_h4 : 4 < 1318) (_hlo : 1004 < 1318) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1318 := by
  refine ⟨1283, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1319 (_h4 : 4 < 1319) (_hlo : 1004 < 1319) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1319 := by
  refine ⟨1297, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1320 (_h4 : 4 < 1320) (_hlo : 1004 < 1320) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1320 := by
  refine ⟨709, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1321 (_h4 : 4 < 1321) (_hlo : 1004 < 1321) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1321 := by
  refine ⟨1319, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1322 (_h4 : 4 < 1322) (_hlo : 1004 < 1322) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1322 := by
  refine ⟨1319, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1323 (_h4 : 4 < 1323) (_hlo : 1004 < 1323) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1323 := by
  refine ⟨1321, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1324 (_h4 : 4 < 1324) (_hlo : 1004 < 1324) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1324 := by
  refine ⟨1321, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1325 (_h4 : 4 < 1325) (_hlo : 1004 < 1325) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1325 := by
  refine ⟨1321, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1326 (_h4 : 4 < 1326) (_hlo : 1004 < 1326) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1326 := by
  refine ⟨1291, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1327 (_h4 : 4 < 1327) (_hlo : 1004 < 1327) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1327 := by
  refine ⟨1321, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1328 (_h4 : 4 < 1328) (_hlo : 1004 < 1328) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1328 := by
  refine ⟨1319, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1329 (_h4 : 4 < 1329) (_hlo : 1004 < 1329) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1329 := by
  refine ⟨1327, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1330 (_h4 : 4 < 1330) (_hlo : 1004 < 1330) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1330 := by
  refine ⟨1327, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1331 (_h4 : 4 < 1331) (_hlo : 1004 < 1331) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1331 := by
  refine ⟨1327, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1332 (_h4 : 4 < 1332) (_hlo : 1004 < 1332) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1332 := by
  refine ⟨1297, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1333 (_h4 : 4 < 1333) (_hlo : 1004 < 1333) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1333 := by
  refine ⟨1327, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1334 (_h4 : 4 < 1334) (_hlo : 1004 < 1334) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1334 := by
  refine ⟨1297, 4, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1335 (_h4 : 4 < 1335) (_hlo : 1004 < 1335) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1335 := by
  refine ⟨1321, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1336 (_h4 : 4 < 1336) (_hlo : 1004 < 1336) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1336 := by
  refine ⟨1327, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1337 (_h4 : 4 < 1337) (_hlo : 1004 < 1337) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1337 := by
  refine ⟨1103, 1, 13, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 13 = 233 by decide]
  decide
private theorem exists_1338 (_h4 : 4 < 1338) (_hlo : 1004 < 1338) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1338 := by
  refine ⟨1303, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1339 (_h4 : 4 < 1339) (_hlo : 1004 < 1339) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1339 := by
  refine ⟨1283, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1340 (_h4 : 4 < 1340) (_hlo : 1004 < 1340) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1340 := by
  refine ⟨1303, 4, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1341 (_h4 : 4 < 1341) (_hlo : 1004 < 1341) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1341 := by
  refine ⟨1327, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1342 (_h4 : 4 < 1342) (_hlo : 1004 < 1342) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1342 := by
  refine ⟨1307, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1343 (_h4 : 4 < 1343) (_hlo : 1004 < 1343) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1343 := by
  refine ⟨1321, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1344 (_h4 : 4 < 1344) (_hlo : 1004 < 1344) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1344 := by
  refine ⟨733, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1345 (_h4 : 4 < 1345) (_hlo : 1004 < 1345) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1345 := by
  refine ⟨1289, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1346 (_h4 : 4 < 1346) (_hlo : 1004 < 1346) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1346 := by
  refine ⟨1201, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1347 (_h4 : 4 < 1347) (_hlo : 1004 < 1347) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1347 := by
  refine ⟨1291, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1348 (_h4 : 4 < 1348) (_hlo : 1004 < 1348) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1348 := by
  refine ⟨1201, 4, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1349 (_h4 : 4 < 1349) (_hlo : 1004 < 1349) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1349 := by
  refine ⟨1327, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1350 (_h4 : 4 < 1350) (_hlo : 1004 < 1350) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1350 := by
  refine ⟨739, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1351 (_h4 : 4 < 1351) (_hlo : 1004 < 1351) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1351 := by
  refine ⟨1117, 1, 13, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 13 = 233 by decide]
  decide
private theorem exists_1352 (_h4 : 4 < 1352) (_hlo : 1004 < 1352) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1352 := by
  refine ⟨739, 4, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1353 (_h4 : 4 < 1353) (_hlo : 1004 < 1353) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1353 := by
  refine ⟨1297, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1354 (_h4 : 4 < 1354) (_hlo : 1004 < 1354) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1354 := by
  refine ⟨1319, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1355 (_h4 : 4 < 1355) (_hlo : 1004 < 1355) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1355 := by
  refine ⟨977, 1, 14, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 14 = 377 by decide]
  decide
private theorem exists_1356 (_h4 : 4 < 1356) (_hlo : 1004 < 1356) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1356 := by
  refine ⟨1321, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1357 (_h4 : 4 < 1357) (_hlo : 1004 < 1357) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1357 := by
  refine ⟨1301, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1358 (_h4 : 4 < 1358) (_hlo : 1004 < 1358) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1358 := by
  refine ⟨1213, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1359 (_h4 : 4 < 1359) (_hlo : 1004 < 1359) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1359 := by
  refine ⟨1303, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1360 (_h4 : 4 < 1360) (_hlo : 1004 < 1360) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1360 := by
  refine ⟨1213, 4, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1361 (_h4 : 4 < 1361) (_hlo : 1004 < 1361) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1361 := by
  refine ⟨983, 1, 14, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 14 = 377 by decide]
  decide
private theorem exists_1362 (_h4 : 4 < 1362) (_hlo : 1004 < 1362) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1362 := by
  refine ⟨1327, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1363 (_h4 : 4 < 1363) (_hlo : 1004 < 1363) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1363 := by
  refine ⟨1361, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1364 (_h4 : 4 < 1364) (_hlo : 1004 < 1364) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1364 := by
  refine ⟨1361, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1365 (_h4 : 4 < 1365) (_hlo : 1004 < 1365) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1365 := by
  refine ⟨1361, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1366 (_h4 : 4 < 1366) (_hlo : 1004 < 1366) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1366 := by
  refine ⟨1361, 4, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1367 (_h4 : 4 < 1367) (_hlo : 1004 < 1367) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1367 := by
  refine ⟨1361, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1368 (_h4 : 4 < 1368) (_hlo : 1004 < 1368) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1368 := by
  refine ⟨1223, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1369 (_h4 : 4 < 1369) (_hlo : 1004 < 1369) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1369 := by
  refine ⟨1367, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1370 (_h4 : 4 < 1370) (_hlo : 1004 < 1370) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1370 := by
  refine ⟨1367, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1371 (_h4 : 4 < 1371) (_hlo : 1004 < 1371) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1371 := by
  refine ⟨1367, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1372 (_h4 : 4 < 1372) (_hlo : 1004 < 1372) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1372 := by
  refine ⟨761, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1373 (_h4 : 4 < 1373) (_hlo : 1004 < 1373) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1373 := by
  refine ⟨1367, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1374 (_h4 : 4 < 1374) (_hlo : 1004 < 1374) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1374 := by
  refine ⟨1229, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1375 (_h4 : 4 < 1375) (_hlo : 1004 < 1375) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1375 := by
  refine ⟨1373, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1376 (_h4 : 4 < 1376) (_hlo : 1004 < 1376) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1376 := by
  refine ⟨1373, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1377 (_h4 : 4 < 1377) (_hlo : 1004 < 1377) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1377 := by
  refine ⟨1373, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1378 (_h4 : 4 < 1378) (_hlo : 1004 < 1378) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1378 := by
  refine ⟨1373, 4, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1379 (_h4 : 4 < 1379) (_hlo : 1004 < 1379) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1379 := by
  refine ⟨1373, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1380 (_h4 : 4 < 1380) (_hlo : 1004 < 1380) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1380 := by
  refine ⟨769, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1381 (_h4 : 4 < 1381) (_hlo : 1004 < 1381) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1381 := by
  refine ⟨1367, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1382 (_h4 : 4 < 1382) (_hlo : 1004 < 1382) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1382 := by
  refine ⟨1373, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1383 (_h4 : 4 < 1383) (_hlo : 1004 < 1383) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1383 := by
  refine ⟨1381, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1384 (_h4 : 4 < 1384) (_hlo : 1004 < 1384) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1384 := by
  refine ⟨1381, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1385 (_h4 : 4 < 1385) (_hlo : 1004 < 1385) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1385 := by
  refine ⟨1381, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1386 (_h4 : 4 < 1386) (_hlo : 1004 < 1386) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1386 := by
  refine ⟨1381, 4, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1387 (_h4 : 4 < 1387) (_hlo : 1004 < 1387) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1387 := by
  refine ⟨1381, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1388 (_h4 : 4 < 1388) (_hlo : 1004 < 1388) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1388 := by
  refine ⟨1381, 5, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 5 = 5 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1389 (_h4 : 4 < 1389) (_hlo : 1004 < 1389) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1389 := by
  refine ⟨1367, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1390 (_h4 : 4 < 1390) (_hlo : 1004 < 1390) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1390 := by
  refine ⟨1381, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1391 (_h4 : 4 < 1391) (_hlo : 1004 < 1391) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1391 := by
  refine ⟨1301, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1392 (_h4 : 4 < 1392) (_hlo : 1004 < 1392) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1392 := by
  refine ⟨1381, 4, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1393 (_h4 : 4 < 1393) (_hlo : 1004 < 1393) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1393 := by
  refine ⟨1303, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1394 (_h4 : 4 < 1394) (_hlo : 1004 < 1394) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1394 := by
  refine ⟨1249, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1395 (_h4 : 4 < 1395) (_hlo : 1004 < 1395) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1395 := by
  refine ⟨1381, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1396 (_h4 : 4 < 1396) (_hlo : 1004 < 1396) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1396 := by
  refine ⟨1361, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1397 (_h4 : 4 < 1397) (_hlo : 1004 < 1397) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1397 := by
  refine ⟨1307, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1398 (_h4 : 4 < 1398) (_hlo : 1004 < 1398) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1398 := by
  refine ⟨787, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1399 (_h4 : 4 < 1399) (_hlo : 1004 < 1399) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1399 := by
  refine ⟨1021, 1, 14, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 14 = 377 by decide]
  decide
private theorem exists_1400 (_h4 : 4 < 1400) (_hlo : 1004 < 1400) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1400 := by
  refine ⟨787, 4, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1401 (_h4 : 4 < 1401) (_hlo : 1004 < 1401) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1401 := by
  refine ⟨1399, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1402 (_h4 : 4 < 1402) (_hlo : 1004 < 1402) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1402 := by
  refine ⟨1399, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1403 (_h4 : 4 < 1403) (_hlo : 1004 < 1403) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1403 := by
  refine ⟨1399, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1404 (_h4 : 4 < 1404) (_hlo : 1004 < 1404) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1404 := by
  refine ⟨1259, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1405 (_h4 : 4 < 1405) (_hlo : 1004 < 1405) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1405 := by
  refine ⟨1399, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1406 (_h4 : 4 < 1406) (_hlo : 1004 < 1406) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1406 := by
  refine ⟨1259, 4, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1407 (_h4 : 4 < 1407) (_hlo : 1004 < 1407) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1407 := by
  refine ⟨419, 1, 16, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 16 = 987 by decide]
  decide
private theorem exists_1408 (_h4 : 4 < 1408) (_hlo : 1004 < 1408) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1408 := by
  refine ⟨1399, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1409 (_h4 : 4 < 1409) (_hlo : 1004 < 1409) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1409 := by
  refine ⟨1319, 1, 11, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 11 = 89 by decide]
  decide
private theorem exists_1410 (_h4 : 4 < 1410) (_hlo : 1004 < 1410) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1410 := by
  refine ⟨1399, 4, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1411 (_h4 : 4 < 1411) (_hlo : 1004 < 1411) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1411 := by
  refine ⟨1409, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1412 (_h4 : 4 < 1412) (_hlo : 1004 < 1412) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1412 := by
  refine ⟨1409, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1413 (_h4 : 4 < 1413) (_hlo : 1004 < 1413) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1413 := by
  refine ⟨1409, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1414 (_h4 : 4 < 1414) (_hlo : 1004 < 1414) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1414 := by
  refine ⟨1409, 4, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 4 = 3 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1415 (_h4 : 4 < 1415) (_hlo : 1004 < 1415) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1415 := by
  refine ⟨1409, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1416 (_h4 : 4 < 1416) (_hlo : 1004 < 1416) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1416 := by
  refine ⟨1381, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1417 (_h4 : 4 < 1417) (_hlo : 1004 < 1417) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1417 := by
  refine ⟨1361, 1, 10, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 10 = 55 by decide]
  decide
private theorem exists_1418 (_h4 : 4 < 1418) (_hlo : 1004 < 1418) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1418 := by
  refine ⟨1409, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1419 (_h4 : 4 < 1419) (_hlo : 1004 < 1419) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1419 := by
  refine ⟨431, 1, 16, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 16 = 987 by decide]
  decide
private theorem exists_1420 (_h4 : 4 < 1420) (_hlo : 1004 < 1420) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1420 := by
  refine ⟨809, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1421 (_h4 : 4 < 1421) (_hlo : 1004 < 1421) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1421 := by
  refine ⟨1399, 1, 8, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 8 = 21 by decide]
  decide
private theorem exists_1422 (_h4 : 4 < 1422) (_hlo : 1004 < 1422) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1422 := by
  refine ⟨1277, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1423 (_h4 : 4 < 1423) (_hlo : 1004 < 1423) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1423 := by
  refine ⟨1409, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1424 (_h4 : 4 < 1424) (_hlo : 1004 < 1424) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1424 := by
  refine ⟨1279, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1425 (_h4 : 4 < 1425) (_hlo : 1004 < 1425) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1425 := by
  refine ⟨1423, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1426 (_h4 : 4 < 1426) (_hlo : 1004 < 1426) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1426 := by
  refine ⟨1423, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1427 (_h4 : 4 < 1427) (_hlo : 1004 < 1427) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1427 := by
  refine ⟨1423, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1428 (_h4 : 4 < 1428) (_hlo : 1004 < 1428) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1428 := by
  refine ⟨1283, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1429 (_h4 : 4 < 1429) (_hlo : 1004 < 1429) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1429 := by
  refine ⟨1427, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1430 (_h4 : 4 < 1430) (_hlo : 1004 < 1430) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1430 := by
  refine ⟨1427, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1431 (_h4 : 4 < 1431) (_hlo : 1004 < 1431) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1431 := by
  refine ⟨1429, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1432 (_h4 : 4 < 1432) (_hlo : 1004 < 1432) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1432 := by
  refine ⟨1429, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1433 (_h4 : 4 < 1433) (_hlo : 1004 < 1433) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1433 := by
  refine ⟨1429, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1434 (_h4 : 4 < 1434) (_hlo : 1004 < 1434) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1434 := by
  refine ⟨1399, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1435 (_h4 : 4 < 1435) (_hlo : 1004 < 1435) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1435 := by
  refine ⟨1433, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1436 (_h4 : 4 < 1436) (_hlo : 1004 < 1436) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1436 := by
  refine ⟨1433, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1437 (_h4 : 4 < 1437) (_hlo : 1004 < 1437) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1437 := by
  refine ⟨1433, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1438 (_h4 : 4 < 1438) (_hlo : 1004 < 1438) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1438 := by
  refine ⟨1429, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1439 (_h4 : 4 < 1439) (_hlo : 1004 < 1439) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1439 := by
  refine ⟨1433, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1440 (_h4 : 4 < 1440) (_hlo : 1004 < 1440) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1440 := by
  refine ⟨829, 1, 15, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 15 = 610 by decide]
  decide
private theorem exists_1441 (_h4 : 4 < 1441) (_hlo : 1004 < 1441) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1441 := by
  refine ⟨1439, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1442 (_h4 : 4 < 1442) (_hlo : 1004 < 1442) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1442 := by
  refine ⟨1439, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1443 (_h4 : 4 < 1443) (_hlo : 1004 < 1443) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1443 := by
  refine ⟨1439, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1444 (_h4 : 4 < 1444) (_hlo : 1004 < 1444) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1444 := by
  refine ⟨1409, 1, 9, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 9 = 34 by decide]
  decide
private theorem exists_1445 (_h4 : 4 < 1445) (_hlo : 1004 < 1445) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1445 := by
  refine ⟨1439, 1, 5, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 5 = 5 by decide]
  decide
private theorem exists_1446 (_h4 : 4 < 1446) (_hlo : 1004 < 1446) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1446 := by
  refine ⟨1301, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1447 (_h4 : 4 < 1447) (_hlo : 1004 < 1447) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1447 := by
  refine ⟨1433, 1, 7, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 7 = 13 by decide]
  decide
private theorem exists_1448 (_h4 : 4 < 1448) (_hlo : 1004 < 1448) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1448 := by
  refine ⟨1439, 1, 6, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 6 = 8 by decide]
  decide
private theorem exists_1449 (_h4 : 4 < 1449) (_hlo : 1004 < 1449) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1449 := by
  refine ⟨1447, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1450 (_h4 : 4 < 1450) (_hlo : 1004 < 1450) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1450 := by
  refine ⟨1447, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide
private theorem exists_1451 (_h4 : 4 < 1451) (_hlo : 1004 < 1451) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1451 := by
  refine ⟨1447, 1, 4, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 4 = 3 by decide]
  decide
private theorem exists_1452 (_h4 : 4 < 1452) (_hlo : 1004 < 1452) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1452 := by
  refine ⟨1307, 1, 12, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 12 = 144 by decide]
  decide
private theorem exists_1453 (_h4 : 4 < 1453) (_hlo : 1004 < 1453) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1453 := by
  refine ⟨1451, 1, 1, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 1 = 1 by decide]
  decide
private theorem exists_1454 (_h4 : 4 < 1454) (_hlo : 1004 < 1454) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = 1454 := by
  refine ⟨1451, 1, 3, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  rw [show Nat.fib 1 = 1 by decide]
  decide
  rw [show Nat.fib 3 = 2 by decide]
  decide

private theorem block_1305_1329 (n : ℕ) (hlo : 1305 ≤ n) (hhi : n ≤ 1329) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1305 h0 h1
  · exact exists_1306 h0 h1
  · exact exists_1307 h0 h1
  · exact exists_1308 h0 h1
  · exact exists_1309 h0 h1
  · exact exists_1310 h0 h1
  · exact exists_1311 h0 h1
  · exact exists_1312 h0 h1
  · exact exists_1313 h0 h1
  · exact exists_1314 h0 h1
  · exact exists_1315 h0 h1
  · exact exists_1316 h0 h1
  · exact exists_1317 h0 h1
  · exact exists_1318 h0 h1
  · exact exists_1319 h0 h1
  · exact exists_1320 h0 h1
  · exact exists_1321 h0 h1
  · exact exists_1322 h0 h1
  · exact exists_1323 h0 h1
  · exact exists_1324 h0 h1
  · exact exists_1325 h0 h1
  · exact exists_1326 h0 h1
  · exact exists_1327 h0 h1
  · exact exists_1328 h0 h1
  · exact exists_1329 h0 h1
private theorem block_1330_1354 (n : ℕ) (hlo : 1330 ≤ n) (hhi : n ≤ 1354) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1330 h0 h1
  · exact exists_1331 h0 h1
  · exact exists_1332 h0 h1
  · exact exists_1333 h0 h1
  · exact exists_1334 h0 h1
  · exact exists_1335 h0 h1
  · exact exists_1336 h0 h1
  · exact exists_1337 h0 h1
  · exact exists_1338 h0 h1
  · exact exists_1339 h0 h1
  · exact exists_1340 h0 h1
  · exact exists_1341 h0 h1
  · exact exists_1342 h0 h1
  · exact exists_1343 h0 h1
  · exact exists_1344 h0 h1
  · exact exists_1345 h0 h1
  · exact exists_1346 h0 h1
  · exact exists_1347 h0 h1
  · exact exists_1348 h0 h1
  · exact exists_1349 h0 h1
  · exact exists_1350 h0 h1
  · exact exists_1351 h0 h1
  · exact exists_1352 h0 h1
  · exact exists_1353 h0 h1
  · exact exists_1354 h0 h1
private theorem block_1355_1379 (n : ℕ) (hlo : 1355 ≤ n) (hhi : n ≤ 1379) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1355 h0 h1
  · exact exists_1356 h0 h1
  · exact exists_1357 h0 h1
  · exact exists_1358 h0 h1
  · exact exists_1359 h0 h1
  · exact exists_1360 h0 h1
  · exact exists_1361 h0 h1
  · exact exists_1362 h0 h1
  · exact exists_1363 h0 h1
  · exact exists_1364 h0 h1
  · exact exists_1365 h0 h1
  · exact exists_1366 h0 h1
  · exact exists_1367 h0 h1
  · exact exists_1368 h0 h1
  · exact exists_1369 h0 h1
  · exact exists_1370 h0 h1
  · exact exists_1371 h0 h1
  · exact exists_1372 h0 h1
  · exact exists_1373 h0 h1
  · exact exists_1374 h0 h1
  · exact exists_1375 h0 h1
  · exact exists_1376 h0 h1
  · exact exists_1377 h0 h1
  · exact exists_1378 h0 h1
  · exact exists_1379 h0 h1
private theorem block_1380_1404 (n : ℕ) (hlo : 1380 ≤ n) (hhi : n ≤ 1404) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1380 h0 h1
  · exact exists_1381 h0 h1
  · exact exists_1382 h0 h1
  · exact exists_1383 h0 h1
  · exact exists_1384 h0 h1
  · exact exists_1385 h0 h1
  · exact exists_1386 h0 h1
  · exact exists_1387 h0 h1
  · exact exists_1388 h0 h1
  · exact exists_1389 h0 h1
  · exact exists_1390 h0 h1
  · exact exists_1391 h0 h1
  · exact exists_1392 h0 h1
  · exact exists_1393 h0 h1
  · exact exists_1394 h0 h1
  · exact exists_1395 h0 h1
  · exact exists_1396 h0 h1
  · exact exists_1397 h0 h1
  · exact exists_1398 h0 h1
  · exact exists_1399 h0 h1
  · exact exists_1400 h0 h1
  · exact exists_1401 h0 h1
  · exact exists_1402 h0 h1
  · exact exists_1403 h0 h1
  · exact exists_1404 h0 h1
private theorem block_1405_1429 (n : ℕ) (hlo : 1405 ≤ n) (hhi : n ≤ 1429) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1405 h0 h1
  · exact exists_1406 h0 h1
  · exact exists_1407 h0 h1
  · exact exists_1408 h0 h1
  · exact exists_1409 h0 h1
  · exact exists_1410 h0 h1
  · exact exists_1411 h0 h1
  · exact exists_1412 h0 h1
  · exact exists_1413 h0 h1
  · exact exists_1414 h0 h1
  · exact exists_1415 h0 h1
  · exact exists_1416 h0 h1
  · exact exists_1417 h0 h1
  · exact exists_1418 h0 h1
  · exact exists_1419 h0 h1
  · exact exists_1420 h0 h1
  · exact exists_1421 h0 h1
  · exact exists_1422 h0 h1
  · exact exists_1423 h0 h1
  · exact exists_1424 h0 h1
  · exact exists_1425 h0 h1
  · exact exists_1426 h0 h1
  · exact exists_1427 h0 h1
  · exact exists_1428 h0 h1
  · exact exists_1429 h0 h1
private theorem block_1430_1454 (n : ℕ) (hlo : 1430 ≤ n) (hhi : n ≤ 1454) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  interval_cases n
  · exact exists_1430 h0 h1
  · exact exists_1431 h0 h1
  · exact exists_1432 h0 h1
  · exact exists_1433 h0 h1
  · exact exists_1434 h0 h1
  · exact exists_1435 h0 h1
  · exact exists_1436 h0 h1
  · exact exists_1437 h0 h1
  · exact exists_1438 h0 h1
  · exact exists_1439 h0 h1
  · exact exists_1440 h0 h1
  · exact exists_1441 h0 h1
  · exact exists_1442 h0 h1
  · exact exists_1443 h0 h1
  · exact exists_1444 h0 h1
  · exact exists_1445 h0 h1
  · exact exists_1446 h0 h1
  · exact exists_1447 h0 h1
  · exact exists_1448 h0 h1
  · exact exists_1449 h0 h1
  · exact exists_1450 h0 h1
  · exact exists_1451 h0 h1
  · exact exists_1452 h0 h1
  · exact exists_1453 h0 h1
  · exact exists_1454 h0 h1

private theorem of_range (n : ℕ) (hlo : 1305 ≤ n) (hN : n ≤ 1454) (h0 : 4 < n) (h1 : 1004 < n) :
    ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n := by
  rcases Nat.lt_or_ge n 1330 with h1330 | h1330
  · exact block_1305_1329 n hlo (Nat.lt_succ_iff.mp h1330) h0 h1
  rcases Nat.lt_or_ge n 1355 with h1355 | h1355
  · exact block_1330_1354 n h1330 (Nat.lt_succ_iff.mp h1355) h0 h1
  rcases Nat.lt_or_ge n 1380 with h1380 | h1380
  · exact block_1355_1379 n h1355 (Nat.lt_succ_iff.mp h1380) h0 h1
  rcases Nat.lt_or_ge n 1405 with h1405 | h1405
  · exact block_1380_1404 n h1380 (Nat.lt_succ_iff.mp h1405) h0 h1
  rcases Nat.lt_or_ge n 1430 with h1430 | h1430
  · exact block_1405_1429 n h1405 (Nat.lt_succ_iff.mp h1430) h0 h1
  exact block_1430_1454 n h1430 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1304 < n → n ≤ 1454 → 4 < n → 1004 < n → ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n

def H2 : Prop := ∀ n : ℕ, 1454 < n → 4 < n → 1004 < n → ∃ p a b : ℕ, p.Prime ∧ p ≠ 2 ∧ Odd (Nat.fib a) ∧ 0 < Nat.fib b ∧ p + Nat.fib a + Nat.fib b = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1305 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a144559_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1454
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a144559_R1_H2_R1_H2_R1_H2_R1
