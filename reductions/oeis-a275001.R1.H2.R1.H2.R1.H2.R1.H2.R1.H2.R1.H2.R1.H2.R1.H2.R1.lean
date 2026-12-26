import OMAReductions.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275001.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1500 (cases in [1351, 1500]). -/

namespace OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1351 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1351 :=
  ⟨4, by norm_num, ![2, 5, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1352 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1352 :=
  ⟨5, by norm_num, ![2, 5, 11, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1353 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1353 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1354 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1354 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 11, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1355 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1355 :=
  ⟨5, by norm_num, ![2, 2, 5, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1356 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1356 :=
  ⟨4, by norm_num, ![3, 5, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1357 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1357 :=
  ⟨5, by norm_num, ![3, 5, 11, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1358 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1358 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1359 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1359 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1360 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1360 :=
  ⟨5, by norm_num, ![2, 3, 5, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1361 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1361 :=
  ⟨6, by norm_num, ![2, 3, 5, 11, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1362 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1362 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1363 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1363 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1364 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1364 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1365 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1365 :=
  ⟨5, by norm_num, ![3, 3, 5, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1366 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1366 :=
  ⟨6, by norm_num, ![3, 3, 5, 11, 19, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1367 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1367 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1368 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1368 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1369 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1369 :=
  ⟨1, by norm_num, ![37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1370 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1370 :=
  ⟨2, by norm_num, ![23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1371 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1371 :=
  ⟨3, by norm_num, ![7, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1372 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1372 :=
  ⟨4, by norm_num, ![5, 5, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1373 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1373 :=
  ⟨2, by norm_num, ![2, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1374 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1374 :=
  ⟨3, by norm_num, ![2, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1375 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1375 :=
  ⟨4, by norm_num, ![2, 7, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1376 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1376 :=
  ⟨5, by norm_num, ![2, 5, 5, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1377 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1377 :=
  ⟨3, by norm_num, ![2, 2, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1378 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1378 :=
  ⟨2, by norm_num, ![3, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1379 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1379 :=
  ⟨3, by norm_num, ![3, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1380 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1380 :=
  ⟨4, by norm_num, ![3, 7, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1381 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1381 :=
  ⟨4, by norm_num, ![2, 2, 2, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1382 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1382 :=
  ⟨3, by norm_num, ![2, 3, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1383 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1383 :=
  ⟨4, by norm_num, ![2, 3, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1384 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1384 :=
  ⟨5, by norm_num, ![2, 3, 7, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1385 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1385 :=
  ⟨5, by norm_num, ![2, 2, 2, 2, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1386 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1386 :=
  ⟨4, by norm_num, ![2, 2, 3, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1387 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1387 :=
  ⟨3, by norm_num, ![3, 3, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1388 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1388 :=
  ⟨4, by norm_num, ![3, 3, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1389 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1389 :=
  ⟨5, by norm_num, ![3, 3, 7, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1390 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1390 :=
  ⟨5, by norm_num, ![2, 2, 2, 3, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1391 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1391 :=
  ⟨4, by norm_num, ![2, 3, 3, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1392 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1392 :=
  ⟨5, by norm_num, ![2, 3, 3, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1393 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1393 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 19, 31], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1394 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1394 :=
  ⟨2, by norm_num, ![5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1395 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1395 :=
  ⟨3, by norm_num, ![5, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1396 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1396 :=
  ⟨4, by norm_num, ![3, 3, 3, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1397 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1397 :=
  ⟨5, by norm_num, ![3, 3, 3, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1398 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1398 :=
  ⟨3, by norm_num, ![2, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1399 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1399 :=
  ⟨4, by norm_num, ![2, 5, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1400 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1400 :=
  ⟨5, by norm_num, ![2, 3, 3, 3, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1401 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1401 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1402 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1402 :=
  ⟨4, by norm_num, ![2, 2, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1403 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1403 :=
  ⟨3, by norm_num, ![3, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1404 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1404 :=
  ⟨4, by norm_num, ![3, 5, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1405 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1405 :=
  ⟨5, by norm_num, ![3, 3, 3, 3, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1406 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1406 :=
  ⟨5, by norm_num, ![2, 2, 2, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1407 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1407 :=
  ⟨4, by norm_num, ![2, 3, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1408 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1408 :=
  ⟨5, by norm_num, ![2, 3, 5, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1409 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1409 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 3, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1410 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1410 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1411 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1411 :=
  ⟨5, by norm_num, ![2, 2, 3, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1412 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1412 :=
  ⟨4, by norm_num, ![3, 3, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1413 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1413 :=
  ⟨5, by norm_num, ![3, 3, 5, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1414 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1414 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 3, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1415 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1415 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1416 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1416 :=
  ⟨5, by norm_num, ![2, 3, 3, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1417 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1417 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1418 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1418 :=
  ⟨2, by norm_num, ![7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1419 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1419 :=
  ⟨3, by norm_num, ![5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1420 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1420 :=
  ⟨4, by norm_num, ![5, 5, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1421 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1421 :=
  ⟨5, by norm_num, ![3, 3, 3, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1422 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1422 :=
  ⟨3, by norm_num, ![2, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1423 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1423 :=
  ⟨4, by norm_num, ![2, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1424 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1424 :=
  ⟨5, by norm_num, ![2, 5, 5, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1425 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1425 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1426 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1426 :=
  ⟨4, by norm_num, ![2, 2, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1427 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1427 :=
  ⟨3, by norm_num, ![3, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1428 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1428 :=
  ⟨4, by norm_num, ![3, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1429 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1429 :=
  ⟨5, by norm_num, ![3, 5, 5, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1430 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1430 :=
  ⟨5, by norm_num, ![2, 2, 2, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1431 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1431 :=
  ⟨4, by norm_num, ![2, 3, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1432 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1432 :=
  ⟨5, by norm_num, ![2, 3, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1433 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1433 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1434 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1434 :=
  ⟨6, by norm_num, ![2, 2, 2, 2, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1435 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1435 :=
  ⟨5, by norm_num, ![2, 2, 3, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1436 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1436 :=
  ⟨4, by norm_num, ![3, 3, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1437 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1437 :=
  ⟨5, by norm_num, ![3, 3, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1438 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1438 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1439 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1439 :=
  ⟨6, by norm_num, ![2, 2, 2, 3, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1440 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1440 :=
  ⟨5, by norm_num, ![2, 3, 3, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1441 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1441 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1442 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1442 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1443 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1443 :=
  ⟨3, by norm_num, ![5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1444 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1444 :=
  ⟨4, by norm_num, ![5, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1445 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1445 :=
  ⟨5, by norm_num, ![3, 3, 3, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1446 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1446 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1447 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1447 :=
  ⟨4, by norm_num, ![2, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1448 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1448 :=
  ⟨5, by norm_num, ![2, 5, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1449 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1449 :=
  ⟨6, by norm_num, ![2, 3, 3, 3, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1450 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1450 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1451 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1451 :=
  ⟨5, by norm_num, ![2, 2, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1452 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1452 :=
  ⟨4, by norm_num, ![3, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1453 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1453 :=
  ⟨5, by norm_num, ![3, 5, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1454 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1454 :=
  ⟨6, by norm_num, ![3, 3, 3, 3, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1455 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1455 :=
  ⟨6, by norm_num, ![2, 2, 2, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1456 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1456 :=
  ⟨5, by norm_num, ![2, 3, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1457 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1457 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1458 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1458 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 3, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1459 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1459 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1460 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1460 :=
  ⟨6, by norm_num, ![2, 2, 3, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1461 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1461 :=
  ⟨5, by norm_num, ![3, 3, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1462 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1462 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1463 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1463 :=
  ⟨7, by norm_num, ![3, 3, 3, 3, 3, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1464 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1464 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1465 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1465 :=
  ⟨6, by norm_num, ![2, 3, 3, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1466 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1466 :=
  ⟨7, by norm_num, ![2, 3, 3, 5, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1467 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1467 :=
  ⟨3, by norm_num, ![7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1468 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1468 :=
  ⟨4, by norm_num, ![5, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1469 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1469 :=
  ⟨5, by norm_num, ![5, 5, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1470 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1470 :=
  ⟨6, by norm_num, ![3, 3, 3, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1471 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1471 :=
  ⟨4, by norm_num, ![2, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1472 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1472 :=
  ⟨5, by norm_num, ![2, 5, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1473 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1473 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1474 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1474 :=
  ⟨7, by norm_num, ![2, 3, 3, 3, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1475 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1475 :=
  ⟨5, by norm_num, ![2, 2, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1476 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1476 :=
  ⟨4, by norm_num, ![3, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1477 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1477 :=
  ⟨5, by norm_num, ![3, 5, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1478 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1478 :=
  ⟨6, by norm_num, ![3, 5, 5, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1479 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1479 :=
  ⟨6, by norm_num, ![2, 2, 2, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1480 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1480 :=
  ⟨5, by norm_num, ![2, 3, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1481 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1481 :=
  ⟨6, by norm_num, ![2, 3, 5, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1482 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1482 :=
  ⟨7, by norm_num, ![2, 3, 5, 5, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1483 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1483 :=
  ⟨7, by norm_num, ![2, 2, 2, 2, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1484 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1484 :=
  ⟨6, by norm_num, ![2, 2, 3, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1485 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1485 :=
  ⟨5, by norm_num, ![3, 3, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1486 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1486 :=
  ⟨6, by norm_num, ![3, 3, 5, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1487 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1487 :=
  ⟨7, by norm_num, ![3, 3, 5, 5, 5, 5, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1488 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1488 :=
  ⟨7, by norm_num, ![2, 2, 2, 3, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1489 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1489 :=
  ⟨6, by norm_num, ![2, 3, 3, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1490 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1490 :=
  ⟨2, by norm_num, ![11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1491 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1491 :=
  ⟨3, by norm_num, ![11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1492 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1492 :=
  ⟨4, by norm_num, ![5, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1493 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1493 :=
  ⟨5, by norm_num, ![5, 5, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1494 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1494 :=
  ⟨3, by norm_num, ![2, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1495 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1495 :=
  ⟨4, by norm_num, ![2, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1496 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1496 :=
  ⟨5, by norm_num, ![2, 5, 7, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1497 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1497 :=
  ⟨6, by norm_num, ![2, 5, 5, 5, 7, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1498 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1498 :=
  ⟨4, by norm_num, ![2, 2, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1499 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1499 :=
  ⟨3, by norm_num, ![3, 11, 37], by decide, by simp [Fin.sum_univ_succ]⟩
private theorem exists_1500 :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = 1500 :=
  ⟨4, by norm_num, ![3, 11, 23, 29], by decide, by simp [Fin.sum_univ_succ]⟩

private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
private theorem block_1376_1400 (n : ℕ) (hlo : 1376 ≤ n) (hhi : n ≤ 1400) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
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
private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_1451
  · exact exists_1452
  · exact exists_1453
  · exact exists_1454
  · exact exists_1455
  · exact exists_1456
  · exact exists_1457
  · exact exists_1458
  · exact exists_1459
  · exact exists_1460
  · exact exists_1461
  · exact exists_1462
  · exact exists_1463
  · exact exists_1464
  · exact exists_1465
  · exact exists_1466
  · exact exists_1467
  · exact exists_1468
  · exact exists_1469
  · exact exists_1470
  · exact exists_1471
  · exact exists_1472
  · exact exists_1473
  · exact exists_1474
  · exact exists_1475
private theorem block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  interval_cases n
  · exact exists_1476
  · exact exists_1477
  · exact exists_1478
  · exact exists_1479
  · exact exists_1480
  · exact exists_1481
  · exact exists_1482
  · exact exists_1483
  · exact exists_1484
  · exact exists_1485
  · exact exists_1486
  · exact exists_1487
  · exact exists_1488
  · exact exists_1489
  · exact exists_1490
  · exact exists_1491
  · exact exists_1492
  · exact exists_1493
  · exact exists_1494
  · exact exists_1495
  · exact exists_1496
  · exact exists_1497
  · exact exists_1498
  · exact exists_1499
  · exact exists_1500

private theorem of_range (n : ℕ) (hlo : 1351 ≤ n) (hN : n ≤ 1500) :
    ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n := by
  rcases Nat.lt_or_ge n 1376 with h1376 | h1376
  · exact block_1351_1375 n hlo (Nat.lt_succ_iff.mp h1376)
  rcases Nat.lt_or_ge n 1401 with h1401 | h1401
  · exact block_1376_1400 n h1376 (Nat.lt_succ_iff.mp h1401)
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact block_1401_1425 n h1401 (Nat.lt_succ_iff.mp h1426)
  rcases Nat.lt_or_ge n 1451 with h1451 | h1451
  · exact block_1426_1450 n h1426 (Nat.lt_succ_iff.mp h1451)
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact block_1451_1475 n h1451 (Nat.lt_succ_iff.mp h1476)
  exact block_1476_1500 n h1476 hN

def H1 : Prop := ∀ n : ℕ, 1350 < n → n ≤ 1500 → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 1500 < n → ∃ k : ℕ, k ≤ 8 ∧ ∃ p : Fin k → ℕ, (∀ i, (p i).Prime) ∧ ∑ i, p i ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1351 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1500
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a275001_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
