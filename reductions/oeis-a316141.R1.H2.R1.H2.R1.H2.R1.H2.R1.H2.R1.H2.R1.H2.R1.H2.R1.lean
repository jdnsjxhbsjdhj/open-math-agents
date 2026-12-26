import OMAReductions.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a316141

/-! Threshold split for H2 of oeis-a316141.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1500 (cases in [1351, 1500]). -/

namespace OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1351 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1351 :=
  ⟨953, 3, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1352 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1352 :=
  ⟨1229, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1353 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1353 :=
  ⟨1277, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1354 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1354 :=
  ⟨1307, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1355 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1355 :=
  ⟨1279, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1356 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1356 :=
  ⟨1327, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1357 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1357 :=
  ⟨1321, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1358 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1358 :=
  ⟨1217, 4, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1359 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1359 :=
  ⟨1283, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1360 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1360 :=
  ⟨1237, 1, 10, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1361 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1361 :=
  ⟨1039, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1362 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1362 :=
  ⟨1361, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1363 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1363 :=
  ⟨1361, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1364 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1364 :=
  ⟨1361, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1365 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1365 :=
  ⟨1361, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1366 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1366 :=
  ⟨1319, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1367 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1367 :=
  ⟨1291, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1368 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1368 :=
  ⟨1367, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1369 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1369 :=
  ⟨5, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1370 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1370 :=
  ⟨1367, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1371 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1371 :=
  ⟨1367, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1372 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1372 :=
  ⟨1361, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1373 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1373 :=
  ⟨1297, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1374 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1374 :=
  ⟨1373, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1375 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1375 :=
  ⟨11, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1376 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1376 :=
  ⟨1373, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1377 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1377 :=
  ⟨1373, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1378 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1378 :=
  ⟨1367, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1379 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1379 :=
  ⟨1361, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1380 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1380 :=
  ⟨1373, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1381 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1381 :=
  ⟨17, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1382 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1382 :=
  ⟨1381, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1383 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1383 :=
  ⟨1307, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1384 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1384 :=
  ⟨1381, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1385 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1385 :=
  ⟨1381, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1386 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1386 :=
  ⟨1187, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1387 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1387 :=
  ⟨23, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1388 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1388 :=
  ⟨1381, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1389 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1389 :=
  ⟨1381, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1390 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1390 :=
  ⟨1361, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1391 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1391 :=
  ⟨1373, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1392 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1392 :=
  ⟨1381, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1393 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1393 :=
  ⟨29, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1394 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1394 :=
  ⟨1373, 4, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1395 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1395 :=
  ⟨1319, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1396 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1396 :=
  ⟨1367, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1397 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1397 :=
  ⟨1321, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1398 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1398 :=
  ⟨877, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1399 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1399 :=
  ⟨1381, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1400 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1400 :=
  ⟨1399, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1401 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1401 :=
  ⟨37, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1402 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1402 :=
  ⟨1399, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1403 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1403 :=
  ⟨1399, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1404 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1404 :=
  ⟨883, 1, 13, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1405 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1405 :=
  ⟨41, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1406 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1406 :=
  ⟨1399, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1407 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1407 :=
  ⟨43, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1408 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1408 :=
  ⟨1361, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1409 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1409 :=
  ⟨1087, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1410 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1410 :=
  ⟨1409, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1411 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1411 :=
  ⟨47, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1412 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1412 :=
  ⟨1409, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1413 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1413 :=
  ⟨1409, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1414 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1414 :=
  ⟨1367, 1, 8, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1415 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1415 :=
  ⟨1093, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1416 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1416 :=
  ⟨1409, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1417 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1417 :=
  ⟨1399, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1418 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1418 :=
  ⟨1409, 4, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1419 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1419 :=
  ⟨1097, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1420 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1420 :=
  ⟨1409, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1421 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1421 :=
  ⟨1399, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1422 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1422 :=
  ⟨1223, 1, 11, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1423 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1423 :=
  ⟨59, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1424 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1424 :=
  ⟨1423, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1425 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1425 :=
  ⟨1103, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1426 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1426 :=
  ⟨1423, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1427 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1427 :=
  ⟨1423, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1428 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1428 :=
  ⟨1427, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1429 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1429 :=
  ⟨1427, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1430 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1430 :=
  ⟨1429, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1431 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1431 :=
  ⟨1427, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1432 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1432 :=
  ⟨1429, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1433 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1433 :=
  ⟨1429, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1434 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1434 :=
  ⟨1433, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1435 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1435 :=
  ⟨71, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1436 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1436 :=
  ⟨1433, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1437 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1437 :=
  ⟨1433, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1438 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1438 :=
  ⟨1427, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1439 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1439 :=
  ⟨1117, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1440 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1440 :=
  ⟨1439, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1441 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1441 :=
  ⟨1423, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1442 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1442 :=
  ⟨1439, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1443 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1443 :=
  ⟨1439, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1444 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1444 :=
  ⟨1433, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1445 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1445 :=
  ⟨1427, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1446 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1446 :=
  ⟨1439, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1447 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1447 :=
  ⟨1429, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1448 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1448 :=
  ⟨1447, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1449 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1449 :=
  ⟨1373, 1, 9, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1450 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1450 :=
  ⟨1447, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1451 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1451 :=
  ⟨1447, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1452 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1452 :=
  ⟨1451, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1453 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1453 :=
  ⟨89, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1454 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1454 :=
  ⟨1453, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1455 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1455 :=
  ⟨1451, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1456 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1456 :=
  ⟨1453, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1457 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1457 :=
  ⟨1453, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1458 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1458 :=
  ⟨1451, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1459 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1459 :=
  ⟨1453, 3, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1460 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1460 :=
  ⟨1459, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1461 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1461 :=
  ⟨97, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1462 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1462 :=
  ⟨1459, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1463 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1463 :=
  ⟨1459, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1464 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1464 :=
  ⟨1453, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1465 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1465 :=
  ⟨1447, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1466 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1466 :=
  ⟨1459, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1467 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1467 :=
  ⟨103, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1468 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1468 :=
  ⟨1439, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1469 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1469 :=
  ⟨1451, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1470 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1470 :=
  ⟨1459, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1471 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1471 :=
  ⟨1453, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1472 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1472 :=
  ⟨1471, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1473 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1473 :=
  ⟨1151, 1, 12, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1474 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1474 :=
  ⟨1471, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1475 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1475 :=
  ⟨1471, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1476 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1476 :=
  ⟨1447, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1477 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1477 :=
  ⟨1459, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1478 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1478 :=
  ⟨1471, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1479 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1479 :=
  ⟨1471, 3, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1480 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1480 :=
  ⟨1451, 1, 7, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1481 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1481 :=
  ⟨1459, 3, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1482 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1482 :=
  ⟨1481, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1483 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1483 :=
  ⟨1481, 3, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1484 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1484 :=
  ⟨1483, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1485 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1485 :=
  ⟨1481, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1486 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1486 :=
  ⟨1483, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1487 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1487 :=
  ⟨1483, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1488 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1488 :=
  ⟨1487, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1489 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1489 :=
  ⟨1471, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1490 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1490 :=
  ⟨1489, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1491 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1491 :=
  ⟨1487, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1492 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1492 :=
  ⟨1489, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1493 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1493 :=
  ⟨1489, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1494 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1494 :=
  ⟨1493, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1495 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1495 :=
  ⟨131, 1, 15, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1496 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1496 :=
  ⟨1493, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1497 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1497 :=
  ⟨1493, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1498 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1498 :=
  ⟨1487, 1, 5, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1499 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1499 :=
  ⟨1481, 1, 6, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩
private theorem exists_1500 :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = 1500 :=
  ⟨1499, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩

private theorem block_1351_1375 (n : ℕ) (hlo : 1351 ≤ n) (hhi : n ≤ 1375) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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
    ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n := by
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

def H1 : Prop := ∀ n : ℕ, 1350 < n → n ≤ 1500 → ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

def H2 : Prop := ∀ n : ℕ, 1500 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p ≠ 2 ∧ 0 < k ∧ 0 < m ∧ p + Nat.fib k * lucas m = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1351 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1500
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a316141_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
