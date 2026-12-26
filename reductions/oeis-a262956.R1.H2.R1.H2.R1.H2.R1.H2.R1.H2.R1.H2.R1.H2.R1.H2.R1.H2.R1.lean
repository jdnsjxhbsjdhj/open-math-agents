import OMAReductions.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262956.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1520 (cases in [1371, 1520]). -/

namespace OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1371 : ∃ x w y : ℕ, 0 < y ∧ (1371 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1371 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1372 : ∃ x w y : ℕ, 0 < y ∧ (1372 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1372 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1373 : ∃ x w y : ℕ, 0 < y ∧ (1373 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1373 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1374 : ∃ x w y : ℕ, 0 < y ∧ (1374 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1374 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1375 : ∃ x w y : ℕ, 0 < y ∧ (1375 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1375 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1376 : ∃ x w y : ℕ, 0 < y ∧ (1376 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1376 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1377 : ∃ x w y : ℕ, 0 < y ∧ (1377 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1377 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 35, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1378 : ∃ x w y : ℕ, 0 < y ∧ (1378 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1378 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1379 : ∃ x w y : ℕ, 0 < y ∧ (1379 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1379 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1380 : ∃ x w y : ℕ, 0 < y ∧ (1380 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1380 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1381 : ∃ x w y : ℕ, 0 < y ∧ (1381 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1381 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 33, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1382 : ∃ x w y : ℕ, 0 < y ∧ (1382 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1382 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 2, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1383 : ∃ x w y : ℕ, 0 < y ∧ (1383 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1383 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 2, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1384 : ∃ x w y : ℕ, 0 < y ∧ (1384 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1384 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1385 : ∃ x w y : ℕ, 0 < y ∧ (1385 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1385 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1386 : ∃ x w y : ℕ, 0 < y ∧ (1386 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1386 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 37, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1387 : ∃ x w y : ℕ, 0 < y ∧ (1387 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1387 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1388 : ∃ x w y : ℕ, 0 < y ∧ (1388 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1388 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1389 : ∃ x w y : ℕ, 0 < y ∧ (1389 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1389 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1390 : ∃ x w y : ℕ, 0 < y ∧ (1390 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1390 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1391 : ∃ x w y : ℕ, 0 < y ∧ (1391 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1391 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1392 : ∃ x w y : ℕ, 0 < y ∧ (1392 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1392 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 36, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1393 : ∃ x w y : ℕ, 0 < y ∧ (1393 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1393 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 31, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1394 : ∃ x w y : ℕ, 0 < y ∧ (1394 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1394 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 13, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1395 : ∃ x w y : ℕ, 0 < y ∧ (1395 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1395 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1396 : ∃ x w y : ℕ, 0 < y ∧ (1396 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1396 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1397 : ∃ x w y : ℕ, 0 < y ∧ (1397 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1397 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1398 : ∃ x w y : ℕ, 0 < y ∧ (1398 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1398 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1399 : ∃ x w y : ℕ, 0 < y ∧ (1399 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1399 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 27, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1400 : ∃ x w y : ℕ, 0 < y ∧ (1400 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1400 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 37, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1401 : ∃ x w y : ℕ, 0 < y ∧ (1401 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1401 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1402 : ∃ x w y : ℕ, 0 < y ∧ (1402 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1402 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1403 : ∃ x w y : ℕ, 0 < y ∧ (1403 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1403 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 5, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1404 : ∃ x w y : ℕ, 0 < y ∧ (1404 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1404 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 5, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1405 : ∃ x w y : ℕ, 0 < y ∧ (1405 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1405 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1406 : ∃ x w y : ℕ, 0 < y ∧ (1406 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1406 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1407 : ∃ x w y : ℕ, 0 < y ∧ (1407 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1407 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 9, 51, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1408 : ∃ x w y : ℕ, 0 < y ∧ (1408 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1408 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 9, 51, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1409 : ∃ x w y : ℕ, 0 < y ∧ (1409 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1409 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1410 : ∃ x w y : ℕ, 0 < y ∧ (1410 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1410 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1411 : ∃ x w y : ℕ, 0 < y ∧ (1411 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1411 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 27, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1412 : ∃ x w y : ℕ, 0 < y ∧ (1412 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1412 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 35, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1413 : ∃ x w y : ℕ, 0 < y ∧ (1413 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1413 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 37, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1414 : ∃ x w y : ℕ, 0 < y ∧ (1414 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1414 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1415 : ∃ x w y : ℕ, 0 < y ∧ (1415 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1415 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1416 : ∃ x w y : ℕ, 0 < y ∧ (1416 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1416 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1417 : ∃ x w y : ℕ, 0 < y ∧ (1417 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1417 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1418 : ∃ x w y : ℕ, 0 < y ∧ (1418 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1418 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1419 : ∃ x w y : ℕ, 0 < y ∧ (1419 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1419 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 12, 50, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1420 : ∃ x w y : ℕ, 0 < y ∧ (1420 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1420 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 12, 50, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1421 : ∃ x w y : ℕ, 0 < y ∧ (1421 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1421 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 14, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1422 : ∃ x w y : ℕ, 0 < y ∧ (1422 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1422 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 14, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1423 : ∃ x w y : ℕ, 0 < y ∧ (1423 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1423 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 9, 51, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1424 : ∃ x w y : ℕ, 0 < y ∧ (1424 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1424 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1425 : ∃ x w y : ℕ, 0 < y ∧ (1425 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1425 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1426 : ∃ x w y : ℕ, 0 < y ∧ (1426 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1426 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1427 : ∃ x w y : ℕ, 0 < y ∧ (1427 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1427 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 7, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1428 : ∃ x w y : ℕ, 0 < y ∧ (1428 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1428 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1429 : ∃ x w y : ℕ, 0 < y ∧ (1429 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1429 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 30, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1430 : ∃ x w y : ℕ, 0 < y ∧ (1430 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1430 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1431 : ∃ x w y : ℕ, 0 < y ∧ (1431 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1431 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 44, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1432 : ∃ x w y : ℕ, 0 < y ∧ (1432 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1432 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1433 : ∃ x w y : ℕ, 0 < y ∧ (1433 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1433 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1434 : ∃ x w y : ℕ, 0 < y ∧ (1434 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1434 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 15, 47, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1435 : ∃ x w y : ℕ, 0 < y ∧ (1435 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1435 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1436 : ∃ x w y : ℕ, 0 < y ∧ (1436 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1436 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1437 : ∃ x w y : ℕ, 0 < y ∧ (1437 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1437 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1438 : ∃ x w y : ℕ, 0 < y ∧ (1438 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1438 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 24, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1439 : ∃ x w y : ℕ, 0 < y ∧ (1439 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1439 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 26, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1440 : ∃ x w y : ℕ, 0 < y ∧ (1440 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1440 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1441 : ∃ x w y : ℕ, 0 < y ∧ (1441 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1441 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1442 : ∃ x w y : ℕ, 0 < y ∧ (1442 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1442 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1443 : ∃ x w y : ℕ, 0 < y ∧ (1443 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1443 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 19, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1444 : ∃ x w y : ℕ, 0 < y ∧ (1444 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1444 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 13, 50, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1445 : ∃ x w y : ℕ, 0 < y ∧ (1445 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1445 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1446 : ∃ x w y : ℕ, 0 < y ∧ (1446 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1446 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1447 : ∃ x w y : ℕ, 0 < y ∧ (1447 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1447 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1448 : ∃ x w y : ℕ, 0 < y ∧ (1448 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1448 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1449 : ∃ x w y : ℕ, 0 < y ∧ (1449 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1449 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1450 : ∃ x w y : ℕ, 0 < y ∧ (1450 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1450 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1451 : ∃ x w y : ℕ, 0 < y ∧ (1451 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1451 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1452 : ∃ x w y : ℕ, 0 < y ∧ (1452 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1452 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 47, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1453 : ∃ x w y : ℕ, 0 < y ∧ (1453 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1453 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 18, 47, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1454 : ∃ x w y : ℕ, 0 < y ∧ (1454 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1454 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1455 : ∃ x w y : ℕ, 0 < y ∧ (1455 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1455 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1456 : ∃ x w y : ℕ, 0 < y ∧ (1456 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1456 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1457 : ∃ x w y : ℕ, 0 < y ∧ (1457 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1457 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1458 : ∃ x w y : ℕ, 0 < y ∧ (1458 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1458 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1459 : ∃ x w y : ℕ, 0 < y ∧ (1459 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1459 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1460 : ∃ x w y : ℕ, 0 < y ∧ (1460 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1460 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1461 : ∃ x w y : ℕ, 0 < y ∧ (1461 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1461 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1462 : ∃ x w y : ℕ, 0 < y ∧ (1462 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1462 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 30, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1463 : ∃ x w y : ℕ, 0 < y ∧ (1463 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1463 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 38, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1464 : ∃ x w y : ℕ, 0 < y ∧ (1464 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1464 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 28, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1465 : ∃ x w y : ℕ, 0 < y ∧ (1465 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1465 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1466 : ∃ x w y : ℕ, 0 < y ∧ (1466 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1466 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1467 : ∃ x w y : ℕ, 0 < y ∧ (1467 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1467 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1468 : ∃ x w y : ℕ, 0 < y ∧ (1468 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1468 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1469 : ∃ x w y : ℕ, 0 < y ∧ (1469 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1469 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 29, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1470 : ∃ x w y : ℕ, 0 < y ∧ (1470 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1470 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1471 : ∃ x w y : ℕ, 0 < y ∧ (1471 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1471 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1472 : ∃ x w y : ℕ, 0 < y ∧ (1472 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1472 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1473 : ∃ x w y : ℕ, 0 < y ∧ (1473 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1473 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1474 : ∃ x w y : ℕ, 0 < y ∧ (1474 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1474 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1475 : ∃ x w y : ℕ, 0 < y ∧ (1475 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1475 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1476 : ∃ x w y : ℕ, 0 < y ∧ (1476 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1476 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 45, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1477 : ∃ x w y : ℕ, 0 < y ∧ (1477 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1477 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 21, 45, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1478 : ∃ x w y : ℕ, 0 < y ∧ (1478 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1478 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1479 : ∃ x w y : ℕ, 0 < y ∧ (1479 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1479 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1480 : ∃ x w y : ℕ, 0 < y ∧ (1480 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1480 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1481 : ∃ x w y : ℕ, 0 < y ∧ (1481 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1481 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1482 : ∃ x w y : ℕ, 0 < y ∧ (1482 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1482 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1483 : ∃ x w y : ℕ, 0 < y ∧ (1483 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1483 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 36, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1484 : ∃ x w y : ℕ, 0 < y ∧ (1484 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1484 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 5, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1485 : ∃ x w y : ℕ, 0 < y ∧ (1485 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1485 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 0, 54, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1486 : ∃ x w y : ℕ, 0 < y ∧ (1486 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1486 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1487 : ∃ x w y : ℕ, 0 < y ∧ (1487 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1487 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1488 : ∃ x w y : ℕ, 0 < y ∧ (1488 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1488 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 28, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1489 : ∃ x w y : ℕ, 0 < y ∧ (1489 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1489 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1490 : ∃ x w y : ℕ, 0 < y ∧ (1490 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1490 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1491 : ∃ x w y : ℕ, 0 < y ∧ (1491 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1491 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 23, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1492 : ∃ x w y : ℕ, 0 < y ∧ (1492 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1492 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 21, 45, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1493 : ∃ x w y : ℕ, 0 < y ∧ (1493 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1493 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 31, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1494 : ∃ x w y : ℕ, 0 < y ∧ (1494 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1494 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 3, 54, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1495 : ∃ x w y : ℕ, 0 < y ∧ (1495 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1495 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1496 : ∃ x w y : ℕ, 0 < y ∧ (1496 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1496 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1497 : ∃ x w y : ℕ, 0 < y ∧ (1497 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1497 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1498 : ∃ x w y : ℕ, 0 < y ∧ (1498 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1498 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 26, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1499 : ∃ x w y : ℕ, 0 < y ∧ (1499 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1499 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1500 : ∃ x w y : ℕ, 0 < y ∧ (1500 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1500 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 18, 48, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1501 : ∃ x w y : ℕ, 0 < y ∧ (1501 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1501 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1502 : ∃ x w y : ℕ, 0 < y ∧ (1502 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1502 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 35, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1503 : ∃ x w y : ℕ, 0 < y ∧ (1503 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1503 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 28, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1504 : ∃ x w y : ℕ, 0 < y ∧ (1504 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1504 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 16, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1505 : ∃ x w y : ℕ, 0 < y ∧ (1505 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1505 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1506 : ∃ x w y : ℕ, 0 < y ∧ (1506 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1506 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1507 : ∃ x w y : ℕ, 0 < y ∧ (1507 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1507 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1508 : ∃ x w y : ℕ, 0 < y ∧ (1508 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1508 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1509 : ∃ x w y : ℕ, 0 < y ∧ (1509 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1509 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1510 : ∃ x w y : ℕ, 0 < y ∧ (1510 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1510 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1511 : ∃ x w y : ℕ, 0 < y ∧ (1511 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1511 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1512 : ∃ x w y : ℕ, 0 < y ∧ (1512 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1512 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 9, 53, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1513 : ∃ x w y : ℕ, 0 < y ∧ (1513 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1513 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 9, 53, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1514 : ∃ x w y : ℕ, 0 < y ∧ (1514 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1514 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 17, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1515 : ∃ x w y : ℕ, 0 < y ∧ (1515 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1515 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 17, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1516 : ∃ x w y : ℕ, 0 < y ∧ (1516 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1516 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 18, 48, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1517 : ∃ x w y : ℕ, 0 < y ∧ (1517 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1517 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 35, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1518 : ∃ x w y : ℕ, 0 < y ∧ (1518 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1518 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 24, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1519 : ∃ x w y : ℕ, 0 < y ∧ (1519 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1519 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 44, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1520 : ∃ x w y : ℕ, 0 < y ∧ (1520 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1520 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 31, by norm_num, Or.inl (by norm_num)⟩

private theorem block_1371_1395 (n : ℕ) (hlo : 1371 ≤ n) (hhi : n ≤ 1395) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1371
  · exact exists_1372
  · exact exists_1373
  · exact exists_1374
  · exact exists_1375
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
private theorem block_1396_1420 (n : ℕ) (hlo : 1396 ≤ n) (hhi : n ≤ 1420) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1396
  · exact exists_1397
  · exact exists_1398
  · exact exists_1399
  · exact exists_1400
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
private theorem block_1421_1445 (n : ℕ) (hlo : 1421 ≤ n) (hhi : n ≤ 1445) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1421
  · exact exists_1422
  · exact exists_1423
  · exact exists_1424
  · exact exists_1425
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
private theorem block_1446_1470 (n : ℕ) (hlo : 1446 ≤ n) (hhi : n ≤ 1470) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1446
  · exact exists_1447
  · exact exists_1448
  · exact exists_1449
  · exact exists_1450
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
private theorem block_1471_1495 (n : ℕ) (hlo : 1471 ≤ n) (hhi : n ≤ 1495) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1471
  · exact exists_1472
  · exact exists_1473
  · exact exists_1474
  · exact exists_1475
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
private theorem block_1496_1520 (n : ℕ) (hlo : 1496 ≤ n) (hhi : n ≤ 1520) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1496
  · exact exists_1497
  · exact exists_1498
  · exact exists_1499
  · exact exists_1500
  · exact exists_1501
  · exact exists_1502
  · exact exists_1503
  · exact exists_1504
  · exact exists_1505
  · exact exists_1506
  · exact exists_1507
  · exact exists_1508
  · exact exists_1509
  · exact exists_1510
  · exact exists_1511
  · exact exists_1512
  · exact exists_1513
  · exact exists_1514
  · exact exists_1515
  · exact exists_1516
  · exact exists_1517
  · exact exists_1518
  · exact exists_1519
  · exact exists_1520

private theorem of_range (n : ℕ) (hlo : 1371 ≤ n) (hN : n ≤ 1520) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  rcases Nat.lt_or_ge n 1396 with h1396 | h1396
  · exact block_1371_1395 n hlo (Nat.lt_succ_iff.mp h1396) h0
  rcases Nat.lt_or_ge n 1421 with h1421 | h1421
  · exact block_1396_1420 n h1396 (Nat.lt_succ_iff.mp h1421) h0
  rcases Nat.lt_or_ge n 1446 with h1446 | h1446
  · exact block_1421_1445 n h1421 (Nat.lt_succ_iff.mp h1446) h0
  rcases Nat.lt_or_ge n 1471 with h1471 | h1471
  · exact block_1446_1470 n h1446 (Nat.lt_succ_iff.mp h1471) h0
  rcases Nat.lt_or_ge n 1496 with h1496 | h1496
  · exact block_1471_1495 n h1471 (Nat.lt_succ_iff.mp h1496) h0
  exact block_1496_1520 n h1496 hN h0

def H1 : Prop := ∀ n : ℕ, 1370 < n → n ≤ 1520 → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

def H2 : Prop := ∀ n : ℕ, 1520 < n → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1371 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1520
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
