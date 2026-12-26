import OMAReductions.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a275656.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1550 (cases in [1401, 1550]). -/

namespace OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1401 (h0 : 0 < 1401) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1401 :=
  ⟨0, 2, 10, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1402 (h0 : 0 < 1402) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1402 :=
  ⟨0, 4, 4, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1403 (h0 : 0 < 1403) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1403 :=
  ⟨0, 0, 21, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1404 (h0 : 0 < 1404) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1404 :=
  ⟨0, 1, 21, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1405 (h0 : 0 < 1405) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1405 :=
  ⟨1, 2, 2, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1406 (h0 : 0 < 1406) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1406 :=
  ⟨0, 0, 6, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1407 (h0 : 0 < 1407) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1407 :=
  ⟨0, 1, 6, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1408 (h0 : 0 < 1408) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1408 :=
  ⟨3, 1, 2, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1409 (h0 : 0 < 1409) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1409 :=
  ⟨0, 16, 24, 24, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1410 (h0 : 0 < 1410) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1410 :=
  ⟨0, 0, 25, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1411 (h0 : 0 < 1411) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1411 :=
  ⟨0, 1, 25, 28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1412 (h0 : 0 < 1412) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1412 :=
  ⟨0, 3, 21, 31, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1413 (h0 : 0 < 1413) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1413 :=
  ⟨0, 0, 16, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1414 (h0 : 0 < 1414) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1414 :=
  ⟨0, 0, 18, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1415 (h0 : 0 < 1415) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1415 :=
  ⟨0, 1, 18, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1416 (h0 : 0 < 1416) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1416 :=
  ⟨1, 0, 8, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1417 (h0 : 0 < 1417) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1417 :=
  ⟨0, 2, 16, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1418 (h0 : 0 < 1418) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1418 :=
  ⟨0, 0, 11, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1419 (h0 : 0 < 1419) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1419 :=
  ⟨0, 0, 7, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1420 (h0 : 0 < 1420) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1420 :=
  ⟨0, 1, 7, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1421 (h0 : 0 < 1421) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1421 :=
  ⟨0, 6, 22, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1422 (h0 : 0 < 1422) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1422 :=
  ⟨0, 0, 14, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1423 (h0 : 0 < 1423) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1423 :=
  ⟨0, 1, 14, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1424 (h0 : 0 < 1424) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1424 :=
  ⟨1, 3, 11, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1425 (h0 : 0 < 1425) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1425 :=
  ⟨0, 0, 20, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1426 (h0 : 0 < 1426) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1426 :=
  ⟨0, 1, 20, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1427 (h0 : 0 < 1427) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1427 :=
  ⟨0, 3, 11, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1428 (h0 : 0 < 1428) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1428 :=
  ⟨0, 3, 7, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1429 (h0 : 0 < 1429) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1429 :=
  ⟨0, 2, 20, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1430 (h0 : 0 < 1430) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1430 :=
  ⟨0, 0, 23, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1431 (h0 : 0 < 1431) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1431 :=
  ⟨0, 1, 23, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1432 (h0 : 0 < 1432) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1432 :=
  ⟨1, 1, 10, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1433 (h0 : 0 < 1433) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1433 :=
  ⟨0, 6, 10, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1434 (h0 : 0 < 1434) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1434 :=
  ⟨0, 0, 8, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1435 (h0 : 0 < 1435) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1435 :=
  ⟨0, 1, 8, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1436 (h0 : 0 < 1436) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1436 :=
  ⟨0, 9, 25, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1437 (h0 : 0 < 1437) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1437 :=
  ⟨1, 0, 4, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1438 (h0 : 0 < 1438) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1438 :=
  ⟨0, 2, 8, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1439 (h0 : 0 < 1439) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1439 :=
  ⟨0, 3, 23, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1440 (h0 : 0 < 1440) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1440 :=
  ⟨2, 0, 5, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1441 (h0 : 0 < 1441) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1441 :=
  ⟨0, 0, 12, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1442 (h0 : 0 < 1442) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1442 :=
  ⟨0, 1, 12, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1443 (h0 : 0 < 1443) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1443 :=
  ⟨0, 3, 8, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1444 (h0 : 0 < 1444) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1444 :=
  ⟨0, 5, 7, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1445 (h0 : 0 < 1445) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1445 :=
  ⟨0, 0, 0, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1446 (h0 : 0 < 1446) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1446 :=
  ⟨0, 0, 1, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1447 (h0 : 0 < 1447) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1447 :=
  ⟨0, 1, 1, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1448 (h0 : 0 < 1448) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1448 :=
  ⟨1, 0, 0, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1449 (h0 : 0 < 1449) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1449 :=
  ⟨0, 0, 2, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1450 (h0 : 0 < 1450) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1450 :=
  ⟨0, 1, 2, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1451 (h0 : 0 < 1451) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1451 :=
  ⟨0, 0, 9, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 (h0 : 0 < 1452) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1452 :=
  ⟨0, 1, 9, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 (h0 : 0 < 1453) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1453 :=
  ⟨0, 2, 2, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 (h0 : 0 < 1454) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1454 :=
  ⟨0, 0, 3, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 (h0 : 0 < 1455) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1455 :=
  ⟨0, 1, 3, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 (h0 : 0 < 1456) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1456 :=
  ⟨1, 1, 1, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 (h0 : 0 < 1457) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1457 :=
  ⟨0, 4, 12, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 (h0 : 0 < 1458) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1458 :=
  ⟨0, 2, 3, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 (h0 : 0 < 1459) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1459 :=
  ⟨0, 0, 27, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 (h0 : 0 < 1460) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1460 :=
  ⟨0, 1, 27, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 (h0 : 0 < 1461) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1461 :=
  ⟨0, 0, 4, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 (h0 : 0 < 1462) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1462 :=
  ⟨0, 1, 4, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 (h0 : 0 < 1463) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1463 :=
  ⟨0, 2, 27, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 (h0 : 0 < 1464) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1464 :=
  ⟨1, 0, 2, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 (h0 : 0 < 1465) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1465 :=
  ⟨0, 2, 4, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 (h0 : 0 < 1466) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1466 :=
  ⟨0, 0, 13, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 (h0 : 0 < 1467) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1467 :=
  ⟨0, 0, 25, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 (h0 : 0 < 1468) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1468 :=
  ⟨0, 1, 25, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 (h0 : 0 < 1469) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1469 :=
  ⟨1, 0, 16, 21, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 (h0 : 0 < 1470) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1470 :=
  ⟨0, 0, 5, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 (h0 : 0 < 1471) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1471 :=
  ⟨0, 1, 5, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 (h0 : 0 < 1472) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1472 :=
  ⟨2, 1, 3, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 (h0 : 0 < 1473) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1473 :=
  ⟨1, 0, 5, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 (h0 : 0 < 1474) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1474 :=
  ⟨0, 2, 5, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 (h0 : 0 < 1475) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1475 :=
  ⟨0, 3, 13, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 (h0 : 0 < 1476) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1476 :=
  ⟨0, 3, 25, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 (h0 : 0 < 1477) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1477 :=
  ⟨0, 0, 24, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 (h0 : 0 < 1478) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1478 :=
  ⟨0, 1, 24, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 (h0 : 0 < 1479) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1479 :=
  ⟨0, 3, 5, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 (h0 : 0 < 1480) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1480 :=
  ⟨1, 0, 12, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 (h0 : 0 < 1481) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1481 :=
  ⟨0, 0, 6, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 (h0 : 0 < 1482) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1482 :=
  ⟨0, 0, 16, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 (h0 : 0 < 1483) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1483 :=
  ⟨0, 1, 16, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 (h0 : 0 < 1484) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1484 :=
  ⟨0, 5, 27, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 (h0 : 0 < 1485) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1485 :=
  ⟨0, 2, 6, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 (h0 : 0 < 1486) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1486 :=
  ⟨0, 2, 16, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 (h0 : 0 < 1487) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1487 :=
  ⟨0, 6, 9, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 (h0 : 0 < 1488) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1488 :=
  ⟨1, 1, 3, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 (h0 : 0 < 1489) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1489 :=
  ⟨0, 8, 20, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 (h0 : 0 < 1490) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1490 :=
  ⟨0, 0, 20, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 (h0 : 0 < 1491) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1491 :=
  ⟨0, 0, 11, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 (h0 : 0 < 1492) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1492 :=
  ⟨0, 1, 11, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 (h0 : 0 < 1493) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1493 :=
  ⟨0, 0, 14, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 (h0 : 0 < 1494) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1494 :=
  ⟨0, 0, 7, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 (h0 : 0 < 1495) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1495 :=
  ⟨0, 1, 7, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 (h0 : 0 < 1496) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1496 :=
  ⟨1, 0, 7, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 (h0 : 0 < 1497) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1497 :=
  ⟨0, 2, 14, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 (h0 : 0 < 1498) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1498 :=
  ⟨0, 2, 7, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 (h0 : 0 < 1499) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1499 :=
  ⟨0, 3, 20, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 (h0 : 0 < 1500) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1500 :=
  ⟨0, 3, 11, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 (h0 : 0 < 1501) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1501 :=
  ⟨1, 2, 8, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 (h0 : 0 < 1502) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1502 :=
  ⟨0, 3, 14, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 (h0 : 0 < 1503) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1503 :=
  ⟨0, 3, 7, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 (h0 : 0 < 1504) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1504 :=
  ⟨2, 2, 5, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 (h0 : 0 < 1505) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1505 :=
  ⟨0, 8, 12, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 (h0 : 0 < 1506) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1506 :=
  ⟨0, 4, 20, 33, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 (h0 : 0 < 1507) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1507 :=
  ⟨0, 4, 11, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 (h0 : 0 < 1508) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1508 :=
  ⟨0, 7, 27, 27, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 (h0 : 0 < 1509) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1509 :=
  ⟨0, 0, 8, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 (h0 : 0 < 1510) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1510 :=
  ⟨0, 1, 8, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 (h0 : 0 < 1511) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1511 :=
  ⟨0, 9, 23, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 (h0 : 0 < 1512) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1512 :=
  ⟨1, 0, 4, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 (h0 : 0 < 1513) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1513 :=
  ⟨0, 2, 8, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 (h0 : 0 < 1514) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1514 :=
  ⟨0, 0, 12, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 (h0 : 0 < 1515) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1515 :=
  ⟨0, 0, 17, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 (h0 : 0 < 1516) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1516 :=
  ⟨0, 1, 17, 35, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 (h0 : 0 < 1517) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1517 :=
  ⟨0, 6, 6, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 (h0 : 0 < 1518) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1518 :=
  ⟨0, 0, 19, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 (h0 : 0 < 1519) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1519 :=
  ⟨0, 1, 19, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 (h0 : 0 < 1520) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1520 :=
  ⟨1, 3, 3, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 (h0 : 0 < 1521) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1521 :=
  ⟨1, 0, 13, 29, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 (h0 : 0 < 1522) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1522 :=
  ⟨0, 0, 0, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 (h0 : 0 < 1523) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1523 :=
  ⟨0, 0, 1, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 (h0 : 0 < 1524) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1524 :=
  ⟨0, 1, 1, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 (h0 : 0 < 1525) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1525 :=
  ⟨0, 4, 8, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 (h0 : 0 < 1526) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1526 :=
  ⟨0, 0, 2, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 (h0 : 0 < 1527) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1527 :=
  ⟨0, 1, 2, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 (h0 : 0 < 1528) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1528 :=
  ⟨1, 2, 4, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 (h0 : 0 < 1529) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1529 :=
  ⟨0, 6, 14, 36, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 (h0 : 0 < 1530) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1530 :=
  ⟨0, 2, 2, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 (h0 : 0 < 1531) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1531 :=
  ⟨0, 0, 3, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 (h0 : 0 < 1532) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1532 :=
  ⟨0, 1, 3, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 (h0 : 0 < 1533) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1533 :=
  ⟨1, 1, 1, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 (h0 : 0 < 1534) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1534 :=
  ⟨0, 4, 19, 34, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 (h0 : 0 < 1535) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1535 :=
  ⟨0, 2, 3, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 (h0 : 0 < 1536) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1536 :=
  ⟨4, 0, 1, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 (h0 : 0 < 1537) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1537 :=
  ⟨0, 16, 16, 32, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 (h0 : 0 < 1538) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1538 :=
  ⟨0, 0, 4, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 (h0 : 0 < 1539) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1539 :=
  ⟨0, 0, 13, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 (h0 : 0 < 1540) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1540 :=
  ⟨0, 1, 13, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 (h0 : 0 < 1541) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1541 :=
  ⟨0, 8, 24, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 (h0 : 0 < 1542) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1542 :=
  ⟨0, 2, 4, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 (h0 : 0 < 1543) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1543 :=
  ⟨0, 2, 13, 37, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 (h0 : 0 < 1544) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1544 :=
  ⟨1, 4, 12, 30, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 (h0 : 0 < 1545) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1545 :=
  ⟨0, 0, 10, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 (h0 : 0 < 1546) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1546 :=
  ⟨0, 1, 10, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 (h0 : 0 < 1547) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1547 :=
  ⟨0, 0, 5, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 (h0 : 0 < 1548) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1548 :=
  ⟨0, 1, 5, 39, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 (h0 : 0 < 1549) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1549 :=
  ⟨0, 2, 10, 38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 (h0 : 0 < 1550) : ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = 1550 :=
  ⟨0, 0, 18, 35, by norm_num, by norm_num, by norm_num⟩

private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1401 h0
  · exact exists_1402 h0
  · exact exists_1403 h0
  · exact exists_1404 h0
  · exact exists_1405 h0
  · exact exists_1406 h0
  · exact exists_1407 h0
  · exact exists_1408 h0
  · exact exists_1409 h0
  · exact exists_1410 h0
  · exact exists_1411 h0
  · exact exists_1412 h0
  · exact exists_1413 h0
  · exact exists_1414 h0
  · exact exists_1415 h0
  · exact exists_1416 h0
  · exact exists_1417 h0
  · exact exists_1418 h0
  · exact exists_1419 h0
  · exact exists_1420 h0
  · exact exists_1421 h0
  · exact exists_1422 h0
  · exact exists_1423 h0
  · exact exists_1424 h0
  · exact exists_1425 h0
private theorem block_1426_1450 (n : ℕ) (hlo : 1426 ≤ n) (hhi : n ≤ 1450) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1426 h0
  · exact exists_1427 h0
  · exact exists_1428 h0
  · exact exists_1429 h0
  · exact exists_1430 h0
  · exact exists_1431 h0
  · exact exists_1432 h0
  · exact exists_1433 h0
  · exact exists_1434 h0
  · exact exists_1435 h0
  · exact exists_1436 h0
  · exact exists_1437 h0
  · exact exists_1438 h0
  · exact exists_1439 h0
  · exact exists_1440 h0
  · exact exists_1441 h0
  · exact exists_1442 h0
  · exact exists_1443 h0
  · exact exists_1444 h0
  · exact exists_1445 h0
  · exact exists_1446 h0
  · exact exists_1447 h0
  · exact exists_1448 h0
  · exact exists_1449 h0
  · exact exists_1450 h0
private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1451 h0
  · exact exists_1452 h0
  · exact exists_1453 h0
  · exact exists_1454 h0
  · exact exists_1455 h0
  · exact exists_1456 h0
  · exact exists_1457 h0
  · exact exists_1458 h0
  · exact exists_1459 h0
  · exact exists_1460 h0
  · exact exists_1461 h0
  · exact exists_1462 h0
  · exact exists_1463 h0
  · exact exists_1464 h0
  · exact exists_1465 h0
  · exact exists_1466 h0
  · exact exists_1467 h0
  · exact exists_1468 h0
  · exact exists_1469 h0
  · exact exists_1470 h0
  · exact exists_1471 h0
  · exact exists_1472 h0
  · exact exists_1473 h0
  · exact exists_1474 h0
  · exact exists_1475 h0
private theorem block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1476 h0
  · exact exists_1477 h0
  · exact exists_1478 h0
  · exact exists_1479 h0
  · exact exists_1480 h0
  · exact exists_1481 h0
  · exact exists_1482 h0
  · exact exists_1483 h0
  · exact exists_1484 h0
  · exact exists_1485 h0
  · exact exists_1486 h0
  · exact exists_1487 h0
  · exact exists_1488 h0
  · exact exists_1489 h0
  · exact exists_1490 h0
  · exact exists_1491 h0
  · exact exists_1492 h0
  · exact exists_1493 h0
  · exact exists_1494 h0
  · exact exists_1495 h0
  · exact exists_1496 h0
  · exact exists_1497 h0
  · exact exists_1498 h0
  · exact exists_1499 h0
  · exact exists_1500 h0
private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1501 h0
  · exact exists_1502 h0
  · exact exists_1503 h0
  · exact exists_1504 h0
  · exact exists_1505 h0
  · exact exists_1506 h0
  · exact exists_1507 h0
  · exact exists_1508 h0
  · exact exists_1509 h0
  · exact exists_1510 h0
  · exact exists_1511 h0
  · exact exists_1512 h0
  · exact exists_1513 h0
  · exact exists_1514 h0
  · exact exists_1515 h0
  · exact exists_1516 h0
  · exact exists_1517 h0
  · exact exists_1518 h0
  · exact exists_1519 h0
  · exact exists_1520 h0
  · exact exists_1521 h0
  · exact exists_1522 h0
  · exact exists_1523 h0
  · exact exists_1524 h0
  · exact exists_1525 h0
private theorem block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  interval_cases n
  · exact exists_1526 h0
  · exact exists_1527 h0
  · exact exists_1528 h0
  · exact exists_1529 h0
  · exact exists_1530 h0
  · exact exists_1531 h0
  · exact exists_1532 h0
  · exact exists_1533 h0
  · exact exists_1534 h0
  · exact exists_1535 h0
  · exact exists_1536 h0
  · exact exists_1537 h0
  · exact exists_1538 h0
  · exact exists_1539 h0
  · exact exists_1540 h0
  · exact exists_1541 h0
  · exact exists_1542 h0
  · exact exists_1543 h0
  · exact exists_1544 h0
  · exact exists_1545 h0
  · exact exists_1546 h0
  · exact exists_1547 h0
  · exact exists_1548 h0
  · exact exists_1549 h0
  · exact exists_1550 h0

private theorem of_range (n : ℕ) (hlo : 1401 ≤ n) (hN : n ≤ 1550) (h0 : 0 < n) :
    ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n := by
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact block_1401_1425 n hlo (Nat.lt_succ_iff.mp h1426) h0
  rcases Nat.lt_or_ge n 1451 with h1451 | h1451
  · exact block_1426_1450 n h1426 (Nat.lt_succ_iff.mp h1451) h0
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact block_1451_1475 n h1451 (Nat.lt_succ_iff.mp h1476) h0
  rcases Nat.lt_or_ge n 1501 with h1501 | h1501
  · exact block_1476_1500 n h1476 (Nat.lt_succ_iff.mp h1501) h0
  rcases Nat.lt_or_ge n 1526 with h1526 | h1526
  · exact block_1501_1525 n h1501 (Nat.lt_succ_iff.mp h1526) h0
  exact block_1526_1550 n h1526 hN h0

def H1 : Prop := ∀ n : ℕ, 1400 < n → n ≤ 1550 → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

def H2 : Prop := ∀ n : ℕ, 1550 < n → 0 < n → ∃ k x y z : ℕ, x ≤ y ∧ y ≤ z ∧ 4 ^ k * (1 + x ^ 2 + y ^ 2) + z ^ 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1401 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1550
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a275656_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
