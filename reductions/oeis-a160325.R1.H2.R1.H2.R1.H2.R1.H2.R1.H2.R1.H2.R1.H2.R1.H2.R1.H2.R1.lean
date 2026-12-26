import OMAReductions.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a160325.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1550 (cases in [1401, 1550]). -/

namespace OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1401 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1401 :=
  ⟨0, 10, 26, by norm_num⟩
private theorem exists_1402 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1402 :=
  ⟨1, 10, 26, by norm_num⟩
private theorem exists_1403 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1403 :=
  ⟨0, 17, 13, by norm_num⟩
private theorem exists_1404 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1404 :=
  ⟨0, 9, 27, by norm_num⟩
private theorem exists_1405 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1405 :=
  ⟨1, 9, 27, by norm_num⟩
private theorem exists_1406 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1406 :=
  ⟨2, 17, 13, by norm_num⟩
private theorem exists_1407 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1407 :=
  ⟨2, 9, 27, by norm_num⟩
private theorem exists_1408 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1408 :=
  ⟨20, 3, 28, by norm_num⟩
private theorem exists_1409 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1409 :=
  ⟨0, 11, 25, by norm_num⟩
private theorem exists_1410 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1410 :=
  ⟨1, 11, 25, by norm_num⟩
private theorem exists_1411 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1411 :=
  ⟨4, 10, 26, by norm_num⟩
private theorem exists_1412 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1412 :=
  ⟨2, 11, 25, by norm_num⟩
private theorem exists_1413 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1413 :=
  ⟨0, 18, 9, by norm_num⟩
private theorem exists_1414 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1414 :=
  ⟨1, 18, 9, by norm_num⟩
private theorem exists_1415 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1415 :=
  ⟨3, 11, 25, by norm_num⟩
private theorem exists_1416 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1416 :=
  ⟨2, 18, 9, by norm_num⟩
private theorem exists_1417 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1417 :=
  ⟨11, 2, 30, by norm_num⟩
private theorem exists_1418 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1418 :=
  ⟨0, 8, 28, by norm_num⟩
private theorem exists_1419 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1419 :=
  ⟨1, 8, 28, by norm_num⟩
private theorem exists_1420 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1420 :=
  ⟨6, 4, 30, by norm_num⟩
private theorem exists_1421 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1421 :=
  ⟨2, 8, 28, by norm_num⟩
private theorem exists_1422 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1422 :=
  ⟨6, 10, 26, by norm_num⟩
private theorem exists_1423 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1423 :=
  ⟨4, 18, 9, by norm_num⟩
private theorem exists_1424 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1424 :=
  ⟨3, 8, 28, by norm_num⟩
private theorem exists_1425 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1425 :=
  ⟨6, 9, 27, by norm_num⟩
private theorem exists_1426 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1426 :=
  ⟨0, 0, 31, by norm_num⟩
private theorem exists_1427 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1427 :=
  ⟨1, 0, 31, by norm_num⟩
private theorem exists_1428 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1428 :=
  ⟨0, 12, 24, by norm_num⟩
private theorem exists_1429 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1429 :=
  ⟨1, 12, 24, by norm_num⟩
private theorem exists_1430 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1430 :=
  ⟨0, 1, 31, by norm_num⟩
private theorem exists_1431 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1431 :=
  ⟨1, 1, 31, by norm_num⟩
private theorem exists_1432 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1432 :=
  ⟨0, 15, 19, by norm_num⟩
private theorem exists_1433 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1433 :=
  ⟨1, 15, 19, by norm_num⟩
private theorem exists_1434 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1434 :=
  ⟨3, 12, 24, by norm_num⟩
private theorem exists_1435 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1435 :=
  ⟨0, 5, 30, by norm_num⟩
private theorem exists_1436 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1436 :=
  ⟨1, 5, 30, by norm_num⟩
private theorem exists_1437 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1437 :=
  ⟨7, 11, 25, by norm_num⟩
private theorem exists_1438 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1438 :=
  ⟨2, 5, 30, by norm_num⟩
private theorem exists_1439 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1439 :=
  ⟨6, 8, 28, by norm_num⟩
private theorem exists_1440 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1440 :=
  ⟨4, 1, 31, by norm_num⟩
private theorem exists_1441 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1441 :=
  ⟨0, 18, 10, by norm_num⟩
private theorem exists_1442 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1442 :=
  ⟨0, 2, 31, by norm_num⟩
private theorem exists_1443 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1443 :=
  ⟨0, 7, 29, by norm_num⟩
private theorem exists_1444 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1444 :=
  ⟨0, 19, 0, by norm_num⟩
private theorem exists_1445 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1445 :=
  ⟨0, 19, 1, by norm_num⟩
private theorem exists_1446 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1446 :=
  ⟨1, 19, 1, by norm_num⟩
private theorem exists_1447 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1447 :=
  ⟨2, 19, 0, by norm_num⟩
private theorem exists_1448 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1448 :=
  ⟨2, 19, 1, by norm_num⟩
private theorem exists_1449 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1449 :=
  ⟨0, 16, 17, by norm_num⟩
private theorem exists_1450 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1450 :=
  ⟨1, 16, 17, by norm_num⟩
private theorem exists_1451 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1451 :=
  ⟨3, 19, 1, by norm_num⟩
private theorem exists_1452 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1452 :=
  ⟨2, 16, 17, by norm_num⟩
private theorem exists_1453 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1453 :=
  ⟨4, 7, 29, by norm_num⟩
private theorem exists_1454 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1454 :=
  ⟨4, 19, 0, by norm_num⟩
private theorem exists_1455 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1455 :=
  ⟨3, 16, 17, by norm_num⟩
private theorem exists_1456 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1456 :=
  ⟨0, 19, 3, by norm_num⟩
private theorem exists_1457 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1457 :=
  ⟨1, 19, 3, by norm_num⟩
private theorem exists_1458 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1458 :=
  ⟨0, 13, 23, by norm_num⟩
private theorem exists_1459 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1459 :=
  ⟨1, 13, 23, by norm_num⟩
private theorem exists_1460 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1460 :=
  ⟨5, 19, 1, by norm_num⟩
private theorem exists_1461 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1461 :=
  ⟨2, 13, 23, by norm_num⟩
private theorem exists_1462 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1462 :=
  ⟨0, 3, 31, by norm_num⟩
private theorem exists_1463 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1463 :=
  ⟨1, 3, 31, by norm_num⟩
private theorem exists_1464 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1464 :=
  ⟨3, 13, 23, by norm_num⟩
private theorem exists_1465 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1465 :=
  ⟨2, 3, 31, by norm_num⟩
private theorem exists_1466 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1466 :=
  ⟨0, 19, 4, by norm_num⟩
private theorem exists_1467 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1467 :=
  ⟨1, 19, 4, by norm_num⟩
private theorem exists_1468 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1468 :=
  ⟨3, 3, 31, by norm_num⟩
private theorem exists_1469 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1469 :=
  ⟨2, 19, 4, by norm_num⟩
private theorem exists_1470 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1470 :=
  ⟨6, 16, 17, by norm_num⟩
private theorem exists_1471 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1471 :=
  ⟨5, 19, 3, by norm_num⟩
private theorem exists_1472 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1472 :=
  ⟨0, 18, 11, by norm_num⟩
private theorem exists_1473 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1473 :=
  ⟨1, 18, 11, by norm_num⟩
private theorem exists_1474 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1474 :=
  ⟨15, 16, 15, by norm_num⟩
private theorem exists_1475 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1475 :=
  ⟨2, 18, 11, by norm_num⟩
private theorem exists_1476 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1476 :=
  ⟨4, 19, 4, by norm_num⟩
private theorem exists_1477 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1477 :=
  ⟨5, 3, 31, by norm_num⟩
private theorem exists_1478 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1478 :=
  ⟨3, 18, 11, by norm_num⟩
private theorem exists_1479 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1479 :=
  ⟨0, 6, 30, by norm_num⟩
private theorem exists_1480 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1480 :=
  ⟨0, 10, 27, by norm_num⟩
private theorem exists_1481 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1481 :=
  ⟨1, 10, 27, by norm_num⟩
private theorem exists_1482 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1482 :=
  ⟨2, 6, 30, by norm_num⟩
private theorem exists_1483 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1483 :=
  ⟨2, 10, 27, by norm_num⟩
private theorem exists_1484 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1484 :=
  ⟨7, 19, 3, by norm_num⟩
private theorem exists_1485 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1485 :=
  ⟨0, 11, 26, by norm_num⟩
private theorem exists_1486 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1486 :=
  ⟨0, 9, 28, by norm_num⟩
private theorem exists_1487 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1487 :=
  ⟨1, 9, 28, by norm_num⟩
private theorem exists_1488 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1488 :=
  ⟨2, 11, 26, by norm_num⟩
private theorem exists_1489 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1489 :=
  ⟨2, 9, 28, by norm_num⟩
private theorem exists_1490 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1490 :=
  ⟨0, 4, 31, by norm_num⟩
private theorem exists_1491 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1491 :=
  ⟨1, 4, 31, by norm_num⟩
private theorem exists_1492 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1492 :=
  ⟨3, 9, 28, by norm_num⟩
private theorem exists_1493 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1493 :=
  ⟨2, 4, 31, by norm_num⟩
private theorem exists_1494 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1494 :=
  ⟨5, 6, 30, by norm_num⟩
private theorem exists_1495 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1495 :=
  ⟨0, 19, 6, by norm_num⟩
private theorem exists_1496 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1496 :=
  ⟨1, 19, 6, by norm_num⟩
private theorem exists_1497 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1497 :=
  ⟨10, 2, 31, by norm_num⟩
private theorem exists_1498 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1498 :=
  ⟨2, 19, 6, by norm_num⟩
private theorem exists_1499 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1499 :=
  ⟨0, 14, 22, by norm_num⟩
private theorem exists_1500 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1500 :=
  ⟨1, 14, 22, by norm_num⟩
private theorem exists_1501 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1501 :=
  ⟨0, 12, 25, by norm_num⟩
private theorem exists_1502 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1502 :=
  ⟨1, 12, 25, by norm_num⟩
private theorem exists_1503 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1503 :=
  ⟨0, 8, 29, by norm_num⟩
private theorem exists_1504 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1504 :=
  ⟨1, 8, 29, by norm_num⟩
private theorem exists_1505 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1505 :=
  ⟨3, 14, 22, by norm_num⟩
private theorem exists_1506 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1506 :=
  ⟨0, 18, 12, by norm_num⟩
private theorem exists_1507 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1507 :=
  ⟨1, 18, 12, by norm_num⟩
private theorem exists_1508 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1508 :=
  ⟨7, 10, 27, by norm_num⟩
private theorem exists_1509 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1509 :=
  ⟨2, 18, 12, by norm_num⟩
private theorem exists_1510 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1510 :=
  ⟨5, 19, 6, by norm_num⟩
private theorem exists_1511 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1511 :=
  ⟨4, 12, 25, by norm_num⟩
private theorem exists_1512 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1512 :=
  ⟨3, 18, 12, by norm_num⟩
private theorem exists_1513 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1513 :=
  ⟨4, 8, 29, by norm_num⟩
private theorem exists_1514 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1514 :=
  ⟨0, 19, 7, by norm_num⟩
private theorem exists_1515 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1515 :=
  ⟨1, 19, 7, by norm_num⟩
private theorem exists_1516 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1516 :=
  ⟨4, 18, 12, by norm_num⟩
private theorem exists_1517 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1517 :=
  ⟨2, 19, 7, by norm_num⟩
private theorem exists_1518 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1518 :=
  ⟨5, 8, 29, by norm_num⟩
private theorem exists_1519 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1519 :=
  ⟨12, 18, 10, by norm_num⟩
private theorem exists_1520 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1520 :=
  ⟨0, 0, 32, by norm_num⟩
private theorem exists_1521 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1521 :=
  ⟨1, 0, 32, by norm_num⟩
private theorem exists_1522 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1522 :=
  ⟨6, 12, 25, by norm_num⟩
private theorem exists_1523 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1523 :=
  ⟨2, 0, 32, by norm_num⟩
private theorem exists_1524 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1524 :=
  ⟨0, 1, 32, by norm_num⟩
private theorem exists_1525 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1525 :=
  ⟨1, 1, 32, by norm_num⟩
private theorem exists_1526 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1526 :=
  ⟨0, 5, 31, by norm_num⟩
private theorem exists_1527 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1527 :=
  ⟨1, 5, 31, by norm_num⟩
private theorem exists_1528 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1528 :=
  ⟨0, 13, 24, by norm_num⟩
private theorem exists_1529 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1529 :=
  ⟨1, 13, 24, by norm_num⟩
private theorem exists_1530 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1530 :=
  ⟨3, 1, 32, by norm_num⟩
private theorem exists_1531 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1531 :=
  ⟨0, 7, 30, by norm_num⟩
private theorem exists_1532 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1532 :=
  ⟨0, 17, 16, by norm_num⟩
private theorem exists_1533 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1533 :=
  ⟨1, 17, 16, by norm_num⟩
private theorem exists_1534 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1534 :=
  ⟨2, 7, 30, by norm_num⟩
private theorem exists_1535 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1535 :=
  ⟨2, 17, 16, by norm_num⟩
private theorem exists_1536 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1536 :=
  ⟨0, 2, 32, by norm_num⟩
private theorem exists_1537 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1537 :=
  ⟨1, 2, 32, by norm_num⟩
private theorem exists_1538 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1538 :=
  ⟨3, 17, 16, by norm_num⟩
private theorem exists_1539 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1539 :=
  ⟨2, 2, 32, by norm_num⟩
private theorem exists_1540 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1540 :=
  ⟨9, 19, 6, by norm_num⟩
private theorem exists_1541 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1541 :=
  ⟨4, 7, 30, by norm_num⟩
private theorem exists_1542 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1542 :=
  ⟨3, 2, 32, by norm_num⟩
private theorem exists_1543 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1543 :=
  ⟨0, 18, 13, by norm_num⟩
private theorem exists_1544 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1544 :=
  ⟨1, 18, 13, by norm_num⟩
private theorem exists_1545 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1545 :=
  ⟨6, 1, 32, by norm_num⟩
private theorem exists_1546 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1546 :=
  ⟨2, 18, 13, by norm_num⟩
private theorem exists_1547 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1547 :=
  ⟨5, 17, 16, by norm_num⟩
private theorem exists_1548 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1548 :=
  ⟨7, 0, 32, by norm_num⟩
private theorem exists_1549 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1549 :=
  ⟨3, 18, 13, by norm_num⟩
private theorem exists_1550 : ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = 1550 :=
  ⟨8, 19, 7, by norm_num⟩

private theorem block_1401_1425 (n : ℕ) (hlo : 1401 ≤ n) (hhi : n ≤ 1425) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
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
private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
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
  · exact exists_1521
  · exact exists_1522
  · exact exists_1523
  · exact exists_1524
  · exact exists_1525
private theorem block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  interval_cases n
  · exact exists_1526
  · exact exists_1527
  · exact exists_1528
  · exact exists_1529
  · exact exists_1530
  · exact exists_1531
  · exact exists_1532
  · exact exists_1533
  · exact exists_1534
  · exact exists_1535
  · exact exists_1536
  · exact exists_1537
  · exact exists_1538
  · exact exists_1539
  · exact exists_1540
  · exact exists_1541
  · exact exists_1542
  · exact exists_1543
  · exact exists_1544
  · exact exists_1545
  · exact exists_1546
  · exact exists_1547
  · exact exists_1548
  · exact exists_1549
  · exact exists_1550

private theorem of_range (n : ℕ) (hlo : 1401 ≤ n) (hN : n ≤ 1550) :
    ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n := by
  rcases Nat.lt_or_ge n 1426 with h1426 | h1426
  · exact block_1401_1425 n hlo (Nat.lt_succ_iff.mp h1426)
  rcases Nat.lt_or_ge n 1451 with h1451 | h1451
  · exact block_1426_1450 n h1426 (Nat.lt_succ_iff.mp h1451)
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact block_1451_1475 n h1451 (Nat.lt_succ_iff.mp h1476)
  rcases Nat.lt_or_ge n 1501 with h1501 | h1501
  · exact block_1476_1500 n h1476 (Nat.lt_succ_iff.mp h1501)
  rcases Nat.lt_or_ge n 1526 with h1526 | h1526
  · exact block_1501_1525 n h1501 (Nat.lt_succ_iff.mp h1526)
  exact block_1526_1550 n h1526 hN

def H1 : Prop := ∀ n : ℕ, 1400 < n → n ≤ 1550 → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

def H2 : Prop := ∀ n : ℕ, 1550 < n → ∃ t j k : ℕ, t * (t + 1) / 2 + (2 * j) ^ 2 + k * (3 * k - 1) / 2 = n

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1401 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1550
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a160325_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
