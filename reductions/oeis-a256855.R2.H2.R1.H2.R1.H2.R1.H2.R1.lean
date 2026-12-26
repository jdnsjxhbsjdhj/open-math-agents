import OMAReductions.R_oeis_a256855_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a256855.R2.H2.R1.H2.R1.H2.R1 at n = 1600 (cases in [1451, 1600]). -/

namespace OMA.R_oeis_a256855_R2_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1451 : ∃ x y : ℕ, ∃ z : ℤ, (1451 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 3, -31, by norm_num⟩
private theorem exists_1452 : ∃ x y : ℕ, ∃ z : ℤ, (1452 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 10, -28, by norm_num⟩
private theorem exists_1453 : ∃ x y : ℕ, ∃ z : ℤ, (1453 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 10, -28, by norm_num⟩
private theorem exists_1454 : ∃ x y : ℕ, ∃ z : ℤ, (1454 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 18, 18, by norm_num⟩
private theorem exists_1455 : ∃ x y : ℕ, ∃ z : ℤ, (1455 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 3, -31, by norm_num⟩
private theorem exists_1456 : ∃ x y : ℕ, ∃ z : ℤ, (1456 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 19, 16, by norm_num⟩
private theorem exists_1457 : ∃ x y : ℕ, ∃ z : ℤ, (1457 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 0, 31, by norm_num⟩
private theorem exists_1458 : ∃ x y : ℕ, ∃ z : ℤ, (1458 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 0, 31, by norm_num⟩
private theorem exists_1459 : ∃ x y : ℕ, ∃ z : ℤ, (1459 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 1, 31, by norm_num⟩
private theorem exists_1460 : ∃ x y : ℕ, ∃ z : ℤ, (1460 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 8, 29, by norm_num⟩
private theorem exists_1461 : ∃ x y : ℕ, ∃ z : ℤ, (1461 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 8, 29, by norm_num⟩
private theorem exists_1462 : ∃ x y : ℕ, ∃ z : ℤ, (1462 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 0, 31, by norm_num⟩
private theorem exists_1463 : ∃ x y : ℕ, ∃ z : ℤ, (1463 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨5, 1, -31, by norm_num⟩
private theorem exists_1464 : ∃ x y : ℕ, ∃ z : ℤ, (1464 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 1, 31, by norm_num⟩
private theorem exists_1465 : ∃ x y : ℕ, ∃ z : ℤ, (1465 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 15, 23, by norm_num⟩
private theorem exists_1466 : ∃ x y : ℕ, ∃ z : ℤ, (1466 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 15, 23, by norm_num⟩
private theorem exists_1467 : ∃ x y : ℕ, ∃ z : ℤ, (1467 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 2, 31, by norm_num⟩
private theorem exists_1468 : ∃ x y : ℕ, ∃ z : ℤ, (1468 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 2, 31, by norm_num⟩
private theorem exists_1469 : ∃ x y : ℕ, ∃ z : ℤ, (1469 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨3, 0, 31, by norm_num⟩
private theorem exists_1470 : ∃ x y : ℕ, ∃ z : ℤ, (1470 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 4, -31, by norm_num⟩
private theorem exists_1471 : ∃ x y : ℕ, ∃ z : ℤ, (1471 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 4, -31, by norm_num⟩
private theorem exists_1472 : ∃ x y : ℕ, ∃ z : ℤ, (1472 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 2, 31, by norm_num⟩
private theorem exists_1473 : ∃ x y : ℕ, ∃ z : ℤ, (1473 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨7, 16, -21, by norm_num⟩
private theorem exists_1474 : ∃ x y : ℕ, ∃ z : ℤ, (1474 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨4, 10, -28, by norm_num⟩
private theorem exists_1475 : ∃ x y : ℕ, ∃ z : ℤ, (1475 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 7, -30, by norm_num⟩
private theorem exists_1476 : ∃ x y : ℕ, ∃ z : ℤ, (1476 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 7, -30, by norm_num⟩
private theorem exists_1477 : ∃ x y : ℕ, ∃ z : ℤ, (1477 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨3, 15, 23, by norm_num⟩
private theorem exists_1478 : ∃ x y : ℕ, ∃ z : ℤ, (1478 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 21, -11, by norm_num⟩
private theorem exists_1479 : ∃ x y : ℕ, ∃ z : ℤ, (1479 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 21, -11, by norm_num⟩
private theorem exists_1480 : ∃ x y : ℕ, ∃ z : ℤ, (1480 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 10, 28, by norm_num⟩
private theorem exists_1481 : ∃ x y : ℕ, ∃ z : ℤ, (1481 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 3, 31, by norm_num⟩
private theorem exists_1482 : ∃ x y : ℕ, ∃ z : ℤ, (1482 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 3, 31, by norm_num⟩
private theorem exists_1483 : ∃ x y : ℕ, ∃ z : ℤ, (1483 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 21, -11, by norm_num⟩
private theorem exists_1484 : ∃ x y : ℕ, ∃ z : ℤ, (1484 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨5, 18, 18, by norm_num⟩
private theorem exists_1485 : ∃ x y : ℕ, ∃ z : ℤ, (1485 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 10, 28, by norm_num⟩
private theorem exists_1486 : ∃ x y : ℕ, ∃ z : ℤ, (1486 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 18, -19, by norm_num⟩
private theorem exists_1487 : ∃ x y : ℕ, ∃ z : ℤ, (1487 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 22, 6, by norm_num⟩
private theorem exists_1488 : ∃ x y : ℕ, ∃ z : ℤ, (1488 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 22, 6, by norm_num⟩
private theorem exists_1489 : ∃ x y : ℕ, ∃ z : ℤ, (1489 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 16, 22, by norm_num⟩
private theorem exists_1490 : ∃ x y : ℕ, ∃ z : ℤ, (1490 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 16, 22, by norm_num⟩
private theorem exists_1491 : ∃ x y : ℕ, ∃ z : ℤ, (1491 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 18, -19, by norm_num⟩
private theorem exists_1492 : ∃ x y : ℕ, ∃ z : ℤ, (1492 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 22, 6, by norm_num⟩
private theorem exists_1493 : ∃ x y : ℕ, ∃ z : ℤ, (1493 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨3, 3, 31, by norm_num⟩
private theorem exists_1494 : ∃ x y : ℕ, ∃ z : ℤ, (1494 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 16, 22, by norm_num⟩
private theorem exists_1495 : ∃ x y : ℕ, ∃ z : ℤ, (1495 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 13, -26, by norm_num⟩
private theorem exists_1496 : ∃ x y : ℕ, ∃ z : ℤ, (1496 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 5, -31, by norm_num⟩
private theorem exists_1497 : ∃ x y : ℕ, ∃ z : ℤ, (1497 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 5, -31, by norm_num⟩
private theorem exists_1498 : ∃ x y : ℕ, ∃ z : ℤ, (1498 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨3, 18, -19, by norm_num⟩
private theorem exists_1499 : ∃ x y : ℕ, ∃ z : ℤ, (1499 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 14, -25, by norm_num⟩
private theorem exists_1500 : ∃ x y : ℕ, ∃ z : ℤ, (1500 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 12, -27, by norm_num⟩
private theorem exists_1501 : ∃ x y : ℕ, ∃ z : ℤ, (1501 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 4, 31, by norm_num⟩
private theorem exists_1502 : ∃ x y : ℕ, ∃ z : ℤ, (1502 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 4, 31, by norm_num⟩
private theorem exists_1503 : ∃ x y : ℕ, ∃ z : ℤ, (1503 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨4, 3, 31, by norm_num⟩
private theorem exists_1504 : ∃ x y : ℕ, ∃ z : ℤ, (1504 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 14, -25, by norm_num⟩
private theorem exists_1505 : ∃ x y : ℕ, ∃ z : ℤ, (1505 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 7, 30, by norm_num⟩
private theorem exists_1506 : ∃ x y : ℕ, ∃ z : ℤ, (1506 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 19, 17, by norm_num⟩
private theorem exists_1507 : ∃ x y : ℕ, ∃ z : ℤ, (1507 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 22, 7, by norm_num⟩
private theorem exists_1508 : ∃ x y : ℕ, ∃ z : ℤ, (1508 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 22, 7, by norm_num⟩
private theorem exists_1509 : ∃ x y : ℕ, ∃ z : ℤ, (1509 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨4, 22, 6, by norm_num⟩
private theorem exists_1510 : ∃ x y : ℕ, ∃ z : ℤ, (1510 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 9, 29, by norm_num⟩
private theorem exists_1511 : ∃ x y : ℕ, ∃ z : ℤ, (1511 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 9, 29, by norm_num⟩
private theorem exists_1512 : ∃ x y : ℕ, ∃ z : ℤ, (1512 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 15, -24, by norm_num⟩
private theorem exists_1513 : ∃ x y : ℕ, ∃ z : ℤ, (1513 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 15, -24, by norm_num⟩
private theorem exists_1514 : ∃ x y : ℕ, ∃ z : ℤ, (1514 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 11, -28, by norm_num⟩
private theorem exists_1515 : ∃ x y : ℕ, ∃ z : ℤ, (1515 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 11, -28, by norm_num⟩
private theorem exists_1516 : ∃ x y : ℕ, ∃ z : ℤ, (1516 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨5, 3, 31, by norm_num⟩
private theorem exists_1517 : ∃ x y : ℕ, ∃ z : ℤ, (1517 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 15, -24, by norm_num⟩
private theorem exists_1518 : ∃ x y : ℕ, ∃ z : ℤ, (1518 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨3, 19, 17, by norm_num⟩
private theorem exists_1519 : ∃ x y : ℕ, ∃ z : ℤ, (1519 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 8, -30, by norm_num⟩
private theorem exists_1520 : ∃ x y : ℕ, ∃ z : ℤ, (1520 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 0, -32, by norm_num⟩
private theorem exists_1521 : ∃ x y : ℕ, ∃ z : ℤ, (1521 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 13, 26, by norm_num⟩
private theorem exists_1522 : ∃ x y : ℕ, ∃ z : ℤ, (1522 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 1, -32, by norm_num⟩
private theorem exists_1523 : ∃ x y : ℕ, ∃ z : ℤ, (1523 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 1, -32, by norm_num⟩
private theorem exists_1524 : ∃ x y : ℕ, ∃ z : ℤ, (1524 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 14, 25, by norm_num⟩
private theorem exists_1525 : ∃ x y : ℕ, ∃ z : ℤ, (1525 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 20, 15, by norm_num⟩
private theorem exists_1526 : ∃ x y : ℕ, ∃ z : ℤ, (1526 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 20, 15, by norm_num⟩
private theorem exists_1527 : ∃ x y : ℕ, ∃ z : ℤ, (1527 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 5, 31, by norm_num⟩
private theorem exists_1528 : ∃ x y : ℕ, ∃ z : ℤ, (1528 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 6, -31, by norm_num⟩
private theorem exists_1529 : ∃ x y : ℕ, ∃ z : ℤ, (1529 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 6, -31, by norm_num⟩
private theorem exists_1530 : ∃ x y : ℕ, ∃ z : ℤ, (1530 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 2, -32, by norm_num⟩
private theorem exists_1531 : ∃ x y : ℕ, ∃ z : ℤ, (1531 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 2, -32, by norm_num⟩
private theorem exists_1532 : ∃ x y : ℕ, ∃ z : ℤ, (1532 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 5, 31, by norm_num⟩
private theorem exists_1533 : ∃ x y : ℕ, ∃ z : ℤ, (1533 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 6, -31, by norm_num⟩
private theorem exists_1534 : ∃ x y : ℕ, ∃ z : ℤ, (1534 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 16, -23, by norm_num⟩
private theorem exists_1535 : ∃ x y : ℕ, ∃ z : ℤ, (1535 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 16, -23, by norm_num⟩
private theorem exists_1536 : ∃ x y : ℕ, ∃ z : ℤ, (1536 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 15, 24, by norm_num⟩
private theorem exists_1537 : ∃ x y : ℕ, ∃ z : ℤ, (1537 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 10, -29, by norm_num⟩
private theorem exists_1538 : ∃ x y : ℕ, ∃ z : ℤ, (1538 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 10, -29, by norm_num⟩
private theorem exists_1539 : ∃ x y : ℕ, ∃ z : ℤ, (1539 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 16, -23, by norm_num⟩
private theorem exists_1540 : ∃ x y : ℕ, ∃ z : ℤ, (1540 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨3, 6, -31, by norm_num⟩
private theorem exists_1541 : ∃ x y : ℕ, ∃ z : ℤ, (1541 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 19, -18, by norm_num⟩
private theorem exists_1542 : ∃ x y : ℕ, ∃ z : ℤ, (1542 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 11, 28, by norm_num⟩
private theorem exists_1543 : ∃ x y : ℕ, ∃ z : ℤ, (1543 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 11, 28, by norm_num⟩
private theorem exists_1544 : ∃ x y : ℕ, ∃ z : ℤ, (1544 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 3, -32, by norm_num⟩
private theorem exists_1545 : ∃ x y : ℕ, ∃ z : ℤ, (1545 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 3, -32, by norm_num⟩
private theorem exists_1546 : ∃ x y : ℕ, ∃ z : ℤ, (1546 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 19, -18, by norm_num⟩
private theorem exists_1547 : ∃ x y : ℕ, ∃ z : ℤ, (1547 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 22, -9, by norm_num⟩
private theorem exists_1548 : ∃ x y : ℕ, ∃ z : ℤ, (1548 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 22, -9, by norm_num⟩
private theorem exists_1549 : ∃ x y : ℕ, ∃ z : ℤ, (1549 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 8, 30, by norm_num⟩
private theorem exists_1550 : ∃ x y : ℕ, ∃ z : ℤ, (1550 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 8, 30, by norm_num⟩
private theorem exists_1551 : ∃ x y : ℕ, ∃ z : ℤ, (1551 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨6, 12, -27, by norm_num⟩
private theorem exists_1552 : ∃ x y : ℕ, ∃ z : ℤ, (1552 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 0, 32, by norm_num⟩
private theorem exists_1553 : ∃ x y : ℕ, ∃ z : ℤ, (1553 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 0, 32, by norm_num⟩
private theorem exists_1554 : ∃ x y : ℕ, ∃ z : ℤ, (1554 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 1, 32, by norm_num⟩
private theorem exists_1555 : ∃ x y : ℕ, ∃ z : ℤ, (1555 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 1, 32, by norm_num⟩
private theorem exists_1556 : ∃ x y : ℕ, ∃ z : ℤ, (1556 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 20, -16, by norm_num⟩
private theorem exists_1557 : ∃ x y : ℕ, ∃ z : ℤ, (1557 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 16, 23, by norm_num⟩
private theorem exists_1558 : ∃ x y : ℕ, ∃ z : ℤ, (1558 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 16, 23, by norm_num⟩
private theorem exists_1559 : ∃ x y : ℕ, ∃ z : ℤ, (1559 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 6, 31, by norm_num⟩
private theorem exists_1560 : ∃ x y : ℕ, ∃ z : ℤ, (1560 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 6, 31, by norm_num⟩
private theorem exists_1561 : ∃ x y : ℕ, ∃ z : ℤ, (1561 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 20, -16, by norm_num⟩
private theorem exists_1562 : ∃ x y : ℕ, ∃ z : ℤ, (1562 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 2, 32, by norm_num⟩
private theorem exists_1563 : ∃ x y : ℕ, ∃ z : ℤ, (1563 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 2, 32, by norm_num⟩
private theorem exists_1564 : ∃ x y : ℕ, ∃ z : ℤ, (1564 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 4, -32, by norm_num⟩
private theorem exists_1565 : ∃ x y : ℕ, ∃ z : ℤ, (1565 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 17, -22, by norm_num⟩
private theorem exists_1566 : ∃ x y : ℕ, ∃ z : ℤ, (1566 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 7, -31, by norm_num⟩
private theorem exists_1567 : ∃ x y : ℕ, ∃ z : ℤ, (1567 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 7, -31, by norm_num⟩
private theorem exists_1568 : ∃ x y : ℕ, ∃ z : ℤ, (1568 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨3, 20, -16, by norm_num⟩
private theorem exists_1569 : ∃ x y : ℕ, ∃ z : ℤ, (1569 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 9, -30, by norm_num⟩
private theorem exists_1570 : ∃ x y : ℕ, ∃ z : ℤ, (1570 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 9, -30, by norm_num⟩
private theorem exists_1571 : ∃ x y : ℕ, ∃ z : ℤ, (1571 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 23, 2, by norm_num⟩
private theorem exists_1572 : ∃ x y : ℕ, ∃ z : ℤ, (1572 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 20, 16, by norm_num⟩
private theorem exists_1573 : ∃ x y : ℕ, ∃ z : ℤ, (1573 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 20, 16, by norm_num⟩
private theorem exists_1574 : ∃ x y : ℕ, ∃ z : ℤ, (1574 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 13, -27, by norm_num⟩
private theorem exists_1575 : ∃ x y : ℕ, ∃ z : ℤ, (1575 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 14, -26, by norm_num⟩
private theorem exists_1576 : ∃ x y : ℕ, ∃ z : ℤ, (1576 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 3, 32, by norm_num⟩
private theorem exists_1577 : ∃ x y : ℕ, ∃ z : ℤ, (1577 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 3, 32, by norm_num⟩
private theorem exists_1578 : ∃ x y : ℕ, ∃ z : ℤ, (1578 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨3, 7, -31, by norm_num⟩
private theorem exists_1579 : ∃ x y : ℕ, ∃ z : ℤ, (1579 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 23, 3, by norm_num⟩
private theorem exists_1580 : ∃ x y : ℕ, ∃ z : ℤ, (1580 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 23, 3, by norm_num⟩
private theorem exists_1581 : ∃ x y : ℕ, ∃ z : ℤ, (1581 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 3, 32, by norm_num⟩
private theorem exists_1582 : ∃ x y : ℕ, ∃ z : ℤ, (1582 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 12, -28, by norm_num⟩
private theorem exists_1583 : ∃ x y : ℕ, ∃ z : ℤ, (1583 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 12, -28, by norm_num⟩
private theorem exists_1584 : ∃ x y : ℕ, ∃ z : ℤ, (1584 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 23, 3, by norm_num⟩
private theorem exists_1585 : ∃ x y : ℕ, ∃ z : ℤ, (1585 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 15, -25, by norm_num⟩
private theorem exists_1586 : ∃ x y : ℕ, ∃ z : ℤ, (1586 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 23, -4, by norm_num⟩
private theorem exists_1587 : ∃ x y : ℕ, ∃ z : ℤ, (1587 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 17, 22, by norm_num⟩
private theorem exists_1588 : ∃ x y : ℕ, ∃ z : ℤ, (1588 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 17, 22, by norm_num⟩
private theorem exists_1589 : ∃ x y : ℕ, ∃ z : ℤ, (1589 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 21, -14, by norm_num⟩
private theorem exists_1590 : ∃ x y : ℕ, ∃ z : ℤ, (1590 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 5, -32, by norm_num⟩
private theorem exists_1591 : ∃ x y : ℕ, ∃ z : ℤ, (1591 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 5, -32, by norm_num⟩
private theorem exists_1592 : ∃ x y : ℕ, ∃ z : ℤ, (1592 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 17, 22, by norm_num⟩
private theorem exists_1593 : ∃ x y : ℕ, ∃ z : ℤ, (1593 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨4, 23, 2, by norm_num⟩
private theorem exists_1594 : ∃ x y : ℕ, ∃ z : ℤ, (1594 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 21, -14, by norm_num⟩
private theorem exists_1595 : ∃ x y : ℕ, ∃ z : ℤ, (1595 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨2, 5, -32, by norm_num⟩
private theorem exists_1596 : ∃ x y : ℕ, ∃ z : ℤ, (1596 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 4, 32, by norm_num⟩
private theorem exists_1597 : ∃ x y : ℕ, ∃ z : ℤ, (1597 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 7, 31, by norm_num⟩
private theorem exists_1598 : ∃ x y : ℕ, ∃ z : ℤ, (1598 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 7, 31, by norm_num⟩
private theorem exists_1599 : ∃ x y : ℕ, ∃ z : ℤ, (1599 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨0, 9, 30, by norm_num⟩
private theorem exists_1600 : ∃ x y : ℕ, ∃ z : ℤ, (1600 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 :=
  ⟨1, 9, 30, by norm_num⟩

private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 := by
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
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 := by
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
private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_1551
  · exact exists_1552
  · exact exists_1553
  · exact exists_1554
  · exact exists_1555
  · exact exists_1556
  · exact exists_1557
  · exact exists_1558
  · exact exists_1559
  · exact exists_1560
  · exact exists_1561
  · exact exists_1562
  · exact exists_1563
  · exact exists_1564
  · exact exists_1565
  · exact exists_1566
  · exact exists_1567
  · exact exists_1568
  · exact exists_1569
  · exact exists_1570
  · exact exists_1571
  · exact exists_1572
  · exact exists_1573
  · exact exists_1574
  · exact exists_1575
private theorem block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 := by
  interval_cases n
  · exact exists_1576
  · exact exists_1577
  · exact exists_1578
  · exact exists_1579
  · exact exists_1580
  · exact exists_1581
  · exact exists_1582
  · exact exists_1583
  · exact exists_1584
  · exact exists_1585
  · exact exists_1586
  · exact exists_1587
  · exact exists_1588
  · exact exists_1589
  · exact exists_1590
  · exact exists_1591
  · exact exists_1592
  · exact exists_1593
  · exact exists_1594
  · exact exists_1595
  · exact exists_1596
  · exact exists_1597
  · exact exists_1598
  · exact exists_1599
  · exact exists_1600

private theorem of_range (n : ℕ) (hlo : 1451 ≤ n) (hN : n ≤ 1600) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2 := by
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact block_1451_1475 n hlo (Nat.lt_succ_iff.mp h1476)
  rcases Nat.lt_or_ge n 1501 with h1501 | h1501
  · exact block_1476_1500 n h1476 (Nat.lt_succ_iff.mp h1501)
  rcases Nat.lt_or_ge n 1526 with h1526 | h1526
  · exact block_1501_1525 n h1501 (Nat.lt_succ_iff.mp h1526)
  rcases Nat.lt_or_ge n 1551 with h1551 | h1551
  · exact block_1526_1550 n h1526 (Nat.lt_succ_iff.mp h1551)
  rcases Nat.lt_or_ge n 1576 with h1576 | h1576
  · exact block_1551_1575 n h1551 (Nat.lt_succ_iff.mp h1576)
  exact block_1576_1600 n h1576 hN

def H1 : Prop := ∀ n : ℕ, 1450 < n → n ≤ 1600 → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2

def H2 : Prop := ∀ n : ℕ, 1600 < n → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y - 1) + z * (3 * z + 1) / 2

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1451 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a256855_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1600
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a256855_R2_H2_R1_H2_R1_H2_R1_H2_R1
