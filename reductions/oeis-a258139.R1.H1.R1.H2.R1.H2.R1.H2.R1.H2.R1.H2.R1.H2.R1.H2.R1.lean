import OMAReductions.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a258139.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1600 (cases in [1451, 1600]). -/

namespace OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1451 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1451 + r :=
  ⟨0, 2, 1447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1452 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1452 + r :=
  ⟨0, 5, 1427, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1453 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1453 + r :=
  ⟨1, 5, 1429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1454 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1454 + r :=
  ⟨0, 5, 1429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1455 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1455 + r :=
  ⟨0, 2, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1456 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1456 + r :=
  ⟨0, 3, 1447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1457 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1457 + r :=
  ⟨0, 2, 1453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1458 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1458 + r :=
  ⟨0, 5, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1459 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1459 + r :=
  ⟨1, 3, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1460 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1460 + r :=
  ⟨0, 3, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1461 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1461 + r :=
  ⟨1, 3, 1453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1462 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1462 + r :=
  ⟨0, 3, 1453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1463 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1463 + r :=
  ⟨0, 2, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1464 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1464 + r :=
  ⟨0, 5, 1439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1465 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1465 + r :=
  ⟨1, 13, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1466 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1466 + r :=
  ⟨0, 13, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1467 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1467 + r :=
  ⟨1, 3, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1468 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1468 + r :=
  ⟨0, 3, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1469 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1469 + r :=
  ⟨1, 13, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1470 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1470 + r :=
  ⟨0, 13, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1471 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1471 + r :=
  ⟨1, 5, 1447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1472 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1472 + r :=
  ⟨0, 5, 1447, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1473 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1473 + r :=
  ⟨2, 2, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1474 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1474 + r :=
  ⟨1, 2, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1475 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1475 + r :=
  ⟨0, 2, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1476 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1476 + r :=
  ⟨0, 5, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1477 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1477 + r :=
  ⟨1, 5, 1453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1478 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1478 + r :=
  ⟨0, 5, 1453, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1479 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1479 + r :=
  ⟨1, 3, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1480 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1480 + r :=
  ⟨0, 3, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1481 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1481 + r :=
  ⟨1, 7, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1482 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1482 + r :=
  ⟨0, 7, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1483 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1483 + r :=
  ⟨1, 5, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1484 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1484 + r :=
  ⟨0, 5, 1459, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1485 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1485 + r :=
  ⟨0, 2, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1486 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1486 + r :=
  ⟨1, 2, 1483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1487 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1487 + r :=
  ⟨0, 2, 1483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1488 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1488 + r :=
  ⟨0, 7, 1439, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1489 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1489 + r :=
  ⟨1, 3, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1490 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1490 + r :=
  ⟨0, 3, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1491 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1491 + r :=
  ⟨0, 2, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1492 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1492 + r :=
  ⟨0, 3, 1483, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1493 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1493 + r :=
  ⟨0, 2, 1489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1494 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1494 + r :=
  ⟨0, 11, 1373, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1495 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1495 + r :=
  ⟨1, 3, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1496 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1496 + r :=
  ⟨0, 3, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1497 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1497 + r :=
  ⟨0, 2, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1498 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1498 + r :=
  ⟨0, 3, 1489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1499 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1499 + r :=
  ⟨1, 7, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1500 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1500 + r :=
  ⟨0, 7, 1451, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1501 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1501 + r :=
  ⟨1, 3, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1502 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1502 + r :=
  ⟨0, 3, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1503 + r :=
  ⟨0, 2, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1504 + r :=
  ⟨2, 5, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1505 + r :=
  ⟨1, 5, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1506 + r :=
  ⟨0, 5, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1507 + r :=
  ⟨1, 3, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1508 + r :=
  ⟨0, 3, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1509 + r :=
  ⟨3, 5, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1510 + r :=
  ⟨2, 5, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1511 + r :=
  ⟨1, 5, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1512 + r :=
  ⟨0, 5, 1487, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1513 + r :=
  ⟨1, 5, 1489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1514 + r :=
  ⟨0, 5, 1489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1515 + r :=
  ⟨0, 2, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1516 + r :=
  ⟨2, 5, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1517 + r :=
  ⟨1, 5, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1518 + r :=
  ⟨0, 5, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1519 + r :=
  ⟨1, 3, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1520 + r :=
  ⟨0, 3, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1521 + r :=
  ⟨3, 5, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1522 + r :=
  ⟨2, 5, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1523 + r :=
  ⟨1, 5, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1524 + r :=
  ⟨0, 5, 1499, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1525 + r :=
  ⟨1, 17, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1526 + r :=
  ⟨0, 17, 1237, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1527 + r :=
  ⟨0, 2, 1523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1528 + r :=
  ⟨2, 7, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1529 + r :=
  ⟨1, 7, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1530 + r :=
  ⟨0, 7, 1481, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1531 + r :=
  ⟨1, 3, 1523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1532 + r :=
  ⟨0, 3, 1523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1533 + r :=
  ⟨2, 2, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1534 + r :=
  ⟨1, 2, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1535 + r :=
  ⟨0, 2, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1536 + r :=
  ⟨0, 5, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1537 + r :=
  ⟨1, 7, 1489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1538 + r :=
  ⟨0, 7, 1489, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1539 + r :=
  ⟨1, 3, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1540 + r :=
  ⟨0, 3, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1541 + r :=
  ⟨1, 7, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1542 + r :=
  ⟨0, 7, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1543 + r :=
  ⟨1, 11, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1544 + r :=
  ⟨0, 11, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1545 + r :=
  ⟨2, 2, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1546 + r :=
  ⟨1, 2, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1547 + r :=
  ⟨0, 2, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1548 + r :=
  ⟨0, 5, 1523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1549 + r :=
  ⟨1, 11, 1429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1550 + r :=
  ⟨0, 11, 1429, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1551 + r :=
  ⟨1, 3, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1552 + r :=
  ⟨0, 3, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1553 + r :=
  ⟨0, 2, 1549, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1554 + r :=
  ⟨0, 11, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1555 + r :=
  ⟨1, 5, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1556 + r :=
  ⟨0, 5, 1531, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1557 + r :=
  ⟨0, 2, 1553, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1558 + r :=
  ⟨0, 3, 1549, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1559 + r :=
  ⟨1, 7, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1560 + r :=
  ⟨0, 7, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1561 + r :=
  ⟨1, 3, 1553, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1562 + r :=
  ⟨0, 3, 1553, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1563 + r :=
  ⟨0, 2, 1559, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1564 + r :=
  ⟨2, 17, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1565 + r :=
  ⟨1, 17, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1566 + r :=
  ⟨0, 17, 1277, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1567 + r :=
  ⟨1, 3, 1559, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1568 + r :=
  ⟨0, 3, 1559, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1569 + r :=
  ⟨2, 2, 1567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1570 + r :=
  ⟨1, 2, 1567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1571 + r :=
  ⟨0, 2, 1567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1572 + r :=
  ⟨0, 7, 1523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1573 + r :=
  ⟨1, 5, 1549, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1574 + r :=
  ⟨0, 5, 1549, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1575 + r :=
  ⟨0, 2, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1576 + r :=
  ⟨0, 3, 1567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1577 + r :=
  ⟨1, 5, 1553, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1578 + r :=
  ⟨0, 5, 1553, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1579 + r :=
  ⟨1, 3, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1580 + r :=
  ⟨0, 3, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1581 + r :=
  ⟨2, 2, 1579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1582 + r :=
  ⟨1, 2, 1579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1583 + r :=
  ⟨0, 2, 1579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1584 + r :=
  ⟨0, 5, 1559, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1585 + r :=
  ⟨1, 17, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1586 + r :=
  ⟨0, 17, 1297, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1587 + r :=
  ⟨0, 2, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1588 + r :=
  ⟨0, 3, 1579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1589 + r :=
  ⟨1, 17, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1590 + r :=
  ⟨0, 17, 1301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1591 + r :=
  ⟨1, 3, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1592 + r :=
  ⟨0, 3, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1593 + r :=
  ⟨3, 5, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1594 + r :=
  ⟨2, 5, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1595 + r :=
  ⟨1, 5, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1596 + r :=
  ⟨0, 5, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1597 + r :=
  ⟨1, 7, 1549, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1598 + r :=
  ⟨0, 7, 1549, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1599 + r :=
  ⟨2, 2, 1597, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1600 + r :=
  ⟨1, 2, 1597, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1451_1475 (n : ℕ) (hlo : 1451 ≤ n) (hhi : n ≤ 1475) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1476_1500 (n : ℕ) (hlo : 1476 ≤ n) (hhi : n ≤ 1500) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1501_1525 (n : ℕ) (hlo : 1501 ≤ n) (hhi : n ≤ 1525) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1526_1550 (n : ℕ) (hlo : 1526 ≤ n) (hhi : n ≤ 1550) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1551_1575 (n : ℕ) (hlo : 1551 ≤ n) (hhi : n ≤ 1575) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1576_1600 (n : ℕ) (hlo : 1576 ≤ n) (hhi : n ≤ 1600) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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

private theorem of_range (n : ℕ) (hlo : 1451 ≤ n) (hN : n ≤ 1600) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  rcases Nat.lt_or_ge n 1476 with h1476 | h1476
  · exact block_1451_1475 n hlo (Nat.lt_succ_iff.mp h1476) h0
  rcases Nat.lt_or_ge n 1501 with h1501 | h1501
  · exact block_1476_1500 n h1476 (Nat.lt_succ_iff.mp h1501) h0
  rcases Nat.lt_or_ge n 1526 with h1526 | h1526
  · exact block_1501_1525 n h1501 (Nat.lt_succ_iff.mp h1526) h0
  rcases Nat.lt_or_ge n 1551 with h1551 | h1551
  · exact block_1526_1550 n h1526 (Nat.lt_succ_iff.mp h1551) h0
  rcases Nat.lt_or_ge n 1576 with h1576 | h1576
  · exact block_1551_1575 n h1551 (Nat.lt_succ_iff.mp h1576) h0
  exact block_1576_1600 n h1576 hN h0

def H1 : Prop := ∀ n : ℕ, 1450 < n → n ≤ 1600 → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

def H2 : Prop := ∀ n : ℕ, 1600 < n → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1451 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1600
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
