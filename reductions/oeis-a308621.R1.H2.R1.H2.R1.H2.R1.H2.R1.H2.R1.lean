import OMAReductions.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a308621.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1620 (cases in [1471, 1620]). -/

namespace OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1471 : ∃ a b c d : ℕ, 1471 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 45, 0, 0, by norm_num⟩
private theorem exists_1472 : ∃ a b c d : ℕ, 1472 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 45, 1, 0, by norm_num⟩
private theorem exists_1473 : ∃ a b c d : ℕ, 1473 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 52, 2, 0, by norm_num⟩
private theorem exists_1474 : ∃ a b c d : ℕ, 1474 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 45, 2, 0, by norm_num⟩
private theorem exists_1475 : ∃ a b c d : ℕ, 1475 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 43, 0, 0, by norm_num⟩
private theorem exists_1476 : ∃ a b c d : ℕ, 1476 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 43, 1, 0, by norm_num⟩
private theorem exists_1477 : ∃ a b c d : ℕ, 1477 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 53, 0, 0, by norm_num⟩
private theorem exists_1478 : ∃ a b c d : ℕ, 1478 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 53, 1, 0, by norm_num⟩
private theorem exists_1479 : ∃ a b c d : ℕ, 1479 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 49, 0, 0, by norm_num⟩
private theorem exists_1480 : ∃ a b c d : ℕ, 1480 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 51, 0, 0, by norm_num⟩
private theorem exists_1481 : ∃ a b c d : ℕ, 1481 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 51, 1, 0, by norm_num⟩
private theorem exists_1482 : ∃ a b c d : ℕ, 1482 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 49, 2, 0, by norm_num⟩
private theorem exists_1483 : ∃ a b c d : ℕ, 1483 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 38, 0, 0, by norm_num⟩
private theorem exists_1484 : ∃ a b c d : ℕ, 1484 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 52, 0, 0, by norm_num⟩
private theorem exists_1485 : ∃ a b c d : ℕ, 1485 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 52, 1, 0, by norm_num⟩
private theorem exists_1486 : ∃ a b c d : ℕ, 1486 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 54, 0, 0, by norm_num⟩
private theorem exists_1487 : ∃ a b c d : ℕ, 1487 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 54, 0, 0, by norm_num⟩
private theorem exists_1488 : ∃ a b c d : ℕ, 1488 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 46, 0, 0, by norm_num⟩
private theorem exists_1489 : ∃ a b c d : ℕ, 1489 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 54, 0, 0, by norm_num⟩
private theorem exists_1490 : ∃ a b c d : ℕ, 1490 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 54, 1, 0, by norm_num⟩
private theorem exists_1491 : ∃ a b c d : ℕ, 1491 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 46, 2, 0, by norm_num⟩
private theorem exists_1492 : ∃ a b c d : ℕ, 1492 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 54, 0, 0, by norm_num⟩
private theorem exists_1493 : ∃ a b c d : ℕ, 1493 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 54, 1, 0, by norm_num⟩
private theorem exists_1494 : ∃ a b c d : ℕ, 1494 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 54, 3, 0, by norm_num⟩
private theorem exists_1495 : ∃ a b c d : ℕ, 1495 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 54, 2, 0, by norm_num⟩
private theorem exists_1496 : ∃ a b c d : ℕ, 1496 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 54, 0, 0, by norm_num⟩
private theorem exists_1497 : ∃ a b c d : ℕ, 1497 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 54, 1, 0, by norm_num⟩
private theorem exists_1498 : ∃ a b c d : ℕ, 1498 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 53, 0, 0, by norm_num⟩
private theorem exists_1499 : ∃ a b c d : ℕ, 1499 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 52, 0, 0, by norm_num⟩
private theorem exists_1500 : ∃ a b c d : ℕ, 1500 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 52, 1, 0, by norm_num⟩
private theorem exists_1501 : ∃ a b c d : ℕ, 1501 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 54, 0, 0, by norm_num⟩
private theorem exists_1502 : ∃ a b c d : ℕ, 1502 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 49, 0, 0, by norm_num⟩
private theorem exists_1503 : ∃ a b c d : ℕ, 1503 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 49, 1, 0, by norm_num⟩
private theorem exists_1504 : ∃ a b c d : ℕ, 1504 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 54, 2, 0, by norm_num⟩
private theorem exists_1505 : ∃ a b c d : ℕ, 1505 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 49, 2, 0, by norm_num⟩
private theorem exists_1506 : ∃ a b c d : ℕ, 1506 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 52, 3, 0, by norm_num⟩
private theorem exists_1507 : ∃ a b c d : ℕ, 1507 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 54, 0, 0, by norm_num⟩
private theorem exists_1508 : ∃ a b c d : ℕ, 1508 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 43, 0, 0, by norm_num⟩
private theorem exists_1509 : ∃ a b c d : ℕ, 1509 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 43, 1, 0, by norm_num⟩
private theorem exists_1510 : ∃ a b c d : ℕ, 1510 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 53, 0, 0, by norm_num⟩
private theorem exists_1511 : ∃ a b c d : ℕ, 1511 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 53, 1, 0, by norm_num⟩
private theorem exists_1512 : ∃ a b c d : ℕ, 1512 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 52, 7, 0, by norm_num⟩
private theorem exists_1513 : ∃ a b c d : ℕ, 1513 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 53, 2, 0, by norm_num⟩
private theorem exists_1514 : ∃ a b c d : ℕ, 1514 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 54, 0, 0, by norm_num⟩
private theorem exists_1515 : ∃ a b c d : ℕ, 1515 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 52, 0, 0, by norm_num⟩
private theorem exists_1516 : ∃ a b c d : ℕ, 1516 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 52, 1, 0, by norm_num⟩
private theorem exists_1517 : ∃ a b c d : ℕ, 1517 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 51, 0, 0, by norm_num⟩
private theorem exists_1518 : ∃ a b c d : ℕ, 1518 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 51, 1, 0, by norm_num⟩
private theorem exists_1519 : ∃ a b c d : ℕ, 1519 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 44, 0, 0, by norm_num⟩
private theorem exists_1520 : ∃ a b c d : ℕ, 1520 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 44, 1, 0, by norm_num⟩
private theorem exists_1521 : ∃ a b c d : ℕ, 1521 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 54, 3, 0, by norm_num⟩
private theorem exists_1522 : ∃ a b c d : ℕ, 1522 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 54, 0, 0, by norm_num⟩
private theorem exists_1523 : ∃ a b c d : ℕ, 1523 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 53, 0, 0, by norm_num⟩
private theorem exists_1524 : ∃ a b c d : ℕ, 1524 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 40, 0, 0, by norm_num⟩
private theorem exists_1525 : ∃ a b c d : ℕ, 1525 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 40, 1, 0, by norm_num⟩
private theorem exists_1526 : ∃ a b c d : ℕ, 1526 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 49, 0, 0, by norm_num⟩
private theorem exists_1527 : ∃ a b c d : ℕ, 1527 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 49, 1, 0, by norm_num⟩
private theorem exists_1528 : ∃ a b c d : ℕ, 1528 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 48, 0, 0, by norm_num⟩
private theorem exists_1529 : ∃ a b c d : ℕ, 1529 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 50, 0, 0, by norm_num⟩
private theorem exists_1530 : ∃ a b c d : ℕ, 1530 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 50, 1, 0, by norm_num⟩
private theorem exists_1531 : ∃ a b c d : ℕ, 1531 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 54, 0, 0, by norm_num⟩
private theorem exists_1532 : ∃ a b c d : ℕ, 1532 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 52, 0, 0, by norm_num⟩
private theorem exists_1533 : ∃ a b c d : ℕ, 1533 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 52, 1, 0, by norm_num⟩
private theorem exists_1534 : ∃ a b c d : ℕ, 1534 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 42, 0, 0, by norm_num⟩
private theorem exists_1535 : ∃ a b c d : ℕ, 1535 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 47, 0, 0, by norm_num⟩
private theorem exists_1536 : ∃ a b c d : ℕ, 1536 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 47, 1, 0, by norm_num⟩
private theorem exists_1537 : ∃ a b c d : ℕ, 1537 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 53, 0, 0, by norm_num⟩
private theorem exists_1538 : ∃ a b c d : ℕ, 1538 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 53, 1, 0, by norm_num⟩
private theorem exists_1539 : ∃ a b c d : ℕ, 1539 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 52, 3, 0, by norm_num⟩
private theorem exists_1540 : ∃ a b c d : ℕ, 1540 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 53, 2, 0, by norm_num⟩
private theorem exists_1541 : ∃ a b c d : ℕ, 1541 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 55, 0, 0, by norm_num⟩
private theorem exists_1542 : ∃ a b c d : ℕ, 1542 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 55, 0, 0, by norm_num⟩
private theorem exists_1543 : ∃ a b c d : ℕ, 1543 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 55, 1, 0, by norm_num⟩
private theorem exists_1544 : ∃ a b c d : ℕ, 1544 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 55, 0, 0, by norm_num⟩
private theorem exists_1545 : ∃ a b c d : ℕ, 1545 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 55, 1, 0, by norm_num⟩
private theorem exists_1546 : ∃ a b c d : ℕ, 1546 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 54, 4, 0, by norm_num⟩
private theorem exists_1547 : ∃ a b c d : ℕ, 1547 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 55, 0, 0, by norm_num⟩
private theorem exists_1548 : ∃ a b c d : ℕ, 1548 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 55, 1, 0, by norm_num⟩
private theorem exists_1549 : ∃ a b c d : ℕ, 1549 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 55, 3, 0, by norm_num⟩
private theorem exists_1550 : ∃ a b c d : ℕ, 1550 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 52, 0, 0, by norm_num⟩
private theorem exists_1551 : ∃ a b c d : ℕ, 1551 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 55, 0, 0, by norm_num⟩
private theorem exists_1552 : ∃ a b c d : ℕ, 1552 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 54, 0, 0, by norm_num⟩
private theorem exists_1553 : ∃ a b c d : ℕ, 1553 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 54, 1, 0, by norm_num⟩
private theorem exists_1554 : ∃ a b c d : ℕ, 1554 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 55, 2, 0, by norm_num⟩
private theorem exists_1555 : ∃ a b c d : ℕ, 1555 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 48, 0, 0, by norm_num⟩
private theorem exists_1556 : ∃ a b c d : ℕ, 1556 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 55, 0, 0, by norm_num⟩
private theorem exists_1557 : ∃ a b c d : ℕ, 1557 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 55, 1, 0, by norm_num⟩
private theorem exists_1558 : ∃ a b c d : ℕ, 1558 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 51, 0, 0, by norm_num⟩
private theorem exists_1559 : ∃ a b c d : ℕ, 1559 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 51, 1, 0, by norm_num⟩
private theorem exists_1560 : ∃ a b c d : ℕ, 1560 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 50, 5, 0, by norm_num⟩
private theorem exists_1561 : ∃ a b c d : ℕ, 1561 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨39, 39, 0, 0, by norm_num⟩
private theorem exists_1562 : ∃ a b c d : ℕ, 1562 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 55, 0, 0, by norm_num⟩
private theorem exists_1563 : ∃ a b c d : ℕ, 1563 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 55, 1, 0, by norm_num⟩
private theorem exists_1564 : ∃ a b c d : ℕ, 1564 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 54, 0, 0, by norm_num⟩
private theorem exists_1565 : ∃ a b c d : ℕ, 1565 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 41, 0, 0, by norm_num⟩
private theorem exists_1566 : ∃ a b c d : ℕ, 1566 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 41, 1, 0, by norm_num⟩
private theorem exists_1567 : ∃ a b c d : ℕ, 1567 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 54, 2, 0, by norm_num⟩
private theorem exists_1568 : ∃ a b c d : ℕ, 1568 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 53, 0, 0, by norm_num⟩
private theorem exists_1569 : ∃ a b c d : ℕ, 1569 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 55, 0, 0, by norm_num⟩
private theorem exists_1570 : ∃ a b c d : ℕ, 1570 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 42, 0, 0, by norm_num⟩
private theorem exists_1571 : ∃ a b c d : ℕ, 1571 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 42, 1, 0, by norm_num⟩
private theorem exists_1572 : ∃ a b c d : ℕ, 1572 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 55, 2, 0, by norm_num⟩
private theorem exists_1573 : ∃ a b c d : ℕ, 1573 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 42, 2, 0, by norm_num⟩
private theorem exists_1574 : ∃ a b c d : ℕ, 1574 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 53, 7, 0, by norm_num⟩
private theorem exists_1575 : ∃ a b c d : ℕ, 1575 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 53, 3, 0, by norm_num⟩
private theorem exists_1576 : ∃ a b c d : ℕ, 1576 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 50, 0, 0, by norm_num⟩
private theorem exists_1577 : ∃ a b c d : ℕ, 1577 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 55, 0, 0, by norm_num⟩
private theorem exists_1578 : ∃ a b c d : ℕ, 1578 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 46, 0, 0, by norm_num⟩
private theorem exists_1579 : ∃ a b c d : ℕ, 1579 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 46, 1, 0, by norm_num⟩
private theorem exists_1580 : ∃ a b c d : ℕ, 1580 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 51, 0, 0, by norm_num⟩
private theorem exists_1581 : ∃ a b c d : ℕ, 1581 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 51, 1, 0, by norm_num⟩
private theorem exists_1582 : ∃ a b c d : ℕ, 1582 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 55, 5, 0, by norm_num⟩
private theorem exists_1583 : ∃ a b c d : ℕ, 1583 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 48, 0, 0, by norm_num⟩
private theorem exists_1584 : ∃ a b c d : ℕ, 1584 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 48, 1, 0, by norm_num⟩
private theorem exists_1585 : ∃ a b c d : ℕ, 1585 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 53, 0, 0, by norm_num⟩
private theorem exists_1586 : ∃ a b c d : ℕ, 1586 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 55, 0, 0, by norm_num⟩
private theorem exists_1587 : ∃ a b c d : ℕ, 1587 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 55, 1, 0, by norm_num⟩
private theorem exists_1588 : ∃ a b c d : ℕ, 1588 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 53, 2, 0, by norm_num⟩
private theorem exists_1589 : ∃ a b c d : ℕ, 1589 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 52, 0, 0, by norm_num⟩
private theorem exists_1590 : ∃ a b c d : ℕ, 1590 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 52, 1, 0, by norm_num⟩
private theorem exists_1591 : ∃ a b c d : ℕ, 1591 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 54, 0, 0, by norm_num⟩
private theorem exists_1592 : ∃ a b c d : ℕ, 1592 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 54, 1, 0, by norm_num⟩
private theorem exists_1593 : ∃ a b c d : ℕ, 1593 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 55, 3, 0, by norm_num⟩
private theorem exists_1594 : ∃ a b c d : ℕ, 1594 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 47, 0, 0, by norm_num⟩
private theorem exists_1595 : ∃ a b c d : ℕ, 1595 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 47, 1, 0, by norm_num⟩
private theorem exists_1596 : ∃ a b c d : ℕ, 1596 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 55, 0, 0, by norm_num⟩
private theorem exists_1597 : ∃ a b c d : ℕ, 1597 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 56, 0, 0, by norm_num⟩
private theorem exists_1598 : ∃ a b c d : ℕ, 1598 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 56, 0, 0, by norm_num⟩
private theorem exists_1599 : ∃ a b c d : ℕ, 1599 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 56, 1, 0, by norm_num⟩
private theorem exists_1600 : ∃ a b c d : ℕ, 1600 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 56, 0, 0, by norm_num⟩
private theorem exists_1601 : ∃ a b c d : ℕ, 1601 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 50, 0, 0, by norm_num⟩
private theorem exists_1602 : ∃ a b c d : ℕ, 1602 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 50, 1, 0, by norm_num⟩
private theorem exists_1603 : ∃ a b c d : ℕ, 1603 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 56, 0, 0, by norm_num⟩
private theorem exists_1604 : ∃ a b c d : ℕ, 1604 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 49, 0, 0, by norm_num⟩
private theorem exists_1605 : ∃ a b c d : ℕ, 1605 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 49, 1, 0, by norm_num⟩
private theorem exists_1606 : ∃ a b c d : ℕ, 1606 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 54, 0, 0, by norm_num⟩
private theorem exists_1607 : ∃ a b c d : ℕ, 1607 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 56, 0, 0, by norm_num⟩
private theorem exists_1608 : ∃ a b c d : ℕ, 1608 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 56, 1, 0, by norm_num⟩
private theorem exists_1609 : ∃ a b c d : ℕ, 1609 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 54, 2, 0, by norm_num⟩
private theorem exists_1610 : ∃ a b c d : ℕ, 1610 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 52, 0, 0, by norm_num⟩
private theorem exists_1611 : ∃ a b c d : ℕ, 1611 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 52, 1, 0, by norm_num⟩
private theorem exists_1612 : ∃ a b c d : ℕ, 1612 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 56, 0, 0, by norm_num⟩
private theorem exists_1613 : ∃ a b c d : ℕ, 1613 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 43, 0, 0, by norm_num⟩
private theorem exists_1614 : ∃ a b c d : ℕ, 1614 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 43, 1, 0, by norm_num⟩
private theorem exists_1615 : ∃ a b c d : ℕ, 1615 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 56, 2, 0, by norm_num⟩
private theorem exists_1616 : ∃ a b c d : ℕ, 1616 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 43, 2, 0, by norm_num⟩
private theorem exists_1617 : ∃ a b c d : ℕ, 1617 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 52, 3, 0, by norm_num⟩
private theorem exists_1618 : ∃ a b c d : ℕ, 1618 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 56, 0, 0, by norm_num⟩
private theorem exists_1619 : ∃ a b c d : ℕ, 1619 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 55, 0, 0, by norm_num⟩
private theorem exists_1620 : ∃ a b c d : ℕ, 1620 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 55, 1, 0, by norm_num⟩

private theorem block_1471_1495 (n : ℕ) (hlo : 1471 ≤ n) (hhi : n ≤ 1495) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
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
private theorem block_1496_1520 (n : ℕ) (hlo : 1496 ≤ n) (hhi : n ≤ 1520) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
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
private theorem block_1521_1545 (n : ℕ) (hlo : 1521 ≤ n) (hhi : n ≤ 1545) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1521
  · exact exists_1522
  · exact exists_1523
  · exact exists_1524
  · exact exists_1525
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
private theorem block_1546_1570 (n : ℕ) (hlo : 1546 ≤ n) (hhi : n ≤ 1570) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1546
  · exact exists_1547
  · exact exists_1548
  · exact exists_1549
  · exact exists_1550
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
private theorem block_1571_1595 (n : ℕ) (hlo : 1571 ≤ n) (hhi : n ≤ 1595) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1571
  · exact exists_1572
  · exact exists_1573
  · exact exists_1574
  · exact exists_1575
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
private theorem block_1596_1620 (n : ℕ) (hlo : 1596 ≤ n) (hhi : n ≤ 1620) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1596
  · exact exists_1597
  · exact exists_1598
  · exact exists_1599
  · exact exists_1600
  · exact exists_1601
  · exact exists_1602
  · exact exists_1603
  · exact exists_1604
  · exact exists_1605
  · exact exists_1606
  · exact exists_1607
  · exact exists_1608
  · exact exists_1609
  · exact exists_1610
  · exact exists_1611
  · exact exists_1612
  · exact exists_1613
  · exact exists_1614
  · exact exists_1615
  · exact exists_1616
  · exact exists_1617
  · exact exists_1618
  · exact exists_1619
  · exact exists_1620

private theorem of_range (n : ℕ) (hlo : 1471 ≤ n) (hN : n ≤ 1620) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  rcases Nat.lt_or_ge n 1496 with h1496 | h1496
  · exact block_1471_1495 n hlo (Nat.lt_succ_iff.mp h1496)
  rcases Nat.lt_or_ge n 1521 with h1521 | h1521
  · exact block_1496_1520 n h1496 (Nat.lt_succ_iff.mp h1521)
  rcases Nat.lt_or_ge n 1546 with h1546 | h1546
  · exact block_1521_1545 n h1521 (Nat.lt_succ_iff.mp h1546)
  rcases Nat.lt_or_ge n 1571 with h1571 | h1571
  · exact block_1546_1570 n h1546 (Nat.lt_succ_iff.mp h1571)
  rcases Nat.lt_or_ge n 1596 with h1596 | h1596
  · exact block_1571_1595 n h1571 (Nat.lt_succ_iff.mp h1596)
  exact block_1596_1620 n h1596 hN

def H1 : Prop := ∀ n : ℕ, 1470 < n → n ≤ 1620 → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

def H2 : Prop := ∀ n : ℕ, 1620 < n → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1471 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1620
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
