import OMAReductions.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a282135.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1651 (cases in [1502, 1651]). -/

namespace OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1502 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1502 :=
  ⟨2, 1499, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1503 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1503 :=
  ⟨1, 1501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1504 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1504 :=
  ⟨2, 1501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1505 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1505 :=
  ⟨3, 1501, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1506 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1506 :=
  ⟨1, 1504, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1507 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1507 :=
  ⟨2, 1504, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1508 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1508 :=
  ⟨1, 1506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1509 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1509 :=
  ⟨2, 1506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1510 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1510 :=
  ⟨3, 1506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1511 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1511 :=
  ⟨1, 1509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1512 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1512 :=
  ⟨2, 1509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1513 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1513 :=
  ⟨3, 1509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1514 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1514 :=
  ⟨7, 1506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1515 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1515 :=
  ⟨5, 1509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1516 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1516 :=
  ⟨6, 1509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1517 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1517 :=
  ⟨7, 1509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1518 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1518 :=
  ⟨11, 1506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1519 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1519 :=
  ⟨12, 1506, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1520 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1520 :=
  ⟨10, 1509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1521 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1521 :=
  ⟨11, 1509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1522 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1522 :=
  ⟨12, 1509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1523 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1523 :=
  ⟨13, 1509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1524 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1524 :=
  ⟨1, 1522, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1525 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1525 :=
  ⟨2, 1522, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1526 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1526 :=
  ⟨3, 1522, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1527 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1527 :=
  ⟨17, 1509, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1528 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1528 :=
  ⟨1, 1526, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1529 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1529 :=
  ⟨2, 1526, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1530 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1530 :=
  ⟨1, 1528, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1531 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1531 :=
  ⟨2, 1528, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1532 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1532 :=
  ⟨3, 1528, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1533 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1533 :=
  ⟨6, 1526, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1534 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1534 :=
  ⟨5, 1528, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1535 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1535 :=
  ⟨1, 1533, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1536 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1536 :=
  ⟨1, 1534, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1537 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1537 :=
  ⟨2, 1534, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1538 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1538 :=
  ⟨1, 1536, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1539 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1539 :=
  ⟨1, 1537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1540 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1540 :=
  ⟨2, 1537, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1541 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1541 :=
  ⟨1, 1539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1542 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1542 :=
  ⟨2, 1539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1543 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1543 :=
  ⟨3, 1539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1544 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1544 :=
  ⟨1, 1542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1545 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1545 :=
  ⟨2, 1542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1546 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1546 :=
  ⟨3, 1542, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1547 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1547 :=
  ⟨7, 1539, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1548 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1548 :=
  ⟨1, 1546, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1549 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1549 :=
  ⟨2, 1546, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1550 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1550 :=
  ⟨1, 1548, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1551 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1551 :=
  ⟨2, 1548, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1552 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1552 :=
  ⟨3, 1548, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1553 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1553 :=
  ⟨1, 1551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1554 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1554 :=
  ⟨2, 1551, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1555 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1555 :=
  ⟨1, 1553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1556 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1556 :=
  ⟨2, 1553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1557 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1557 :=
  ⟨3, 1553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1558 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1558 :=
  ⟨1, 1556, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1559 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1559 :=
  ⟨2, 1556, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1560 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1560 :=
  ⟨3, 1556, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1561 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1561 :=
  ⟨7, 1553, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1562 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1562 :=
  ⟨5, 1556, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1563 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1563 :=
  ⟨1, 1561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1564 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1564 :=
  ⟨1, 1562, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1565 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1565 :=
  ⟨2, 1562, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1566 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1566 :=
  ⟨3, 1562, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1567 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1567 :=
  ⟨5, 1561, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1568 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1568 :=
  ⟨5, 1562, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1569 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1569 :=
  ⟨6, 1562, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1570 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1570 :=
  ⟨1, 1568, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1571 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1571 :=
  ⟨1, 1569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1572 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1572 :=
  ⟨2, 1569, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1573 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1573 :=
  ⟨1, 1571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1574 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1574 :=
  ⟨1, 1572, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1575 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1575 :=
  ⟨2, 1572, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1576 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1576 :=
  ⟨3, 1572, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1577 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1577 :=
  ⟨5, 1571, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1578 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1578 :=
  ⟨1, 1576, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1579 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1579 :=
  ⟨1, 1577, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1580 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1580 :=
  ⟨1, 1578, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1581 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1581 :=
  ⟨1, 1579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1582 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1582 :=
  ⟨2, 1579, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1583 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1583 :=
  ⟨1, 1581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1584 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1584 :=
  ⟨1, 1582, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1585 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1585 :=
  ⟨2, 1582, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1586 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1586 :=
  ⟨3, 1582, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1587 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1587 :=
  ⟨5, 1581, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1588 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1588 :=
  ⟨1, 1586, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1589 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1589 :=
  ⟨2, 1586, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1590 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1590 :=
  ⟨1, 1588, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1591 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1591 :=
  ⟨1, 1589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1592 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1592 :=
  ⟨2, 1589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1593 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1593 :=
  ⟨1, 1591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1594 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1594 :=
  ⟨2, 1591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1595 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1595 :=
  ⟨3, 1591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1596 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1596 :=
  ⟨6, 1589, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1597 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1597 :=
  ⟨5, 1591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1598 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1598 :=
  ⟨6, 1591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1599 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1599 :=
  ⟨1, 1597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1600 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1600 :=
  ⟨2, 1597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1601 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1601 :=
  ⟨3, 1597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1602 :=
  ⟨10, 1591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1603 :=
  ⟨5, 1597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1604 :=
  ⟨6, 1597, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1605 :=
  ⟨1, 1603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1606 :=
  ⟨1, 1604, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1607 :=
  ⟨2, 1604, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1608 :=
  ⟨3, 1604, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1609 :=
  ⟨5, 1603, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1610 :=
  ⟨5, 1604, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1611 :=
  ⟨6, 1604, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1612 :=
  ⟨7, 1604, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1613 :=
  ⟨21, 1591, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1614 :=
  ⟨1, 1612, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1615 :=
  ⟨2, 1612, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1616 :=
  ⟨1, 1614, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1617 :=
  ⟨2, 1614, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1618 :=
  ⟨3, 1614, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1619 :=
  ⟨6, 1612, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1620 :=
  ⟨5, 1614, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1621 :=
  ⟨1, 1619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1622 :=
  ⟨2, 1619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1623 :=
  ⟨3, 1619, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1624 :=
  ⟨11, 1612, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1625 :=
  ⟨1, 1623, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1626 :=
  ⟨1, 1624, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1627 :=
  ⟨2, 1624, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1628 :=
  ⟨3, 1624, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1629 :=
  ⟨1, 1627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1630 :=
  ⟨2, 1627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1631 :=
  ⟨3, 1627, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1632 :=
  ⟨7, 1624, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1633 :=
  ⟨1, 1631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1634 :=
  ⟨2, 1631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1635 :=
  ⟨1, 1633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1636 :=
  ⟨2, 1633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1637 :=
  ⟨3, 1633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1638 :=
  ⟨6, 1631, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1639 :=
  ⟨5, 1633, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1640 :=
  ⟨1, 1638, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1641 :=
  ⟨1, 1639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1642 :=
  ⟨2, 1639, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1643 :=
  ⟨1, 1641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1644 :=
  ⟨1, 1642, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1645 :=
  ⟨2, 1642, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1646 :=
  ⟨3, 1642, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1647 :=
  ⟨5, 1641, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1648 :=
  ⟨5, 1642, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1649 :=
  ⟨1, 1647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1650 :=
  ⟨2, 1647, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 : ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = 1651 :=
  ⟨3, 1647, by norm_num, by norm_num, by norm_num⟩

private theorem block_1502_1526 (k : ℕ) (hlo : 1502 ≤ k) (hhi : k ≤ 1526) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1526
private theorem block_1527_1551 (k : ℕ) (hlo : 1527 ≤ k) (hhi : k ≤ 1551) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1551
private theorem block_1552_1576 (k : ℕ) (hlo : 1552 ≤ k) (hhi : k ≤ 1576) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1576
private theorem block_1577_1601 (k : ℕ) (hlo : 1577 ≤ k) (hhi : k ≤ 1601) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1601
private theorem block_1602_1626 (k : ℕ) (hlo : 1602 ≤ k) (hhi : k ≤ 1626) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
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
  · exact exists_1621
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
  · exact exists_1626
private theorem block_1627_1651 (k : ℕ) (hlo : 1627 ≤ k) (hhi : k ≤ 1651) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  interval_cases k
  · exact exists_1627
  · exact exists_1628
  · exact exists_1629
  · exact exists_1630
  · exact exists_1631
  · exact exists_1632
  · exact exists_1633
  · exact exists_1634
  · exact exists_1635
  · exact exists_1636
  · exact exists_1637
  · exact exists_1638
  · exact exists_1639
  · exact exists_1640
  · exact exists_1641
  · exact exists_1642
  · exact exists_1643
  · exact exists_1644
  · exact exists_1645
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650
  · exact exists_1651

private theorem of_range (k : ℕ) (hlo : 1502 ≤ k) (hN : k ≤ 1651) :
    ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k := by
  rcases Nat.lt_or_ge k 1527 with h1527 | h1527
  · exact block_1502_1526 k hlo (Nat.lt_succ_iff.mp h1527)
  rcases Nat.lt_or_ge k 1552 with h1552 | h1552
  · exact block_1527_1551 k h1527 (Nat.lt_succ_iff.mp h1552)
  rcases Nat.lt_or_ge k 1577 with h1577 | h1577
  · exact block_1552_1576 k h1552 (Nat.lt_succ_iff.mp h1577)
  rcases Nat.lt_or_ge k 1602 with h1602 | h1602
  · exact block_1577_1601 k h1577 (Nat.lt_succ_iff.mp h1602)
  rcases Nat.lt_or_ge k 1627 with h1627 | h1627
  · exact block_1602_1626 k h1602 (Nat.lt_succ_iff.mp h1627)
  exact block_1627_1651 k h1627 hN

def H1 : Prop := ∀ k : ℕ, 1501 < k → k ≤ 1651 → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

def H2 : Prop := ∀ k : ℕ, 1651 < k → ∃ a b : ℕ, (6 * a + 1).Prime ∧ (6 * b + 5).Prime ∧ a + b + 1 = k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1502 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1651
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a282135_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
