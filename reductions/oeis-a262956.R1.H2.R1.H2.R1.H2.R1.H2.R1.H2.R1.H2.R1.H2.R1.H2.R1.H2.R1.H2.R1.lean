import OMAReductions.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262956.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1670 (cases in [1521, 1670]). -/

namespace OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1521 : ∃ x w y : ℕ, 0 < y ∧ (1521 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1521 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 6, 54, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1522 : ∃ x w y : ℕ, 0 < y ∧ (1522 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1522 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1523 : ∃ x w y : ℕ, 0 < y ∧ (1523 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1523 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1524 : ∃ x w y : ℕ, 0 < y ∧ (1524 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1524 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1525 : ∃ x w y : ℕ, 0 < y ∧ (1525 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1525 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1526 : ∃ x w y : ℕ, 0 < y ∧ (1526 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1526 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 35, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1527 : ∃ x w y : ℕ, 0 < y ∧ (1527 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1527 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1528 : ∃ x w y : ℕ, 0 < y ∧ (1528 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1528 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1529 : ∃ x w y : ℕ, 0 < y ∧ (1529 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1529 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1530 : ∃ x w y : ℕ, 0 < y ∧ (1530 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1530 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1531 : ∃ x w y : ℕ, 0 < y ∧ (1531 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1531 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1532 : ∃ x w y : ℕ, 0 < y ∧ (1532 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1532 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1533 : ∃ x w y : ℕ, 0 < y ∧ (1533 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1533 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 18, 47, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1534 : ∃ x w y : ℕ, 0 < y ∧ (1534 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1534 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 27, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1535 : ∃ x w y : ℕ, 0 < y ∧ (1535 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1535 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1536 : ∃ x w y : ℕ, 0 < y ∧ (1536 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1536 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1537 : ∃ x w y : ℕ, 0 < y ∧ (1537 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1537 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1538 : ∃ x w y : ℕ, 0 < y ∧ (1538 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1538 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1539 : ∃ x w y : ℕ, 0 < y ∧ (1539 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1539 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 18, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1540 : ∃ x w y : ℕ, 0 < y ∧ (1540 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1540 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1541 : ∃ x w y : ℕ, 0 < y ∧ (1541 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1541 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 1, 55, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1542 : ∃ x w y : ℕ, 0 < y ∧ (1542 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1542 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1543 : ∃ x w y : ℕ, 0 < y ∧ (1543 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1543 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1544 : ∃ x w y : ℕ, 0 < y ∧ (1544 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1544 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1545 : ∃ x w y : ℕ, 0 < y ∧ (1545 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1545 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1546 : ∃ x w y : ℕ, 0 < y ∧ (1546 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1546 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 30, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1547 : ∃ x w y : ℕ, 0 < y ∧ (1547 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1547 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 13, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1548 : ∃ x w y : ℕ, 0 < y ∧ (1548 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1548 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 13, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1549 : ∃ x w y : ℕ, 0 < y ∧ (1549 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1549 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1550 : ∃ x w y : ℕ, 0 < y ∧ (1550 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1550 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1551 : ∃ x w y : ℕ, 0 < y ∧ (1551 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1551 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 51, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1552 : ∃ x w y : ℕ, 0 < y ∧ (1552 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1552 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1553 : ∃ x w y : ℕ, 0 < y ∧ (1553 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1553 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 32, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1554 : ∃ x w y : ℕ, 0 < y ∧ (1554 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1554 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1555 : ∃ x w y : ℕ, 0 < y ∧ (1555 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1555 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1556 : ∃ x w y : ℕ, 0 < y ∧ (1556 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1556 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1557 : ∃ x w y : ℕ, 0 < y ∧ (1557 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1557 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1558 : ∃ x w y : ℕ, 0 < y ∧ (1558 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1558 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1559 : ∃ x w y : ℕ, 0 < y ∧ (1559 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1559 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1560 : ∃ x w y : ℕ, 0 < y ∧ (1560 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1560 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1561 : ∃ x w y : ℕ, 0 < y ∧ (1561 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1561 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 38, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1562 : ∃ x w y : ℕ, 0 < y ∧ (1562 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1562 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1563 : ∃ x w y : ℕ, 0 < y ∧ (1563 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1563 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1564 : ∃ x w y : ℕ, 0 < y ∧ (1564 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1564 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1565 : ∃ x w y : ℕ, 0 < y ∧ (1565 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1565 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 22, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1566 : ∃ x w y : ℕ, 0 < y ∧ (1566 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1566 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1567 : ∃ x w y : ℕ, 0 < y ∧ (1567 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1567 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1568 : ∃ x w y : ℕ, 0 < y ∧ (1568 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1568 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 32, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1569 : ∃ x w y : ℕ, 0 < y ∧ (1569 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1569 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 47, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1570 : ∃ x w y : ℕ, 0 < y ∧ (1570 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1570 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 21, 47, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1571 : ∃ x w y : ℕ, 0 < y ∧ (1571 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1571 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1572 : ∃ x w y : ℕ, 0 < y ∧ (1572 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1572 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1573 : ∃ x w y : ℕ, 0 < y ∧ (1573 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1573 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1574 : ∃ x w y : ℕ, 0 < y ∧ (1574 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1574 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 14, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1575 : ∃ x w y : ℕ, 0 < y ∧ (1575 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1575 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 12, 53, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1576 : ∃ x w y : ℕ, 0 < y ∧ (1576 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1576 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1577 : ∃ x w y : ℕ, 0 < y ∧ (1577 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1577 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1578 : ∃ x w y : ℕ, 0 < y ∧ (1578 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1578 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 34, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1579 : ∃ x w y : ℕ, 0 < y ∧ (1579 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1579 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1580 : ∃ x w y : ℕ, 0 < y ∧ (1580 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1580 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1581 : ∃ x w y : ℕ, 0 < y ∧ (1581 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1581 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1582 : ∃ x w y : ℕ, 0 < y ∧ (1582 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1582 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1583 : ∃ x w y : ℕ, 0 < y ∧ (1583 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1583 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 38, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1584 : ∃ x w y : ℕ, 0 < y ∧ (1584 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1584 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 25, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1585 : ∃ x w y : ℕ, 0 < y ∧ (1585 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1585 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1586 : ∃ x w y : ℕ, 0 < y ∧ (1586 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1586 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1587 : ∃ x w y : ℕ, 0 < y ∧ (1587 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1587 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1588 : ∃ x w y : ℕ, 0 < y ∧ (1588 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1588 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1589 : ∃ x w y : ℕ, 0 < y ∧ (1589 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1589 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 7, 55, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1590 : ∃ x w y : ℕ, 0 < y ∧ (1590 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1590 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 41, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1591 : ∃ x w y : ℕ, 0 < y ∧ (1591 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1591 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1592 : ∃ x w y : ℕ, 0 < y ∧ (1592 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1592 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 34, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1593 : ∃ x w y : ℕ, 0 < y ∧ (1593 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1593 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 9, 53, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1594 : ∃ x w y : ℕ, 0 < y ∧ (1594 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1594 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 21, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1595 : ∃ x w y : ℕ, 0 < y ∧ (1595 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1595 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 37, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1596 : ∃ x w y : ℕ, 0 < y ∧ (1596 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1596 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1597 : ∃ x w y : ℕ, 0 < y ∧ (1597 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1597 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1598 : ∃ x w y : ℕ, 0 < y ∧ (1598 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1598 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1599 : ∃ x w y : ℕ, 0 < y ∧ (1599 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1599 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1600 : ∃ x w y : ℕ, 0 < y ∧ (1600 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1600 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1601 : ∃ x w y : ℕ, 0 < y ∧ (1601 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1601 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1602 : ∃ x w y : ℕ, 0 < y ∧ (1602 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1602 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 40, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1603 : ∃ x w y : ℕ, 0 < y ∧ (1603 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1603 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1604 : ∃ x w y : ℕ, 0 < y ∧ (1604 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1604 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1605 : ∃ x w y : ℕ, 0 < y ∧ (1605 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1605 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 3, 56, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1606 : ∃ x w y : ℕ, 0 < y ∧ (1606 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1606 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1607 : ∃ x w y : ℕ, 0 < y ∧ (1607 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1607 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 40, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1608 : ∃ x w y : ℕ, 0 < y ∧ (1608 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1608 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 39, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1609 : ∃ x w y : ℕ, 0 < y ∧ (1609 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1609 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 25, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1610 : ∃ x w y : ℕ, 0 < y ∧ (1610 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1610 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1611 : ∃ x w y : ℕ, 0 < y ∧ (1611 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1611 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 45, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1612 : ∃ x w y : ℕ, 0 < y ∧ (1612 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1612 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1613 : ∃ x w y : ℕ, 0 < y ∧ (1613 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1613 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1614 : ∃ x w y : ℕ, 0 < y ∧ (1614 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1614 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 31, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1615 : ∃ x w y : ℕ, 0 < y ∧ (1615 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1615 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1616 : ∃ x w y : ℕ, 0 < y ∧ (1616 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1616 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 40, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1617 : ∃ x w y : ℕ, 0 < y ∧ (1617 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1617 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1618 : ∃ x w y : ℕ, 0 < y ∧ (1618 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1618 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 32, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1619 : ∃ x w y : ℕ, 0 < y ∧ (1619 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1619 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1620 : ∃ x w y : ℕ, 0 < y ∧ (1620 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1620 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 32, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1621 : ∃ x w y : ℕ, 0 < y ∧ (1621 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1621 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1622 : ∃ x w y : ℕ, 0 < y ∧ (1622 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1622 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1623 : ∃ x w y : ℕ, 0 < y ∧ (1623 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1623 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1624 : ∃ x w y : ℕ, 0 < y ∧ (1624 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1624 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 3, 44, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1625 : ∃ x w y : ℕ, 0 < y ∧ (1625 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1625 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1626 : ∃ x w y : ℕ, 0 < y ∧ (1626 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1626 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1627 : ∃ x w y : ℕ, 0 < y ∧ (1627 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1627 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1628 : ∃ x w y : ℕ, 0 < y ∧ (1628 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1628 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1629 : ∃ x w y : ℕ, 0 < y ∧ (1629 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1629 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 12, 54, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1630 : ∃ x w y : ℕ, 0 < y ∧ (1630 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1630 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 12, 54, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1631 : ∃ x w y : ℕ, 0 < y ∧ (1631 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1631 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1632 : ∃ x w y : ℕ, 0 < y ∧ (1632 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1632 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1633 : ∃ x w y : ℕ, 0 < y ∧ (1633 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1633 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 27, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1634 : ∃ x w y : ℕ, 0 < y ∧ (1634 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1634 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1635 : ∃ x w y : ℕ, 0 < y ∧ (1635 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1635 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1636 : ∃ x w y : ℕ, 0 < y ∧ (1636 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1636 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1637 : ∃ x w y : ℕ, 0 < y ∧ (1637 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1637 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 40, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1638 : ∃ x w y : ℕ, 0 < y ∧ (1638 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1638 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 37, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1639 : ∃ x w y : ℕ, 0 < y ∧ (1639 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1639 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 10, 55, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1640 : ∃ x w y : ℕ, 0 < y ∧ (1640 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1640 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 10, 55, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1641 : ∃ x w y : ℕ, 0 < y ∧ (1641 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1641 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1642 : ∃ x w y : ℕ, 0 < y ∧ (1642 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1642 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1643 : ∃ x w y : ℕ, 0 < y ∧ (1643 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1643 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 31, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1644 : ∃ x w y : ℕ, 0 < y ∧ (1644 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1644 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 40, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1645 : ∃ x w y : ℕ, 0 < y ∧ (1645 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1645 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1646 : ∃ x w y : ℕ, 0 < y ∧ (1646 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1646 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 40, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1647 : ∃ x w y : ℕ, 0 < y ∧ (1647 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1647 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1648 : ∃ x w y : ℕ, 0 < y ∧ (1648 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1648 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1649 : ∃ x w y : ℕ, 0 < y ∧ (1649 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1649 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 11, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1650 : ∃ x w y : ℕ, 0 < y ∧ (1650 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1650 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1651 : ∃ x w y : ℕ, 0 < y ∧ (1651 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1651 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 33, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1652 : ∃ x w y : ℕ, 0 < y ∧ (1652 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1652 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1653 : ∃ x w y : ℕ, 0 < y ∧ (1653 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1653 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 0, 57, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1654 : ∃ x w y : ℕ, 0 < y ∧ (1654 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1654 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1655 : ∃ x w y : ℕ, 0 < y ∧ (1655 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1655 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1656 : ∃ x w y : ℕ, 0 < y ∧ (1656 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1656 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 53, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1657 : ∃ x w y : ℕ, 0 < y ∧ (1657 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1657 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1658 : ∃ x w y : ℕ, 0 < y ∧ (1658 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1658 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1659 : ∃ x w y : ℕ, 0 < y ∧ (1659 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1659 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 5, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1660 : ∃ x w y : ℕ, 0 < y ∧ (1660 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1660 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1661 : ∃ x w y : ℕ, 0 < y ∧ (1661 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1661 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1662 : ∃ x w y : ℕ, 0 < y ∧ (1662 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1662 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 3, 57, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1663 : ∃ x w y : ℕ, 0 < y ∧ (1663 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1663 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 3, 57, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1664 : ∃ x w y : ℕ, 0 < y ∧ (1664 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1664 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1665 : ∃ x w y : ℕ, 0 < y ∧ (1665 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1665 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1666 : ∃ x w y : ℕ, 0 < y ∧ (1666 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1666 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1667 : ∃ x w y : ℕ, 0 < y ∧ (1667 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1667 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 17, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1668 : ∃ x w y : ℕ, 0 < y ∧ (1668 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1668 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 17, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1669 : ∃ x w y : ℕ, 0 < y ∧ (1669 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1669 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1670 : ∃ x w y : ℕ, 0 < y ∧ (1670 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1670 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 24, by norm_num, Or.inl (by norm_num)⟩

private theorem block_1521_1545 (n : ℕ) (hlo : 1521 ≤ n) (hhi : n ≤ 1545) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1546_1570 (n : ℕ) (hlo : 1546 ≤ n) (hhi : n ≤ 1570) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1571_1595 (n : ℕ) (hlo : 1571 ≤ n) (hhi : n ≤ 1595) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1596_1620 (n : ℕ) (hlo : 1596 ≤ n) (hhi : n ≤ 1620) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1621_1645 (n : ℕ) (hlo : 1621 ≤ n) (hhi : n ≤ 1645) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1621
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
  · exact exists_1626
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
private theorem block_1646_1670 (n : ℕ) (hlo : 1646 ≤ n) (hhi : n ≤ 1670) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650
  · exact exists_1651
  · exact exists_1652
  · exact exists_1653
  · exact exists_1654
  · exact exists_1655
  · exact exists_1656
  · exact exists_1657
  · exact exists_1658
  · exact exists_1659
  · exact exists_1660
  · exact exists_1661
  · exact exists_1662
  · exact exists_1663
  · exact exists_1664
  · exact exists_1665
  · exact exists_1666
  · exact exists_1667
  · exact exists_1668
  · exact exists_1669
  · exact exists_1670

private theorem of_range (n : ℕ) (hlo : 1521 ≤ n) (hN : n ≤ 1670) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  rcases Nat.lt_or_ge n 1546 with h1546 | h1546
  · exact block_1521_1545 n hlo (Nat.lt_succ_iff.mp h1546) h0
  rcases Nat.lt_or_ge n 1571 with h1571 | h1571
  · exact block_1546_1570 n h1546 (Nat.lt_succ_iff.mp h1571) h0
  rcases Nat.lt_or_ge n 1596 with h1596 | h1596
  · exact block_1571_1595 n h1571 (Nat.lt_succ_iff.mp h1596) h0
  rcases Nat.lt_or_ge n 1621 with h1621 | h1621
  · exact block_1596_1620 n h1596 (Nat.lt_succ_iff.mp h1621) h0
  rcases Nat.lt_or_ge n 1646 with h1646 | h1646
  · exact block_1621_1645 n h1621 (Nat.lt_succ_iff.mp h1646) h0
  exact block_1646_1670 n h1646 hN h0

def H1 : Prop := ∀ n : ℕ, 1520 < n → n ≤ 1670 → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

def H2 : Prop := ∀ n : ℕ, 1670 < n → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1521 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1670
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
