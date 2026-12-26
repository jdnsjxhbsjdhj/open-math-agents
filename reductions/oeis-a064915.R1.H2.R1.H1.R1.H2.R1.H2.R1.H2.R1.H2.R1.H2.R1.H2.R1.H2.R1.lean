import OMAReductions.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1700 (cases in [1551, 1700]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1551 (hd : (¬ 3 ∣ 1551)) : ∃ q : ℕ, q.Prime ∧ (2 * 1551 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1552 (hd : (¬ 3 ∣ 1552)) : ∃ q : ℕ, q.Prime ∧ (2 * 1552 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1553 (hd : (¬ 3 ∣ 1553)) : ∃ q : ℕ, q.Prime ∧ (2 * 1553 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1554 (hd : (¬ 3 ∣ 1554)) : ∃ q : ℕ, q.Prime ∧ (2 * 1554 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1555 (hd : (¬ 3 ∣ 1555)) : ∃ q : ℕ, q.Prime ∧ (2 * 1555 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1556 (hd : (¬ 3 ∣ 1556)) : ∃ q : ℕ, q.Prime ∧ (2 * 1556 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1557 (hd : (¬ 3 ∣ 1557)) : ∃ q : ℕ, q.Prime ∧ (2 * 1557 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1558 (hd : (¬ 3 ∣ 1558)) : ∃ q : ℕ, q.Prime ∧ (2 * 1558 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1559 (hd : (¬ 3 ∣ 1559)) : ∃ q : ℕ, q.Prime ∧ (2 * 1559 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1560 (hd : (¬ 3 ∣ 1560)) : ∃ q : ℕ, q.Prime ∧ (2 * 1560 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1561 (hd : (¬ 3 ∣ 1561)) : ∃ q : ℕ, q.Prime ∧ (2 * 1561 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1562 (hd : (¬ 3 ∣ 1562)) : ∃ q : ℕ, q.Prime ∧ (2 * 1562 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1563 (hd : (¬ 3 ∣ 1563)) : ∃ q : ℕ, q.Prime ∧ (2 * 1563 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1564 (hd : (¬ 3 ∣ 1564)) : ∃ q : ℕ, q.Prime ∧ (2 * 1564 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1565 (hd : (¬ 3 ∣ 1565)) : ∃ q : ℕ, q.Prime ∧ (2 * 1565 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1566 (hd : (¬ 3 ∣ 1566)) : ∃ q : ℕ, q.Prime ∧ (2 * 1566 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1567 (hd : (¬ 3 ∣ 1567)) : ∃ q : ℕ, q.Prime ∧ (2 * 1567 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1568 (hd : (¬ 3 ∣ 1568)) : ∃ q : ℕ, q.Prime ∧ (2 * 1568 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1569 (hd : (¬ 3 ∣ 1569)) : ∃ q : ℕ, q.Prime ∧ (2 * 1569 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1570 (hd : (¬ 3 ∣ 1570)) : ∃ q : ℕ, q.Prime ∧ (2 * 1570 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1571 (hd : (¬ 3 ∣ 1571)) : ∃ q : ℕ, q.Prime ∧ (2 * 1571 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1572 (hd : (¬ 3 ∣ 1572)) : ∃ q : ℕ, q.Prime ∧ (2 * 1572 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1573 (hd : (¬ 3 ∣ 1573)) : ∃ q : ℕ, q.Prime ∧ (2 * 1573 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1574 (hd : (¬ 3 ∣ 1574)) : ∃ q : ℕ, q.Prime ∧ (2 * 1574 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1575 (hd : (¬ 3 ∣ 1575)) : ∃ q : ℕ, q.Prime ∧ (2 * 1575 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1576 (hd : (¬ 3 ∣ 1576)) : ∃ q : ℕ, q.Prime ∧ (2 * 1576 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1577 (hd : (¬ 3 ∣ 1577)) : ∃ q : ℕ, q.Prime ∧ (2 * 1577 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1578 (hd : (¬ 3 ∣ 1578)) : ∃ q : ℕ, q.Prime ∧ (2 * 1578 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1579 (hd : (¬ 3 ∣ 1579)) : ∃ q : ℕ, q.Prime ∧ (2 * 1579 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1580 (hd : (¬ 3 ∣ 1580)) : ∃ q : ℕ, q.Prime ∧ (2 * 1580 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1581 (hd : (¬ 3 ∣ 1581)) : ∃ q : ℕ, q.Prime ∧ (2 * 1581 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1582 (hd : (¬ 3 ∣ 1582)) : ∃ q : ℕ, q.Prime ∧ (2 * 1582 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1583 (hd : (¬ 3 ∣ 1583)) : ∃ q : ℕ, q.Prime ∧ (2 * 1583 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1584 (hd : (¬ 3 ∣ 1584)) : ∃ q : ℕ, q.Prime ∧ (2 * 1584 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1585 (hd : (¬ 3 ∣ 1585)) : ∃ q : ℕ, q.Prime ∧ (2 * 1585 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1586 (hd : (¬ 3 ∣ 1586)) : ∃ q : ℕ, q.Prime ∧ (2 * 1586 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1587 (hd : (¬ 3 ∣ 1587)) : ∃ q : ℕ, q.Prime ∧ (2 * 1587 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1588 (hd : (¬ 3 ∣ 1588)) : ∃ q : ℕ, q.Prime ∧ (2 * 1588 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1589 (hd : (¬ 3 ∣ 1589)) : ∃ q : ℕ, q.Prime ∧ (2 * 1589 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1590 (hd : (¬ 3 ∣ 1590)) : ∃ q : ℕ, q.Prime ∧ (2 * 1590 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1591 (hd : (¬ 3 ∣ 1591)) : ∃ q : ℕ, q.Prime ∧ (2 * 1591 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1592 (hd : (¬ 3 ∣ 1592)) : ∃ q : ℕ, q.Prime ∧ (2 * 1592 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1593 (hd : (¬ 3 ∣ 1593)) : ∃ q : ℕ, q.Prime ∧ (2 * 1593 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1594 (hd : (¬ 3 ∣ 1594)) : ∃ q : ℕ, q.Prime ∧ (2 * 1594 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1595 (hd : (¬ 3 ∣ 1595)) : ∃ q : ℕ, q.Prime ∧ (2 * 1595 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1596 (hd : (¬ 3 ∣ 1596)) : ∃ q : ℕ, q.Prime ∧ (2 * 1596 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1597 (hd : (¬ 3 ∣ 1597)) : ∃ q : ℕ, q.Prime ∧ (2 * 1597 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1598 (hd : (¬ 3 ∣ 1598)) : ∃ q : ℕ, q.Prime ∧ (2 * 1598 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1599 (hd : (¬ 3 ∣ 1599)) : ∃ q : ℕ, q.Prime ∧ (2 * 1599 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1600 (hd : (¬ 3 ∣ 1600)) : ∃ q : ℕ, q.Prime ∧ (2 * 1600 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1601 (hd : (¬ 3 ∣ 1601)) : ∃ q : ℕ, q.Prime ∧ (2 * 1601 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1602 (hd : (¬ 3 ∣ 1602)) : ∃ q : ℕ, q.Prime ∧ (2 * 1602 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1603 (hd : (¬ 3 ∣ 1603)) : ∃ q : ℕ, q.Prime ∧ (2 * 1603 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1604 (hd : (¬ 3 ∣ 1604)) : ∃ q : ℕ, q.Prime ∧ (2 * 1604 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1605 (hd : (¬ 3 ∣ 1605)) : ∃ q : ℕ, q.Prime ∧ (2 * 1605 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1606 (hd : (¬ 3 ∣ 1606)) : ∃ q : ℕ, q.Prime ∧ (2 * 1606 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1607 (hd : (¬ 3 ∣ 1607)) : ∃ q : ℕ, q.Prime ∧ (2 * 1607 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1608 (hd : (¬ 3 ∣ 1608)) : ∃ q : ℕ, q.Prime ∧ (2 * 1608 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1609 (hd : (¬ 3 ∣ 1609)) : ∃ q : ℕ, q.Prime ∧ (2 * 1609 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1610 (hd : (¬ 3 ∣ 1610)) : ∃ q : ℕ, q.Prime ∧ (2 * 1610 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1611 (hd : (¬ 3 ∣ 1611)) : ∃ q : ℕ, q.Prime ∧ (2 * 1611 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1612 (hd : (¬ 3 ∣ 1612)) : ∃ q : ℕ, q.Prime ∧ (2 * 1612 - q * 9).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_1613 (hd : (¬ 3 ∣ 1613)) : ∃ q : ℕ, q.Prime ∧ (2 * 1613 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1614 (hd : (¬ 3 ∣ 1614)) : ∃ q : ℕ, q.Prime ∧ (2 * 1614 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1615 (hd : (¬ 3 ∣ 1615)) : ∃ q : ℕ, q.Prime ∧ (2 * 1615 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1616 (hd : (¬ 3 ∣ 1616)) : ∃ q : ℕ, q.Prime ∧ (2 * 1616 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1617 (hd : (¬ 3 ∣ 1617)) : ∃ q : ℕ, q.Prime ∧ (2 * 1617 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1618 (hd : (¬ 3 ∣ 1618)) : ∃ q : ℕ, q.Prime ∧ (2 * 1618 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1619 (hd : (¬ 3 ∣ 1619)) : ∃ q : ℕ, q.Prime ∧ (2 * 1619 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1620 (hd : (¬ 3 ∣ 1620)) : ∃ q : ℕ, q.Prime ∧ (2 * 1620 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1621 (hd : (¬ 3 ∣ 1621)) : ∃ q : ℕ, q.Prime ∧ (2 * 1621 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1622 (hd : (¬ 3 ∣ 1622)) : ∃ q : ℕ, q.Prime ∧ (2 * 1622 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1623 (hd : (¬ 3 ∣ 1623)) : ∃ q : ℕ, q.Prime ∧ (2 * 1623 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1624 (hd : (¬ 3 ∣ 1624)) : ∃ q : ℕ, q.Prime ∧ (2 * 1624 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1625 (hd : (¬ 3 ∣ 1625)) : ∃ q : ℕ, q.Prime ∧ (2 * 1625 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1626 (hd : (¬ 3 ∣ 1626)) : ∃ q : ℕ, q.Prime ∧ (2 * 1626 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1627 (hd : (¬ 3 ∣ 1627)) : ∃ q : ℕ, q.Prime ∧ (2 * 1627 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1628 (hd : (¬ 3 ∣ 1628)) : ∃ q : ℕ, q.Prime ∧ (2 * 1628 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1629 (hd : (¬ 3 ∣ 1629)) : ∃ q : ℕ, q.Prime ∧ (2 * 1629 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1630 (hd : (¬ 3 ∣ 1630)) : ∃ q : ℕ, q.Prime ∧ (2 * 1630 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1631 (hd : (¬ 3 ∣ 1631)) : ∃ q : ℕ, q.Prime ∧ (2 * 1631 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1632 (hd : (¬ 3 ∣ 1632)) : ∃ q : ℕ, q.Prime ∧ (2 * 1632 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1633 (hd : (¬ 3 ∣ 1633)) : ∃ q : ℕ, q.Prime ∧ (2 * 1633 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1634 (hd : (¬ 3 ∣ 1634)) : ∃ q : ℕ, q.Prime ∧ (2 * 1634 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1635 (hd : (¬ 3 ∣ 1635)) : ∃ q : ℕ, q.Prime ∧ (2 * 1635 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1636 (hd : (¬ 3 ∣ 1636)) : ∃ q : ℕ, q.Prime ∧ (2 * 1636 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1637 (hd : (¬ 3 ∣ 1637)) : ∃ q : ℕ, q.Prime ∧ (2 * 1637 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1638 (hd : (¬ 3 ∣ 1638)) : ∃ q : ℕ, q.Prime ∧ (2 * 1638 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1639 (hd : (¬ 3 ∣ 1639)) : ∃ q : ℕ, q.Prime ∧ (2 * 1639 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1640 (hd : (¬ 3 ∣ 1640)) : ∃ q : ℕ, q.Prime ∧ (2 * 1640 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1641 (hd : (¬ 3 ∣ 1641)) : ∃ q : ℕ, q.Prime ∧ (2 * 1641 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1642 (hd : (¬ 3 ∣ 1642)) : ∃ q : ℕ, q.Prime ∧ (2 * 1642 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1643 (hd : (¬ 3 ∣ 1643)) : ∃ q : ℕ, q.Prime ∧ (2 * 1643 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1644 (hd : (¬ 3 ∣ 1644)) : ∃ q : ℕ, q.Prime ∧ (2 * 1644 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1645 (hd : (¬ 3 ∣ 1645)) : ∃ q : ℕ, q.Prime ∧ (2 * 1645 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1646 (hd : (¬ 3 ∣ 1646)) : ∃ q : ℕ, q.Prime ∧ (2 * 1646 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1647 (hd : (¬ 3 ∣ 1647)) : ∃ q : ℕ, q.Prime ∧ (2 * 1647 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1648 (hd : (¬ 3 ∣ 1648)) : ∃ q : ℕ, q.Prime ∧ (2 * 1648 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1649 (hd : (¬ 3 ∣ 1649)) : ∃ q : ℕ, q.Prime ∧ (2 * 1649 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1650 (hd : (¬ 3 ∣ 1650)) : ∃ q : ℕ, q.Prime ∧ (2 * 1650 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1651 (hd : (¬ 3 ∣ 1651)) : ∃ q : ℕ, q.Prime ∧ (2 * 1651 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1652 (hd : (¬ 3 ∣ 1652)) : ∃ q : ℕ, q.Prime ∧ (2 * 1652 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1653 (hd : (¬ 3 ∣ 1653)) : ∃ q : ℕ, q.Prime ∧ (2 * 1653 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1654 (hd : (¬ 3 ∣ 1654)) : ∃ q : ℕ, q.Prime ∧ (2 * 1654 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1655 (hd : (¬ 3 ∣ 1655)) : ∃ q : ℕ, q.Prime ∧ (2 * 1655 - q * 9).Prime :=
  ⟨29, by norm_num, by norm_num⟩
private theorem exists_1656 (hd : (¬ 3 ∣ 1656)) : ∃ q : ℕ, q.Prime ∧ (2 * 1656 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1657 (hd : (¬ 3 ∣ 1657)) : ∃ q : ℕ, q.Prime ∧ (2 * 1657 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1658 (hd : (¬ 3 ∣ 1658)) : ∃ q : ℕ, q.Prime ∧ (2 * 1658 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1659 (hd : (¬ 3 ∣ 1659)) : ∃ q : ℕ, q.Prime ∧ (2 * 1659 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1660 (hd : (¬ 3 ∣ 1660)) : ∃ q : ℕ, q.Prime ∧ (2 * 1660 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1661 (hd : (¬ 3 ∣ 1661)) : ∃ q : ℕ, q.Prime ∧ (2 * 1661 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1662 (hd : (¬ 3 ∣ 1662)) : ∃ q : ℕ, q.Prime ∧ (2 * 1662 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1663 (hd : (¬ 3 ∣ 1663)) : ∃ q : ℕ, q.Prime ∧ (2 * 1663 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1664 (hd : (¬ 3 ∣ 1664)) : ∃ q : ℕ, q.Prime ∧ (2 * 1664 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1665 (hd : (¬ 3 ∣ 1665)) : ∃ q : ℕ, q.Prime ∧ (2 * 1665 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1666 (hd : (¬ 3 ∣ 1666)) : ∃ q : ℕ, q.Prime ∧ (2 * 1666 - q * 9).Prime :=
  ⟨37, by norm_num, by norm_num⟩
private theorem exists_1667 (hd : (¬ 3 ∣ 1667)) : ∃ q : ℕ, q.Prime ∧ (2 * 1667 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1668 (hd : (¬ 3 ∣ 1668)) : ∃ q : ℕ, q.Prime ∧ (2 * 1668 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1669 (hd : (¬ 3 ∣ 1669)) : ∃ q : ℕ, q.Prime ∧ (2 * 1669 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1670 (hd : (¬ 3 ∣ 1670)) : ∃ q : ℕ, q.Prime ∧ (2 * 1670 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1671 (hd : (¬ 3 ∣ 1671)) : ∃ q : ℕ, q.Prime ∧ (2 * 1671 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1672 (hd : (¬ 3 ∣ 1672)) : ∃ q : ℕ, q.Prime ∧ (2 * 1672 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1673 (hd : (¬ 3 ∣ 1673)) : ∃ q : ℕ, q.Prime ∧ (2 * 1673 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1674 (hd : (¬ 3 ∣ 1674)) : ∃ q : ℕ, q.Prime ∧ (2 * 1674 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1675 (hd : (¬ 3 ∣ 1675)) : ∃ q : ℕ, q.Prime ∧ (2 * 1675 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1676 (hd : (¬ 3 ∣ 1676)) : ∃ q : ℕ, q.Prime ∧ (2 * 1676 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1677 (hd : (¬ 3 ∣ 1677)) : ∃ q : ℕ, q.Prime ∧ (2 * 1677 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1678 (hd : (¬ 3 ∣ 1678)) : ∃ q : ℕ, q.Prime ∧ (2 * 1678 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1679 (hd : (¬ 3 ∣ 1679)) : ∃ q : ℕ, q.Prime ∧ (2 * 1679 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1680 (hd : (¬ 3 ∣ 1680)) : ∃ q : ℕ, q.Prime ∧ (2 * 1680 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1681 (hd : (¬ 3 ∣ 1681)) : ∃ q : ℕ, q.Prime ∧ (2 * 1681 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1682 (hd : (¬ 3 ∣ 1682)) : ∃ q : ℕ, q.Prime ∧ (2 * 1682 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1683 (hd : (¬ 3 ∣ 1683)) : ∃ q : ℕ, q.Prime ∧ (2 * 1683 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1684 (hd : (¬ 3 ∣ 1684)) : ∃ q : ℕ, q.Prime ∧ (2 * 1684 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1685 (hd : (¬ 3 ∣ 1685)) : ∃ q : ℕ, q.Prime ∧ (2 * 1685 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1686 (hd : (¬ 3 ∣ 1686)) : ∃ q : ℕ, q.Prime ∧ (2 * 1686 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1687 (hd : (¬ 3 ∣ 1687)) : ∃ q : ℕ, q.Prime ∧ (2 * 1687 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1688 (hd : (¬ 3 ∣ 1688)) : ∃ q : ℕ, q.Prime ∧ (2 * 1688 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1689 (hd : (¬ 3 ∣ 1689)) : ∃ q : ℕ, q.Prime ∧ (2 * 1689 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1690 (hd : (¬ 3 ∣ 1690)) : ∃ q : ℕ, q.Prime ∧ (2 * 1690 - q * 9).Prime :=
  ⟨19, by norm_num, by norm_num⟩
private theorem exists_1691 (hd : (¬ 3 ∣ 1691)) : ∃ q : ℕ, q.Prime ∧ (2 * 1691 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1692 (hd : (¬ 3 ∣ 1692)) : ∃ q : ℕ, q.Prime ∧ (2 * 1692 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1693 (hd : (¬ 3 ∣ 1693)) : ∃ q : ℕ, q.Prime ∧ (2 * 1693 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1694 (hd : (¬ 3 ∣ 1694)) : ∃ q : ℕ, q.Prime ∧ (2 * 1694 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1695 (hd : (¬ 3 ∣ 1695)) : ∃ q : ℕ, q.Prime ∧ (2 * 1695 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1696 (hd : (¬ 3 ∣ 1696)) : ∃ q : ℕ, q.Prime ∧ (2 * 1696 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1697 (hd : (¬ 3 ∣ 1697)) : ∃ q : ℕ, q.Prime ∧ (2 * 1697 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1698 (hd : (¬ 3 ∣ 1698)) : ∃ q : ℕ, q.Prime ∧ (2 * 1698 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1699 (hd : (¬ 3 ∣ 1699)) : ∃ q : ℕ, q.Prime ∧ (2 * 1699 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1700 (hd : (¬ 3 ∣ 1700)) : ∃ q : ℕ, q.Prime ∧ (2 * 1700 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩

private theorem block_1551_1575 (m : ℕ) (hlo : 1551 ≤ m) (hhi : m ≤ 1575) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1551 h0
  · exact exists_1552 h0
  · exact exists_1553 h0
  · exact exists_1554 h0
  · exact exists_1555 h0
  · exact exists_1556 h0
  · exact exists_1557 h0
  · exact exists_1558 h0
  · exact exists_1559 h0
  · exact exists_1560 h0
  · exact exists_1561 h0
  · exact exists_1562 h0
  · exact exists_1563 h0
  · exact exists_1564 h0
  · exact exists_1565 h0
  · exact exists_1566 h0
  · exact exists_1567 h0
  · exact exists_1568 h0
  · exact exists_1569 h0
  · exact exists_1570 h0
  · exact exists_1571 h0
  · exact exists_1572 h0
  · exact exists_1573 h0
  · exact exists_1574 h0
  · exact exists_1575 h0
private theorem block_1576_1600 (m : ℕ) (hlo : 1576 ≤ m) (hhi : m ≤ 1600) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1576 h0
  · exact exists_1577 h0
  · exact exists_1578 h0
  · exact exists_1579 h0
  · exact exists_1580 h0
  · exact exists_1581 h0
  · exact exists_1582 h0
  · exact exists_1583 h0
  · exact exists_1584 h0
  · exact exists_1585 h0
  · exact exists_1586 h0
  · exact exists_1587 h0
  · exact exists_1588 h0
  · exact exists_1589 h0
  · exact exists_1590 h0
  · exact exists_1591 h0
  · exact exists_1592 h0
  · exact exists_1593 h0
  · exact exists_1594 h0
  · exact exists_1595 h0
  · exact exists_1596 h0
  · exact exists_1597 h0
  · exact exists_1598 h0
  · exact exists_1599 h0
  · exact exists_1600 h0
private theorem block_1601_1625 (m : ℕ) (hlo : 1601 ≤ m) (hhi : m ≤ 1625) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1601 h0
  · exact exists_1602 h0
  · exact exists_1603 h0
  · exact exists_1604 h0
  · exact exists_1605 h0
  · exact exists_1606 h0
  · exact exists_1607 h0
  · exact exists_1608 h0
  · exact exists_1609 h0
  · exact exists_1610 h0
  · exact exists_1611 h0
  · exact exists_1612 h0
  · exact exists_1613 h0
  · exact exists_1614 h0
  · exact exists_1615 h0
  · exact exists_1616 h0
  · exact exists_1617 h0
  · exact exists_1618 h0
  · exact exists_1619 h0
  · exact exists_1620 h0
  · exact exists_1621 h0
  · exact exists_1622 h0
  · exact exists_1623 h0
  · exact exists_1624 h0
  · exact exists_1625 h0
private theorem block_1626_1650 (m : ℕ) (hlo : 1626 ≤ m) (hhi : m ≤ 1650) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1626 h0
  · exact exists_1627 h0
  · exact exists_1628 h0
  · exact exists_1629 h0
  · exact exists_1630 h0
  · exact exists_1631 h0
  · exact exists_1632 h0
  · exact exists_1633 h0
  · exact exists_1634 h0
  · exact exists_1635 h0
  · exact exists_1636 h0
  · exact exists_1637 h0
  · exact exists_1638 h0
  · exact exists_1639 h0
  · exact exists_1640 h0
  · exact exists_1641 h0
  · exact exists_1642 h0
  · exact exists_1643 h0
  · exact exists_1644 h0
  · exact exists_1645 h0
  · exact exists_1646 h0
  · exact exists_1647 h0
  · exact exists_1648 h0
  · exact exists_1649 h0
  · exact exists_1650 h0
private theorem block_1651_1675 (m : ℕ) (hlo : 1651 ≤ m) (hhi : m ≤ 1675) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1651 h0
  · exact exists_1652 h0
  · exact exists_1653 h0
  · exact exists_1654 h0
  · exact exists_1655 h0
  · exact exists_1656 h0
  · exact exists_1657 h0
  · exact exists_1658 h0
  · exact exists_1659 h0
  · exact exists_1660 h0
  · exact exists_1661 h0
  · exact exists_1662 h0
  · exact exists_1663 h0
  · exact exists_1664 h0
  · exact exists_1665 h0
  · exact exists_1666 h0
  · exact exists_1667 h0
  · exact exists_1668 h0
  · exact exists_1669 h0
  · exact exists_1670 h0
  · exact exists_1671 h0
  · exact exists_1672 h0
  · exact exists_1673 h0
  · exact exists_1674 h0
  · exact exists_1675 h0
private theorem block_1676_1700 (m : ℕ) (hlo : 1676 ≤ m) (hhi : m ≤ 1700) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1676 h0
  · exact exists_1677 h0
  · exact exists_1678 h0
  · exact exists_1679 h0
  · exact exists_1680 h0
  · exact exists_1681 h0
  · exact exists_1682 h0
  · exact exists_1683 h0
  · exact exists_1684 h0
  · exact exists_1685 h0
  · exact exists_1686 h0
  · exact exists_1687 h0
  · exact exists_1688 h0
  · exact exists_1689 h0
  · exact exists_1690 h0
  · exact exists_1691 h0
  · exact exists_1692 h0
  · exact exists_1693 h0
  · exact exists_1694 h0
  · exact exists_1695 h0
  · exact exists_1696 h0
  · exact exists_1697 h0
  · exact exists_1698 h0
  · exact exists_1699 h0
  · exact exists_1700 h0

private theorem of_range (m : ℕ) (hlo : 1551 ≤ m) (hN : m ≤ 1700) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  rcases Nat.lt_or_ge m 1576 with h1576 | h1576
  · exact block_1551_1575 m hlo (Nat.lt_succ_iff.mp h1576) h0
  rcases Nat.lt_or_ge m 1601 with h1601 | h1601
  · exact block_1576_1600 m h1576 (Nat.lt_succ_iff.mp h1601) h0
  rcases Nat.lt_or_ge m 1626 with h1626 | h1626
  · exact block_1601_1625 m h1601 (Nat.lt_succ_iff.mp h1626) h0
  rcases Nat.lt_or_ge m 1651 with h1651 | h1651
  · exact block_1626_1650 m h1626 (Nat.lt_succ_iff.mp h1651) h0
  rcases Nat.lt_or_ge m 1676 with h1676 | h1676
  · exact block_1651_1675 m h1651 (Nat.lt_succ_iff.mp h1676) h0
  exact block_1676_1700 m h1676 hN h0

def H1 : Prop := ∀ m : ℕ, 1550 < m → m ≤ 1700 → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

def H2 : Prop := ∀ m : ℕ, 1700 < m → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1551 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1700
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
