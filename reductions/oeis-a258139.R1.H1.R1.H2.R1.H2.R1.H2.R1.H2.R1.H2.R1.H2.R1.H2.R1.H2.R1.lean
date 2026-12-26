import OMAReductions.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a258139.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1750 (cases in [1601, 1750]). -/

namespace OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1601 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1601 + r :=
  ⟨0, 2, 1597, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1602 + r :=
  ⟨0, 7, 1553, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1603 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1603 + r :=
  ⟨1, 5, 1579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1604 + r :=
  ⟨0, 5, 1579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1605 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1605 + r :=
  ⟨0, 2, 1601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1606 + r :=
  ⟨0, 3, 1597, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1607 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1607 + r :=
  ⟨1, 5, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1608 + r :=
  ⟨0, 5, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1609 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1609 + r :=
  ⟨1, 3, 1601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1610 + r :=
  ⟨0, 3, 1601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1611 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1611 + r :=
  ⟨0, 2, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1612 + r :=
  ⟨1, 2, 1609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1613 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1613 + r :=
  ⟨0, 2, 1609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1614 + r :=
  ⟨0, 11, 1493, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1615 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1615 + r :=
  ⟨1, 3, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1616 + r :=
  ⟨0, 3, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1617 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1617 + r :=
  ⟨0, 2, 1613, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1618 + r :=
  ⟨0, 3, 1609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1619 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1619 + r :=
  ⟨1, 7, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1620 + r :=
  ⟨0, 7, 1571, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1621 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1621 + r :=
  ⟨1, 3, 1613, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1622 + r :=
  ⟨0, 3, 1613, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1623 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1623 + r :=
  ⟨0, 2, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1624 + r :=
  ⟨1, 2, 1621, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1625 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1625 + r :=
  ⟨0, 2, 1621, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1626 + r :=
  ⟨0, 5, 1601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1627 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1627 + r :=
  ⟨1, 3, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1628 + r :=
  ⟨0, 3, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1629 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1629 + r :=
  ⟨1, 3, 1621, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1630 + r :=
  ⟨0, 3, 1621, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1631 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1631 + r :=
  ⟨0, 2, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1632 + r :=
  ⟨0, 5, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1633 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1633 + r :=
  ⟨1, 5, 1609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1634 + r :=
  ⟨0, 5, 1609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1635 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1635 + r :=
  ⟨1, 3, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1636 + r :=
  ⟨0, 3, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1637 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1637 + r :=
  ⟨1, 5, 1613, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1638 + r :=
  ⟨0, 5, 1613, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1639 + r :=
  ⟨1, 13, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1640 + r :=
  ⟨0, 13, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1641 + r :=
  ⟨0, 2, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1642 + r :=
  ⟨2, 5, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1643 + r :=
  ⟨1, 5, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1644 + r :=
  ⟨0, 5, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1645 + r :=
  ⟨1, 3, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1646 + r :=
  ⟨0, 3, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1647 + r :=
  ⟨3, 7, 1601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1648 + r :=
  ⟨2, 7, 1601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1649 + r :=
  ⟨1, 7, 1601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1650 + r :=
  ⟨0, 7, 1601, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1651 + r :=
  ⟨1, 5, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1652 + r :=
  ⟨0, 5, 1627, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1653 + r :=
  ⟨3, 7, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1654 + r :=
  ⟨2, 7, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1655 + r :=
  ⟨1, 7, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1656 + r :=
  ⟨0, 7, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1657 + r :=
  ⟨1, 7, 1609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1658 + r :=
  ⟨0, 7, 1609, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1659 + r :=
  ⟨2, 2, 1657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1660 + r :=
  ⟨1, 2, 1657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1661 + r :=
  ⟨0, 2, 1657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1662 + r :=
  ⟨0, 5, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1663 + r :=
  ⟨1, 11, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1664 + r :=
  ⟨0, 11, 1543, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1665 + r :=
  ⟨1, 3, 1657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1666 + r :=
  ⟨0, 3, 1657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1667 + r :=
  ⟨0, 2, 1663, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1668 + r :=
  ⟨0, 7, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1669 + r :=
  ⟨1, 7, 1621, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1670 + r :=
  ⟨0, 7, 1621, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1671 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1671 + r :=
  ⟨0, 2, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1672 + r :=
  ⟨0, 3, 1663, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1673 + r :=
  ⟨0, 2, 1669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1674 + r :=
  ⟨0, 11, 1553, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1675 + r :=
  ⟨1, 3, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1676 + r :=
  ⟨0, 3, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1677 + r :=
  ⟨1, 3, 1669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1678 + r :=
  ⟨0, 3, 1669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1679 + r :=
  ⟨1, 11, 1559, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1680 + r :=
  ⟨0, 11, 1559, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1681 + r :=
  ⟨1, 5, 1657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1682 + r :=
  ⟨0, 5, 1657, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1683 + r :=
  ⟨0, 41, 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1684 + r :=
  ⟨0, 41, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1685 + r :=
  ⟨1, 7, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1686 + r :=
  ⟨0, 7, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1687 + r :=
  ⟨1, 5, 1663, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1688 + r :=
  ⟨0, 5, 1663, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1689 + r :=
  ⟨3, 5, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1690 + r :=
  ⟨2, 5, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1691 + r :=
  ⟨1, 5, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1692 + r :=
  ⟨0, 5, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1693 + r :=
  ⟨1, 5, 1669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1694 + r :=
  ⟨0, 5, 1669, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1695 + r :=
  ⟨2, 2, 1693, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1696 + r :=
  ⟨1, 2, 1693, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1697 + r :=
  ⟨0, 2, 1693, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1698 + r :=
  ⟨0, 17, 1409, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1699 + r :=
  ⟨1, 11, 1579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1700 + r :=
  ⟨0, 11, 1579, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1701 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1701 + r :=
  ⟨0, 2, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1702 + r :=
  ⟨0, 3, 1693, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1703 + r :=
  ⟨0, 2, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1704 + r :=
  ⟨0, 11, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1705 + r :=
  ⟨1, 3, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1706 + r :=
  ⟨0, 3, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1707 + r :=
  ⟨1, 3, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1708 + r :=
  ⟨0, 3, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1709 + r :=
  ⟨1, 23, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1710 + r :=
  ⟨0, 23, 1181, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1711 + r :=
  ⟨1, 7, 1663, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1712 + r :=
  ⟨0, 7, 1663, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1713 + r :=
  ⟨0, 2, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1714 + r :=
  ⟨2, 7, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1715 + r :=
  ⟨1, 7, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1716 + r :=
  ⟨0, 7, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1717 + r :=
  ⟨1, 3, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1718 + r :=
  ⟨0, 3, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1719 + r :=
  ⟨3, 5, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1720 + r :=
  ⟨2, 5, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1721 + r :=
  ⟨1, 5, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1722 + r :=
  ⟨0, 5, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1723 + r :=
  ⟨1, 5, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1724 + r :=
  ⟨0, 5, 1699, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1725 + r :=
  ⟨0, 2, 1721, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1726 + r :=
  ⟨1, 2, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1727 + r :=
  ⟨0, 2, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1728 + r :=
  ⟨0, 11, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1729 + r :=
  ⟨1, 3, 1721, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1730 + r :=
  ⟨0, 3, 1721, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1731 + r :=
  ⟨1, 3, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1732 + r :=
  ⟨0, 3, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1733 + r :=
  ⟨1, 5, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1734 + r :=
  ⟨0, 5, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1735 + r :=
  ⟨1, 13, 1567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1736 + r :=
  ⟨0, 13, 1567, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1737 + r :=
  ⟨0, 2, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1738 + r :=
  ⟨2, 11, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1739 + r :=
  ⟨1, 11, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1740 + r :=
  ⟨0, 11, 1619, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1741 + r :=
  ⟨1, 3, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1742 + r :=
  ⟨0, 3, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1743 + r :=
  ⟨2, 2, 1741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1744 + r :=
  ⟨1, 2, 1741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1745 + r :=
  ⟨0, 2, 1741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1746 + r :=
  ⟨0, 5, 1721, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1747 + r :=
  ⟨1, 5, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1748 + r :=
  ⟨0, 5, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1749 + r :=
  ⟨1, 3, 1741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1750 + r :=
  ⟨0, 3, 1741, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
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
  · exact exists_1621
  · exact exists_1622
  · exact exists_1623
  · exact exists_1624
  · exact exists_1625
private theorem block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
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
  · exact exists_1646
  · exact exists_1647
  · exact exists_1648
  · exact exists_1649
  · exact exists_1650
private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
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
  · exact exists_1671
  · exact exists_1672
  · exact exists_1673
  · exact exists_1674
  · exact exists_1675
private theorem block_1676_1700 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1700) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_1676
  · exact exists_1677
  · exact exists_1678
  · exact exists_1679
  · exact exists_1680
  · exact exists_1681
  · exact exists_1682
  · exact exists_1683
  · exact exists_1684
  · exact exists_1685
  · exact exists_1686
  · exact exists_1687
  · exact exists_1688
  · exact exists_1689
  · exact exists_1690
  · exact exists_1691
  · exact exists_1692
  · exact exists_1693
  · exact exists_1694
  · exact exists_1695
  · exact exists_1696
  · exact exists_1697
  · exact exists_1698
  · exact exists_1699
  · exact exists_1700
private theorem block_1701_1725 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1725) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_1701
  · exact exists_1702
  · exact exists_1703
  · exact exists_1704
  · exact exists_1705
  · exact exists_1706
  · exact exists_1707
  · exact exists_1708
  · exact exists_1709
  · exact exists_1710
  · exact exists_1711
  · exact exists_1712
  · exact exists_1713
  · exact exists_1714
  · exact exists_1715
  · exact exists_1716
  · exact exists_1717
  · exact exists_1718
  · exact exists_1719
  · exact exists_1720
  · exact exists_1721
  · exact exists_1722
  · exact exists_1723
  · exact exists_1724
  · exact exists_1725
private theorem block_1726_1750 (n : ℕ) (hlo : 1726 ≤ n) (hhi : n ≤ 1750) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  interval_cases n
  · exact exists_1726
  · exact exists_1727
  · exact exists_1728
  · exact exists_1729
  · exact exists_1730
  · exact exists_1731
  · exact exists_1732
  · exact exists_1733
  · exact exists_1734
  · exact exists_1735
  · exact exists_1736
  · exact exists_1737
  · exact exists_1738
  · exact exists_1739
  · exact exists_1740
  · exact exists_1741
  · exact exists_1742
  · exact exists_1743
  · exact exists_1744
  · exact exists_1745
  · exact exists_1746
  · exact exists_1747
  · exact exists_1748
  · exact exists_1749
  · exact exists_1750

private theorem of_range (n : ℕ) (hlo : 1601 ≤ n) (hN : n ≤ 1750) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  rcases Nat.lt_or_ge n 1626 with h1626 | h1626
  · exact block_1601_1625 n hlo (Nat.lt_succ_iff.mp h1626) h0
  rcases Nat.lt_or_ge n 1651 with h1651 | h1651
  · exact block_1626_1650 n h1626 (Nat.lt_succ_iff.mp h1651) h0
  rcases Nat.lt_or_ge n 1676 with h1676 | h1676
  · exact block_1651_1675 n h1651 (Nat.lt_succ_iff.mp h1676) h0
  rcases Nat.lt_or_ge n 1701 with h1701 | h1701
  · exact block_1676_1700 n h1676 (Nat.lt_succ_iff.mp h1701) h0
  rcases Nat.lt_or_ge n 1726 with h1726 | h1726
  · exact block_1701_1725 n h1701 (Nat.lt_succ_iff.mp h1726) h0
  exact block_1726_1750 n h1726 hN h0

def H1 : Prop := ∀ n : ℕ, 1600 < n → n ≤ 1750 → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

def H2 : Prop := ∀ n : ℕ, 1750 < n → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1601 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1750
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
