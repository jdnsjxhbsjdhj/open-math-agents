import OMAReductions.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1 at m = 1750 (cases in [1601, 1750]). -/

namespace OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1601 (hm : 1601 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1601 ∧ (1601 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 (hm : 1602 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1602 ∧ (1602 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1603 (hm : 1603 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1603 ∧ (1603 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 (hm : 1604 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1604 ∧ (1604 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1605 (hm : 1605 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1605 ∧ (1605 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 (hm : 1606 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1606 ∧ (1606 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1607 (hm : 1607 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1607 ∧ (1607 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 (hm : 1608 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1608 ∧ (1608 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1609 (hm : 1609 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1609 ∧ (1609 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 (hm : 1610 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1610 ∧ (1610 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1611 (hm : 1611 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1611 ∧ (1611 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 (hm : 1612 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1612 ∧ (1612 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1613 (hm : 1613 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1613 ∧ (1613 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 (hm : 1614 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1614 ∧ (1614 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1615 (hm : 1615 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1615 ∧ (1615 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 (hm : 1616 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1616 ∧ (1616 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1617 (hm : 1617 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1617 ∧ (1617 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 (hm : 1618 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1618 ∧ (1618 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1619 (hm : 1619 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1619 ∧ (1619 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 (hm : 1620 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1620 ∧ (1620 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1621 (hm : 1621 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1621 ∧ (1621 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 (hm : 1622 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1622 ∧ (1622 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1623 (hm : 1623 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1623 ∧ (1623 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 (hm : 1624 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1624 ∧ (1624 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1625 (hm : 1625 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1625 ∧ (1625 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 (hm : 1626 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1626 ∧ (1626 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1627 (hm : 1627 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1627 ∧ (1627 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 (hm : 1628 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1628 ∧ (1628 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1629 (hm : 1629 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1629 ∧ (1629 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 (hm : 1630 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1630 ∧ (1630 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1631 (hm : 1631 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1631 ∧ (1631 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 (hm : 1632 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1632 ∧ (1632 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1633 (hm : 1633 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1633 ∧ (1633 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 (hm : 1634 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1634 ∧ (1634 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1635 (hm : 1635 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1635 ∧ (1635 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 (hm : 1636 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1636 ∧ (1636 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1637 (hm : 1637 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1637 ∧ (1637 * k + 1).Prime :=
  ⟨38, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 (hm : 1638 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1638 ∧ (1638 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1639 (hm : 1639 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1639 ∧ (1639 * k + 1).Prime :=
  ⟨28, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 (hm : 1640 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1640 ∧ (1640 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1641 (hm : 1641 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1641 ∧ (1641 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 (hm : 1642 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1642 ∧ (1642 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1643 (hm : 1643 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1643 ∧ (1643 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 (hm : 1644 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1644 ∧ (1644 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1645 (hm : 1645 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1645 ∧ (1645 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 (hm : 1646 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1646 ∧ (1646 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1647 (hm : 1647 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1647 ∧ (1647 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 (hm : 1648 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1648 ∧ (1648 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1649 (hm : 1649 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1649 ∧ (1649 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 (hm : 1650 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1650 ∧ (1650 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1651 (hm : 1651 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1651 ∧ (1651 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 (hm : 1652 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1652 ∧ (1652 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1653 (hm : 1653 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1653 ∧ (1653 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 (hm : 1654 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1654 ∧ (1654 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1655 (hm : 1655 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1655 ∧ (1655 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 (hm : 1656 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1656 ∧ (1656 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1657 (hm : 1657 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1657 ∧ (1657 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 (hm : 1658 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1658 ∧ (1658 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1659 (hm : 1659 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1659 ∧ (1659 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 (hm : 1660 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1660 ∧ (1660 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1661 (hm : 1661 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1661 ∧ (1661 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 (hm : 1662 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1662 ∧ (1662 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1663 (hm : 1663 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1663 ∧ (1663 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 (hm : 1664 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1664 ∧ (1664 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1665 (hm : 1665 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1665 ∧ (1665 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 (hm : 1666 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1666 ∧ (1666 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1667 (hm : 1667 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1667 ∧ (1667 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 (hm : 1668 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1668 ∧ (1668 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1669 (hm : 1669 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1669 ∧ (1669 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 (hm : 1670 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1670 ∧ (1670 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1671 (hm : 1671 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1671 ∧ (1671 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 (hm : 1672 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1672 ∧ (1672 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1673 (hm : 1673 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1673 ∧ (1673 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 (hm : 1674 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1674 ∧ (1674 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1675 (hm : 1675 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1675 ∧ (1675 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 (hm : 1676 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1676 ∧ (1676 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1677 (hm : 1677 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1677 ∧ (1677 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 (hm : 1678 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1678 ∧ (1678 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1679 (hm : 1679 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1679 ∧ (1679 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 (hm : 1680 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1680 ∧ (1680 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1681 (hm : 1681 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1681 ∧ (1681 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 (hm : 1682 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1682 ∧ (1682 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1683 (hm : 1683 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1683 ∧ (1683 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 (hm : 1684 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1684 ∧ (1684 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1685 (hm : 1685 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1685 ∧ (1685 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 (hm : 1686 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1686 ∧ (1686 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1687 (hm : 1687 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1687 ∧ (1687 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 (hm : 1688 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1688 ∧ (1688 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1689 (hm : 1689 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1689 ∧ (1689 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 (hm : 1690 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1690 ∧ (1690 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1691 (hm : 1691 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1691 ∧ (1691 * k + 1).Prime :=
  ⟨42, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 (hm : 1692 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1692 ∧ (1692 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1693 (hm : 1693 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1693 ∧ (1693 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 (hm : 1694 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1694 ∧ (1694 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1695 (hm : 1695 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1695 ∧ (1695 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 (hm : 1696 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1696 ∧ (1696 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1697 (hm : 1697 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1697 ∧ (1697 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 (hm : 1698 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1698 ∧ (1698 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1699 (hm : 1699 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1699 ∧ (1699 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 (hm : 1700 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1700 ∧ (1700 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1701 (hm : 1701 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1701 ∧ (1701 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 (hm : 1702 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1702 ∧ (1702 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1703 (hm : 1703 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1703 ∧ (1703 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 (hm : 1704 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1704 ∧ (1704 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1705 (hm : 1705 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1705 ∧ (1705 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 (hm : 1706 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1706 ∧ (1706 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1707 (hm : 1707 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1707 ∧ (1707 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 (hm : 1708 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1708 ∧ (1708 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1709 (hm : 1709 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1709 ∧ (1709 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 (hm : 1710 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1710 ∧ (1710 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1711 (hm : 1711 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1711 ∧ (1711 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 (hm : 1712 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1712 ∧ (1712 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1713 (hm : 1713 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1713 ∧ (1713 * k + 1).Prime :=
  ⟨16, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 (hm : 1714 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1714 ∧ (1714 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1715 (hm : 1715 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1715 ∧ (1715 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 (hm : 1716 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1716 ∧ (1716 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1717 (hm : 1717 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1717 ∧ (1717 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 (hm : 1718 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1718 ∧ (1718 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1719 (hm : 1719 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1719 ∧ (1719 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 (hm : 1720 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1720 ∧ (1720 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1721 (hm : 1721 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1721 ∧ (1721 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 (hm : 1722 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1722 ∧ (1722 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1723 (hm : 1723 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1723 ∧ (1723 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 (hm : 1724 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1724 ∧ (1724 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1725 (hm : 1725 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1725 ∧ (1725 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 (hm : 1726 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1726 ∧ (1726 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1727 (hm : 1727 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1727 ∧ (1727 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 (hm : 1728 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1728 ∧ (1728 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1729 (hm : 1729 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1729 ∧ (1729 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 (hm : 1730 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1730 ∧ (1730 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1731 (hm : 1731 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1731 ∧ (1731 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 (hm : 1732 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1732 ∧ (1732 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1733 (hm : 1733 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1733 ∧ (1733 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 (hm : 1734 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1734 ∧ (1734 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1735 (hm : 1735 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1735 ∧ (1735 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 (hm : 1736 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1736 ∧ (1736 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1737 (hm : 1737 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1737 ∧ (1737 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 (hm : 1738 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1738 ∧ (1738 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1739 (hm : 1739 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1739 ∧ (1739 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 (hm : 1740 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1740 ∧ (1740 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1741 (hm : 1741 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1741 ∧ (1741 * k + 1).Prime :=
  ⟨22, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 (hm : 1742 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1742 ∧ (1742 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1743 (hm : 1743 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1743 ∧ (1743 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 (hm : 1744 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1744 ∧ (1744 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1745 (hm : 1745 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1745 ∧ (1745 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 (hm : 1746 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1746 ∧ (1746 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1747 (hm : 1747 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1747 ∧ (1747 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 (hm : 1748 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1748 ∧ (1748 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1749 (hm : 1749 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1749 ∧ (1749 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 (hm : 1750 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1750 ∧ (1750 * k + 1).Prime :=
  absurd hm (by norm_num)

private theorem block_1601_1625 (m : ℕ) (hlo : 1601 ≤ m) (hhi : m ≤ 1625) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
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
private theorem block_1626_1650 (m : ℕ) (hlo : 1626 ≤ m) (hhi : m ≤ 1650) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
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
private theorem block_1651_1675 (m : ℕ) (hlo : 1651 ≤ m) (hhi : m ≤ 1675) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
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
private theorem block_1676_1700 (m : ℕ) (hlo : 1676 ≤ m) (hhi : m ≤ 1700) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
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
private theorem block_1701_1725 (m : ℕ) (hlo : 1701 ≤ m) (hhi : m ≤ 1725) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1701 h0
  · exact exists_1702 h0
  · exact exists_1703 h0
  · exact exists_1704 h0
  · exact exists_1705 h0
  · exact exists_1706 h0
  · exact exists_1707 h0
  · exact exists_1708 h0
  · exact exists_1709 h0
  · exact exists_1710 h0
  · exact exists_1711 h0
  · exact exists_1712 h0
  · exact exists_1713 h0
  · exact exists_1714 h0
  · exact exists_1715 h0
  · exact exists_1716 h0
  · exact exists_1717 h0
  · exact exists_1718 h0
  · exact exists_1719 h0
  · exact exists_1720 h0
  · exact exists_1721 h0
  · exact exists_1722 h0
  · exact exists_1723 h0
  · exact exists_1724 h0
  · exact exists_1725 h0
private theorem block_1726_1750 (m : ℕ) (hlo : 1726 ≤ m) (hhi : m ≤ 1750) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
  · exact exists_1726 h0
  · exact exists_1727 h0
  · exact exists_1728 h0
  · exact exists_1729 h0
  · exact exists_1730 h0
  · exact exists_1731 h0
  · exact exists_1732 h0
  · exact exists_1733 h0
  · exact exists_1734 h0
  · exact exists_1735 h0
  · exact exists_1736 h0
  · exact exists_1737 h0
  · exact exists_1738 h0
  · exact exists_1739 h0
  · exact exists_1740 h0
  · exact exists_1741 h0
  · exact exists_1742 h0
  · exact exists_1743 h0
  · exact exists_1744 h0
  · exact exists_1745 h0
  · exact exists_1746 h0
  · exact exists_1747 h0
  · exact exists_1748 h0
  · exact exists_1749 h0
  · exact exists_1750 h0

private theorem of_range (m : ℕ) (hlo : 1601 ≤ m) (hN : m ≤ 1750) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  rcases Nat.lt_or_ge m 1626 with h1626 | h1626
  · exact block_1601_1625 m hlo (Nat.lt_succ_iff.mp h1626) h0
  rcases Nat.lt_or_ge m 1651 with h1651 | h1651
  · exact block_1626_1650 m h1626 (Nat.lt_succ_iff.mp h1651) h0
  rcases Nat.lt_or_ge m 1676 with h1676 | h1676
  · exact block_1651_1675 m h1651 (Nat.lt_succ_iff.mp h1676) h0
  rcases Nat.lt_or_ge m 1701 with h1701 | h1701
  · exact block_1676_1700 m h1676 (Nat.lt_succ_iff.mp h1701) h0
  rcases Nat.lt_or_ge m 1726 with h1726 | h1726
  · exact block_1701_1725 m h1701 (Nat.lt_succ_iff.mp h1726) h0
  exact block_1726_1750 m h1726 hN h0

def H1 : Prop := ∀ m : ℕ, 1600 < m → m ≤ 1750 → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

def H2 : Prop := ∀ m : ℕ, 1750 < m → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1601 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1750
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
