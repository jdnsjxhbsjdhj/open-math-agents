import OMAReductions.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219026.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 1750 (cases in [1601, 1750]). -/

namespace OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1601 (ho : Odd 1601) : ∃ p : ℕ, p ≤ 1601 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1601 - p) ∧ Nat.Prime (2 * 1601 + p - 2) :=
  ⟨113, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1602 (ho : Odd 1602) : ∃ p : ℕ, p ≤ 1602 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1602 - p) ∧ Nat.Prime (2 * 1602 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1603 (ho : Odd 1603) : ∃ p : ℕ, p ≤ 1603 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1603 - p) ∧ Nat.Prime (2 * 1603 + p - 2) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1604 (ho : Odd 1604) : ∃ p : ℕ, p ≤ 1604 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1604 - p) ∧ Nat.Prime (2 * 1604 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1605 (ho : Odd 1605) : ∃ p : ℕ, p ≤ 1605 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1605 - p) ∧ Nat.Prime (2 * 1605 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1606 (ho : Odd 1606) : ∃ p : ℕ, p ≤ 1606 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1606 - p) ∧ Nat.Prime (2 * 1606 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1607 (ho : Odd 1607) : ∃ p : ℕ, p ≤ 1607 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1607 - p) ∧ Nat.Prime (2 * 1607 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1608 (ho : Odd 1608) : ∃ p : ℕ, p ≤ 1608 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1608 - p) ∧ Nat.Prime (2 * 1608 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1609 (ho : Odd 1609) : ∃ p : ℕ, p ≤ 1609 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1609 - p) ∧ Nat.Prime (2 * 1609 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1610 (ho : Odd 1610) : ∃ p : ℕ, p ≤ 1610 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1610 - p) ∧ Nat.Prime (2 * 1610 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1611 (ho : Odd 1611) : ∃ p : ℕ, p ≤ 1611 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1611 - p) ∧ Nat.Prime (2 * 1611 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1612 (ho : Odd 1612) : ∃ p : ℕ, p ≤ 1612 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1612 - p) ∧ Nat.Prime (2 * 1612 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1613 (ho : Odd 1613) : ∃ p : ℕ, p ≤ 1613 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1613 - p) ∧ Nat.Prime (2 * 1613 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1614 (ho : Odd 1614) : ∃ p : ℕ, p ≤ 1614 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1614 - p) ∧ Nat.Prime (2 * 1614 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1615 (ho : Odd 1615) : ∃ p : ℕ, p ≤ 1615 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1615 - p) ∧ Nat.Prime (2 * 1615 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1616 (ho : Odd 1616) : ∃ p : ℕ, p ≤ 1616 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1616 - p) ∧ Nat.Prime (2 * 1616 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1617 (ho : Odd 1617) : ∃ p : ℕ, p ≤ 1617 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1617 - p) ∧ Nat.Prime (2 * 1617 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1618 (ho : Odd 1618) : ∃ p : ℕ, p ≤ 1618 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1618 - p) ∧ Nat.Prime (2 * 1618 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1619 (ho : Odd 1619) : ∃ p : ℕ, p ≤ 1619 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1619 - p) ∧ Nat.Prime (2 * 1619 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1620 (ho : Odd 1620) : ∃ p : ℕ, p ≤ 1620 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1620 - p) ∧ Nat.Prime (2 * 1620 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1621 (ho : Odd 1621) : ∃ p : ℕ, p ≤ 1621 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1621 - p) ∧ Nat.Prime (2 * 1621 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1622 (ho : Odd 1622) : ∃ p : ℕ, p ≤ 1622 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1622 - p) ∧ Nat.Prime (2 * 1622 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1623 (ho : Odd 1623) : ∃ p : ℕ, p ≤ 1623 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1623 - p) ∧ Nat.Prime (2 * 1623 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1624 (ho : Odd 1624) : ∃ p : ℕ, p ≤ 1624 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1624 - p) ∧ Nat.Prime (2 * 1624 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1625 (ho : Odd 1625) : ∃ p : ℕ, p ≤ 1625 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1625 - p) ∧ Nat.Prime (2 * 1625 + p - 2) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1626 (ho : Odd 1626) : ∃ p : ℕ, p ≤ 1626 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1626 - p) ∧ Nat.Prime (2 * 1626 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1627 (ho : Odd 1627) : ∃ p : ℕ, p ≤ 1627 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1627 - p) ∧ Nat.Prime (2 * 1627 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1628 (ho : Odd 1628) : ∃ p : ℕ, p ≤ 1628 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1628 - p) ∧ Nat.Prime (2 * 1628 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1629 (ho : Odd 1629) : ∃ p : ℕ, p ≤ 1629 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1629 - p) ∧ Nat.Prime (2 * 1629 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1630 (ho : Odd 1630) : ∃ p : ℕ, p ≤ 1630 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1630 - p) ∧ Nat.Prime (2 * 1630 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1631 (ho : Odd 1631) : ∃ p : ℕ, p ≤ 1631 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1631 - p) ∧ Nat.Prime (2 * 1631 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1632 (ho : Odd 1632) : ∃ p : ℕ, p ≤ 1632 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1632 - p) ∧ Nat.Prime (2 * 1632 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1633 (ho : Odd 1633) : ∃ p : ℕ, p ≤ 1633 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1633 - p) ∧ Nat.Prime (2 * 1633 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1634 (ho : Odd 1634) : ∃ p : ℕ, p ≤ 1634 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1634 - p) ∧ Nat.Prime (2 * 1634 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1635 (ho : Odd 1635) : ∃ p : ℕ, p ≤ 1635 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1635 - p) ∧ Nat.Prime (2 * 1635 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1636 (ho : Odd 1636) : ∃ p : ℕ, p ≤ 1636 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1636 - p) ∧ Nat.Prime (2 * 1636 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1637 (ho : Odd 1637) : ∃ p : ℕ, p ≤ 1637 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1637 - p) ∧ Nat.Prime (2 * 1637 + p - 2) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 (ho : Odd 1638) : ∃ p : ℕ, p ≤ 1638 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1638 - p) ∧ Nat.Prime (2 * 1638 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1639 (ho : Odd 1639) : ∃ p : ℕ, p ≤ 1639 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1639 - p) ∧ Nat.Prime (2 * 1639 + p - 2) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 (ho : Odd 1640) : ∃ p : ℕ, p ≤ 1640 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1640 - p) ∧ Nat.Prime (2 * 1640 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1641 (ho : Odd 1641) : ∃ p : ℕ, p ≤ 1641 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1641 - p) ∧ Nat.Prime (2 * 1641 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 (ho : Odd 1642) : ∃ p : ℕ, p ≤ 1642 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1642 - p) ∧ Nat.Prime (2 * 1642 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1643 (ho : Odd 1643) : ∃ p : ℕ, p ≤ 1643 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1643 - p) ∧ Nat.Prime (2 * 1643 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 (ho : Odd 1644) : ∃ p : ℕ, p ≤ 1644 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1644 - p) ∧ Nat.Prime (2 * 1644 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1645 (ho : Odd 1645) : ∃ p : ℕ, p ≤ 1645 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1645 - p) ∧ Nat.Prime (2 * 1645 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 (ho : Odd 1646) : ∃ p : ℕ, p ≤ 1646 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1646 - p) ∧ Nat.Prime (2 * 1646 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1647 (ho : Odd 1647) : ∃ p : ℕ, p ≤ 1647 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1647 - p) ∧ Nat.Prime (2 * 1647 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 (ho : Odd 1648) : ∃ p : ℕ, p ≤ 1648 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1648 - p) ∧ Nat.Prime (2 * 1648 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1649 (ho : Odd 1649) : ∃ p : ℕ, p ≤ 1649 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1649 - p) ∧ Nat.Prime (2 * 1649 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 (ho : Odd 1650) : ∃ p : ℕ, p ≤ 1650 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1650 - p) ∧ Nat.Prime (2 * 1650 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1651 (ho : Odd 1651) : ∃ p : ℕ, p ≤ 1651 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1651 - p) ∧ Nat.Prime (2 * 1651 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 (ho : Odd 1652) : ∃ p : ℕ, p ≤ 1652 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1652 - p) ∧ Nat.Prime (2 * 1652 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1653 (ho : Odd 1653) : ∃ p : ℕ, p ≤ 1653 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1653 - p) ∧ Nat.Prime (2 * 1653 + p - 2) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 (ho : Odd 1654) : ∃ p : ℕ, p ≤ 1654 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1654 - p) ∧ Nat.Prime (2 * 1654 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1655 (ho : Odd 1655) : ∃ p : ℕ, p ≤ 1655 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1655 - p) ∧ Nat.Prime (2 * 1655 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 (ho : Odd 1656) : ∃ p : ℕ, p ≤ 1656 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1656 - p) ∧ Nat.Prime (2 * 1656 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1657 (ho : Odd 1657) : ∃ p : ℕ, p ≤ 1657 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1657 - p) ∧ Nat.Prime (2 * 1657 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 (ho : Odd 1658) : ∃ p : ℕ, p ≤ 1658 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1658 - p) ∧ Nat.Prime (2 * 1658 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1659 (ho : Odd 1659) : ∃ p : ℕ, p ≤ 1659 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1659 - p) ∧ Nat.Prime (2 * 1659 + p - 2) :=
  ⟨97, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 (ho : Odd 1660) : ∃ p : ℕ, p ≤ 1660 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1660 - p) ∧ Nat.Prime (2 * 1660 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1661 (ho : Odd 1661) : ∃ p : ℕ, p ≤ 1661 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1661 - p) ∧ Nat.Prime (2 * 1661 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 (ho : Odd 1662) : ∃ p : ℕ, p ≤ 1662 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1662 - p) ∧ Nat.Prime (2 * 1662 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1663 (ho : Odd 1663) : ∃ p : ℕ, p ≤ 1663 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1663 - p) ∧ Nat.Prime (2 * 1663 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 (ho : Odd 1664) : ∃ p : ℕ, p ≤ 1664 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1664 - p) ∧ Nat.Prime (2 * 1664 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1665 (ho : Odd 1665) : ∃ p : ℕ, p ≤ 1665 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1665 - p) ∧ Nat.Prime (2 * 1665 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 (ho : Odd 1666) : ∃ p : ℕ, p ≤ 1666 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1666 - p) ∧ Nat.Prime (2 * 1666 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1667 (ho : Odd 1667) : ∃ p : ℕ, p ≤ 1667 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1667 - p) ∧ Nat.Prime (2 * 1667 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 (ho : Odd 1668) : ∃ p : ℕ, p ≤ 1668 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1668 - p) ∧ Nat.Prime (2 * 1668 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1669 (ho : Odd 1669) : ∃ p : ℕ, p ≤ 1669 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1669 - p) ∧ Nat.Prime (2 * 1669 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 (ho : Odd 1670) : ∃ p : ℕ, p ≤ 1670 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1670 - p) ∧ Nat.Prime (2 * 1670 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1671 (ho : Odd 1671) : ∃ p : ℕ, p ≤ 1671 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1671 - p) ∧ Nat.Prime (2 * 1671 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 (ho : Odd 1672) : ∃ p : ℕ, p ≤ 1672 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1672 - p) ∧ Nat.Prime (2 * 1672 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1673 (ho : Odd 1673) : ∃ p : ℕ, p ≤ 1673 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1673 - p) ∧ Nat.Prime (2 * 1673 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 (ho : Odd 1674) : ∃ p : ℕ, p ≤ 1674 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1674 - p) ∧ Nat.Prime (2 * 1674 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1675 (ho : Odd 1675) : ∃ p : ℕ, p ≤ 1675 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1675 - p) ∧ Nat.Prime (2 * 1675 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 (ho : Odd 1676) : ∃ p : ℕ, p ≤ 1676 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1676 - p) ∧ Nat.Prime (2 * 1676 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1677 (ho : Odd 1677) : ∃ p : ℕ, p ≤ 1677 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1677 - p) ∧ Nat.Prime (2 * 1677 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 (ho : Odd 1678) : ∃ p : ℕ, p ≤ 1678 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1678 - p) ∧ Nat.Prime (2 * 1678 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1679 (ho : Odd 1679) : ∃ p : ℕ, p ≤ 1679 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1679 - p) ∧ Nat.Prime (2 * 1679 + p - 2) :=
  ⟨101, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 (ho : Odd 1680) : ∃ p : ℕ, p ≤ 1680 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1680 - p) ∧ Nat.Prime (2 * 1680 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1681 (ho : Odd 1681) : ∃ p : ℕ, p ≤ 1681 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1681 - p) ∧ Nat.Prime (2 * 1681 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 (ho : Odd 1682) : ∃ p : ℕ, p ≤ 1682 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1682 - p) ∧ Nat.Prime (2 * 1682 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1683 (ho : Odd 1683) : ∃ p : ℕ, p ≤ 1683 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1683 - p) ∧ Nat.Prime (2 * 1683 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 (ho : Odd 1684) : ∃ p : ℕ, p ≤ 1684 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1684 - p) ∧ Nat.Prime (2 * 1684 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1685 (ho : Odd 1685) : ∃ p : ℕ, p ≤ 1685 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1685 - p) ∧ Nat.Prime (2 * 1685 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 (ho : Odd 1686) : ∃ p : ℕ, p ≤ 1686 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1686 - p) ∧ Nat.Prime (2 * 1686 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1687 (ho : Odd 1687) : ∃ p : ℕ, p ≤ 1687 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1687 - p) ∧ Nat.Prime (2 * 1687 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 (ho : Odd 1688) : ∃ p : ℕ, p ≤ 1688 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1688 - p) ∧ Nat.Prime (2 * 1688 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1689 (ho : Odd 1689) : ∃ p : ℕ, p ≤ 1689 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1689 - p) ∧ Nat.Prime (2 * 1689 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 (ho : Odd 1690) : ∃ p : ℕ, p ≤ 1690 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1690 - p) ∧ Nat.Prime (2 * 1690 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1691 (ho : Odd 1691) : ∃ p : ℕ, p ≤ 1691 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1691 - p) ∧ Nat.Prime (2 * 1691 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 (ho : Odd 1692) : ∃ p : ℕ, p ≤ 1692 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1692 - p) ∧ Nat.Prime (2 * 1692 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1693 (ho : Odd 1693) : ∃ p : ℕ, p ≤ 1693 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1693 - p) ∧ Nat.Prime (2 * 1693 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 (ho : Odd 1694) : ∃ p : ℕ, p ≤ 1694 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1694 - p) ∧ Nat.Prime (2 * 1694 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1695 (ho : Odd 1695) : ∃ p : ℕ, p ≤ 1695 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1695 - p) ∧ Nat.Prime (2 * 1695 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 (ho : Odd 1696) : ∃ p : ℕ, p ≤ 1696 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1696 - p) ∧ Nat.Prime (2 * 1696 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1697 (ho : Odd 1697) : ∃ p : ℕ, p ≤ 1697 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1697 - p) ∧ Nat.Prime (2 * 1697 + p - 2) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 (ho : Odd 1698) : ∃ p : ℕ, p ≤ 1698 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1698 - p) ∧ Nat.Prime (2 * 1698 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1699 (ho : Odd 1699) : ∃ p : ℕ, p ≤ 1699 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1699 - p) ∧ Nat.Prime (2 * 1699 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 (ho : Odd 1700) : ∃ p : ℕ, p ≤ 1700 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1700 - p) ∧ Nat.Prime (2 * 1700 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1701 (ho : Odd 1701) : ∃ p : ℕ, p ≤ 1701 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1701 - p) ∧ Nat.Prime (2 * 1701 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 (ho : Odd 1702) : ∃ p : ℕ, p ≤ 1702 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1702 - p) ∧ Nat.Prime (2 * 1702 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1703 (ho : Odd 1703) : ∃ p : ℕ, p ≤ 1703 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1703 - p) ∧ Nat.Prime (2 * 1703 + p - 2) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 (ho : Odd 1704) : ∃ p : ℕ, p ≤ 1704 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1704 - p) ∧ Nat.Prime (2 * 1704 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1705 (ho : Odd 1705) : ∃ p : ℕ, p ≤ 1705 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1705 - p) ∧ Nat.Prime (2 * 1705 + p - 2) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 (ho : Odd 1706) : ∃ p : ℕ, p ≤ 1706 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1706 - p) ∧ Nat.Prime (2 * 1706 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1707 (ho : Odd 1707) : ∃ p : ℕ, p ≤ 1707 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1707 - p) ∧ Nat.Prime (2 * 1707 + p - 2) :=
  ⟨211, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 (ho : Odd 1708) : ∃ p : ℕ, p ≤ 1708 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1708 - p) ∧ Nat.Prime (2 * 1708 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1709 (ho : Odd 1709) : ∃ p : ℕ, p ≤ 1709 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1709 - p) ∧ Nat.Prime (2 * 1709 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 (ho : Odd 1710) : ∃ p : ℕ, p ≤ 1710 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1710 - p) ∧ Nat.Prime (2 * 1710 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1711 (ho : Odd 1711) : ∃ p : ℕ, p ≤ 1711 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1711 - p) ∧ Nat.Prime (2 * 1711 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 (ho : Odd 1712) : ∃ p : ℕ, p ≤ 1712 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1712 - p) ∧ Nat.Prime (2 * 1712 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1713 (ho : Odd 1713) : ∃ p : ℕ, p ≤ 1713 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1713 - p) ∧ Nat.Prime (2 * 1713 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 (ho : Odd 1714) : ∃ p : ℕ, p ≤ 1714 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1714 - p) ∧ Nat.Prime (2 * 1714 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1715 (ho : Odd 1715) : ∃ p : ℕ, p ≤ 1715 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1715 - p) ∧ Nat.Prime (2 * 1715 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 (ho : Odd 1716) : ∃ p : ℕ, p ≤ 1716 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1716 - p) ∧ Nat.Prime (2 * 1716 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1717 (ho : Odd 1717) : ∃ p : ℕ, p ≤ 1717 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1717 - p) ∧ Nat.Prime (2 * 1717 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 (ho : Odd 1718) : ∃ p : ℕ, p ≤ 1718 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1718 - p) ∧ Nat.Prime (2 * 1718 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1719 (ho : Odd 1719) : ∃ p : ℕ, p ≤ 1719 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1719 - p) ∧ Nat.Prime (2 * 1719 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 (ho : Odd 1720) : ∃ p : ℕ, p ≤ 1720 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1720 - p) ∧ Nat.Prime (2 * 1720 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1721 (ho : Odd 1721) : ∃ p : ℕ, p ≤ 1721 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1721 - p) ∧ Nat.Prime (2 * 1721 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 (ho : Odd 1722) : ∃ p : ℕ, p ≤ 1722 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1722 - p) ∧ Nat.Prime (2 * 1722 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1723 (ho : Odd 1723) : ∃ p : ℕ, p ≤ 1723 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1723 - p) ∧ Nat.Prime (2 * 1723 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 (ho : Odd 1724) : ∃ p : ℕ, p ≤ 1724 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1724 - p) ∧ Nat.Prime (2 * 1724 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1725 (ho : Odd 1725) : ∃ p : ℕ, p ≤ 1725 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1725 - p) ∧ Nat.Prime (2 * 1725 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 (ho : Odd 1726) : ∃ p : ℕ, p ≤ 1726 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1726 - p) ∧ Nat.Prime (2 * 1726 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1727 (ho : Odd 1727) : ∃ p : ℕ, p ≤ 1727 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1727 - p) ∧ Nat.Prime (2 * 1727 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 (ho : Odd 1728) : ∃ p : ℕ, p ≤ 1728 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1728 - p) ∧ Nat.Prime (2 * 1728 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1729 (ho : Odd 1729) : ∃ p : ℕ, p ≤ 1729 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1729 - p) ∧ Nat.Prime (2 * 1729 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 (ho : Odd 1730) : ∃ p : ℕ, p ≤ 1730 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1730 - p) ∧ Nat.Prime (2 * 1730 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1731 (ho : Odd 1731) : ∃ p : ℕ, p ≤ 1731 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1731 - p) ∧ Nat.Prime (2 * 1731 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 (ho : Odd 1732) : ∃ p : ℕ, p ≤ 1732 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1732 - p) ∧ Nat.Prime (2 * 1732 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1733 (ho : Odd 1733) : ∃ p : ℕ, p ≤ 1733 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1733 - p) ∧ Nat.Prime (2 * 1733 + p - 2) :=
  ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 (ho : Odd 1734) : ∃ p : ℕ, p ≤ 1734 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1734 - p) ∧ Nat.Prime (2 * 1734 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1735 (ho : Odd 1735) : ∃ p : ℕ, p ≤ 1735 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1735 - p) ∧ Nat.Prime (2 * 1735 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 (ho : Odd 1736) : ∃ p : ℕ, p ≤ 1736 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1736 - p) ∧ Nat.Prime (2 * 1736 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1737 (ho : Odd 1737) : ∃ p : ℕ, p ≤ 1737 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1737 - p) ∧ Nat.Prime (2 * 1737 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 (ho : Odd 1738) : ∃ p : ℕ, p ≤ 1738 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1738 - p) ∧ Nat.Prime (2 * 1738 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1739 (ho : Odd 1739) : ∃ p : ℕ, p ≤ 1739 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1739 - p) ∧ Nat.Prime (2 * 1739 + p - 2) :=
  ⟨71, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 (ho : Odd 1740) : ∃ p : ℕ, p ≤ 1740 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1740 - p) ∧ Nat.Prime (2 * 1740 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1741 (ho : Odd 1741) : ∃ p : ℕ, p ≤ 1741 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1741 - p) ∧ Nat.Prime (2 * 1741 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 (ho : Odd 1742) : ∃ p : ℕ, p ≤ 1742 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1742 - p) ∧ Nat.Prime (2 * 1742 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1743 (ho : Odd 1743) : ∃ p : ℕ, p ≤ 1743 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1743 - p) ∧ Nat.Prime (2 * 1743 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 (ho : Odd 1744) : ∃ p : ℕ, p ≤ 1744 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1744 - p) ∧ Nat.Prime (2 * 1744 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1745 (ho : Odd 1745) : ∃ p : ℕ, p ≤ 1745 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1745 - p) ∧ Nat.Prime (2 * 1745 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 (ho : Odd 1746) : ∃ p : ℕ, p ≤ 1746 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1746 - p) ∧ Nat.Prime (2 * 1746 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1747 (ho : Odd 1747) : ∃ p : ℕ, p ≤ 1747 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1747 - p) ∧ Nat.Prime (2 * 1747 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 (ho : Odd 1748) : ∃ p : ℕ, p ≤ 1748 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1748 - p) ∧ Nat.Prime (2 * 1748 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1749 (ho : Odd 1749) : ∃ p : ℕ, p ≤ 1749 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1749 - p) ∧ Nat.Prime (2 * 1749 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 (ho : Odd 1750) : ∃ p : ℕ, p ≤ 1750 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1750 - p) ∧ Nat.Prime (2 * 1750 + p - 2) :=
  absurd ho (by decide)

private theorem block_1601_1625 (n : ℕ) (hlo : 1601 ≤ n) (hhi : n ≤ 1625) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1601 h1
  · exact exists_1602 h1
  · exact exists_1603 h1
  · exact exists_1604 h1
  · exact exists_1605 h1
  · exact exists_1606 h1
  · exact exists_1607 h1
  · exact exists_1608 h1
  · exact exists_1609 h1
  · exact exists_1610 h1
  · exact exists_1611 h1
  · exact exists_1612 h1
  · exact exists_1613 h1
  · exact exists_1614 h1
  · exact exists_1615 h1
  · exact exists_1616 h1
  · exact exists_1617 h1
  · exact exists_1618 h1
  · exact exists_1619 h1
  · exact exists_1620 h1
  · exact exists_1621 h1
  · exact exists_1622 h1
  · exact exists_1623 h1
  · exact exists_1624 h1
  · exact exists_1625 h1
private theorem block_1626_1650 (n : ℕ) (hlo : 1626 ≤ n) (hhi : n ≤ 1650) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1626 h1
  · exact exists_1627 h1
  · exact exists_1628 h1
  · exact exists_1629 h1
  · exact exists_1630 h1
  · exact exists_1631 h1
  · exact exists_1632 h1
  · exact exists_1633 h1
  · exact exists_1634 h1
  · exact exists_1635 h1
  · exact exists_1636 h1
  · exact exists_1637 h1
  · exact exists_1638 h1
  · exact exists_1639 h1
  · exact exists_1640 h1
  · exact exists_1641 h1
  · exact exists_1642 h1
  · exact exists_1643 h1
  · exact exists_1644 h1
  · exact exists_1645 h1
  · exact exists_1646 h1
  · exact exists_1647 h1
  · exact exists_1648 h1
  · exact exists_1649 h1
  · exact exists_1650 h1
private theorem block_1651_1675 (n : ℕ) (hlo : 1651 ≤ n) (hhi : n ≤ 1675) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1651 h1
  · exact exists_1652 h1
  · exact exists_1653 h1
  · exact exists_1654 h1
  · exact exists_1655 h1
  · exact exists_1656 h1
  · exact exists_1657 h1
  · exact exists_1658 h1
  · exact exists_1659 h1
  · exact exists_1660 h1
  · exact exists_1661 h1
  · exact exists_1662 h1
  · exact exists_1663 h1
  · exact exists_1664 h1
  · exact exists_1665 h1
  · exact exists_1666 h1
  · exact exists_1667 h1
  · exact exists_1668 h1
  · exact exists_1669 h1
  · exact exists_1670 h1
  · exact exists_1671 h1
  · exact exists_1672 h1
  · exact exists_1673 h1
  · exact exists_1674 h1
  · exact exists_1675 h1
private theorem block_1676_1700 (n : ℕ) (hlo : 1676 ≤ n) (hhi : n ≤ 1700) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1676 h1
  · exact exists_1677 h1
  · exact exists_1678 h1
  · exact exists_1679 h1
  · exact exists_1680 h1
  · exact exists_1681 h1
  · exact exists_1682 h1
  · exact exists_1683 h1
  · exact exists_1684 h1
  · exact exists_1685 h1
  · exact exists_1686 h1
  · exact exists_1687 h1
  · exact exists_1688 h1
  · exact exists_1689 h1
  · exact exists_1690 h1
  · exact exists_1691 h1
  · exact exists_1692 h1
  · exact exists_1693 h1
  · exact exists_1694 h1
  · exact exists_1695 h1
  · exact exists_1696 h1
  · exact exists_1697 h1
  · exact exists_1698 h1
  · exact exists_1699 h1
  · exact exists_1700 h1
private theorem block_1701_1725 (n : ℕ) (hlo : 1701 ≤ n) (hhi : n ≤ 1725) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1701 h1
  · exact exists_1702 h1
  · exact exists_1703 h1
  · exact exists_1704 h1
  · exact exists_1705 h1
  · exact exists_1706 h1
  · exact exists_1707 h1
  · exact exists_1708 h1
  · exact exists_1709 h1
  · exact exists_1710 h1
  · exact exists_1711 h1
  · exact exists_1712 h1
  · exact exists_1713 h1
  · exact exists_1714 h1
  · exact exists_1715 h1
  · exact exists_1716 h1
  · exact exists_1717 h1
  · exact exists_1718 h1
  · exact exists_1719 h1
  · exact exists_1720 h1
  · exact exists_1721 h1
  · exact exists_1722 h1
  · exact exists_1723 h1
  · exact exists_1724 h1
  · exact exists_1725 h1
private theorem block_1726_1750 (n : ℕ) (hlo : 1726 ≤ n) (hhi : n ≤ 1750) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1726 h1
  · exact exists_1727 h1
  · exact exists_1728 h1
  · exact exists_1729 h1
  · exact exists_1730 h1
  · exact exists_1731 h1
  · exact exists_1732 h1
  · exact exists_1733 h1
  · exact exists_1734 h1
  · exact exists_1735 h1
  · exact exists_1736 h1
  · exact exists_1737 h1
  · exact exists_1738 h1
  · exact exists_1739 h1
  · exact exists_1740 h1
  · exact exists_1741 h1
  · exact exists_1742 h1
  · exact exists_1743 h1
  · exact exists_1744 h1
  · exact exists_1745 h1
  · exact exists_1746 h1
  · exact exists_1747 h1
  · exact exists_1748 h1
  · exact exists_1749 h1
  · exact exists_1750 h1

private theorem of_range (n : ℕ) (hlo : 1601 ≤ n) (hN : n ≤ 1750) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  rcases Nat.lt_or_ge n 1626 with h1626 | h1626
  · exact block_1601_1625 n hlo (Nat.lt_succ_iff.mp h1626) h0 h1
  rcases Nat.lt_or_ge n 1651 with h1651 | h1651
  · exact block_1626_1650 n h1626 (Nat.lt_succ_iff.mp h1651) h0 h1
  rcases Nat.lt_or_ge n 1676 with h1676 | h1676
  · exact block_1651_1675 n h1651 (Nat.lt_succ_iff.mp h1676) h0 h1
  rcases Nat.lt_or_ge n 1701 with h1701 | h1701
  · exact block_1676_1700 n h1676 (Nat.lt_succ_iff.mp h1701) h0 h1
  rcases Nat.lt_or_ge n 1726 with h1726 | h1726
  · exact block_1701_1725 n h1701 (Nat.lt_succ_iff.mp h1726) h0 h1
  exact block_1726_1750 n h1726 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1600 < n → n ≤ 1750 → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

def H2 : Prop := ∀ n : ℕ, 1750 < n → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1601 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1750
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
