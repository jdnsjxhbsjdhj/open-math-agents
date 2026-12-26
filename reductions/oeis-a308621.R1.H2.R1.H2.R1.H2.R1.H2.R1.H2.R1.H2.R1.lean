import OMAReductions.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a308621.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1770 (cases in [1621, 1770]). -/

namespace OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1621 : ∃ a b c d : ℕ, 1621 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 44, 0, 0, by norm_num⟩
private theorem exists_1622 : ∃ a b c d : ℕ, 1622 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 54, 0, 0, by norm_num⟩
private theorem exists_1623 : ∃ a b c d : ℕ, 1623 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 54, 1, 0, by norm_num⟩
private theorem exists_1624 : ∃ a b c d : ℕ, 1624 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 44, 2, 0, by norm_num⟩
private theorem exists_1625 : ∃ a b c d : ℕ, 1625 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 56, 0, 0, by norm_num⟩
private theorem exists_1626 : ∃ a b c d : ℕ, 1626 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 56, 1, 0, by norm_num⟩
private theorem exists_1627 : ∃ a b c d : ℕ, 1627 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 51, 0, 0, by norm_num⟩
private theorem exists_1628 : ∃ a b c d : ℕ, 1628 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 51, 1, 0, by norm_num⟩
private theorem exists_1629 : ∃ a b c d : ℕ, 1629 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 54, 3, 0, by norm_num⟩
private theorem exists_1630 : ∃ a b c d : ℕ, 1630 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 51, 2, 0, by norm_num⟩
private theorem exists_1631 : ∃ a b c d : ℕ, 1631 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 45, 0, 0, by norm_num⟩
private theorem exists_1632 : ∃ a b c d : ℕ, 1632 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 55, 0, 0, by norm_num⟩
private theorem exists_1633 : ∃ a b c d : ℕ, 1633 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 56, 0, 0, by norm_num⟩
private theorem exists_1634 : ∃ a b c d : ℕ, 1634 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 56, 1, 0, by norm_num⟩
private theorem exists_1635 : ∃ a b c d : ℕ, 1635 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 55, 2, 0, by norm_num⟩
private theorem exists_1636 : ∃ a b c d : ℕ, 1636 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 56, 2, 0, by norm_num⟩
private theorem exists_1637 : ∃ a b c d : ℕ, 1637 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 54, 4, 0, by norm_num⟩
private theorem exists_1638 : ∃ a b c d : ℕ, 1638 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 45, 3, 0, by norm_num⟩
private theorem exists_1639 : ∃ a b c d : ℕ, 1639 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 54, 0, 0, by norm_num⟩
private theorem exists_1640 : ∃ a b c d : ℕ, 1640 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 54, 1, 0, by norm_num⟩
private theorem exists_1641 : ∃ a b c d : ℕ, 1641 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨40, 40, 0, 0, by norm_num⟩
private theorem exists_1642 : ∃ a b c d : ℕ, 1642 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 56, 0, 0, by norm_num⟩
private theorem exists_1643 : ∃ a b c d : ℕ, 1643 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 46, 0, 0, by norm_num⟩
private theorem exists_1644 : ∃ a b c d : ℕ, 1644 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 46, 1, 0, by norm_num⟩
private theorem exists_1645 : ∃ a b c d : ℕ, 1645 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 42, 0, 0, by norm_num⟩
private theorem exists_1646 : ∃ a b c d : ℕ, 1646 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 55, 0, 0, by norm_num⟩
private theorem exists_1647 : ∃ a b c d : ℕ, 1647 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 55, 1, 0, by norm_num⟩
private theorem exists_1648 : ∃ a b c d : ℕ, 1648 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 42, 2, 0, by norm_num⟩
private theorem exists_1649 : ∃ a b c d : ℕ, 1649 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 55, 2, 0, by norm_num⟩
private theorem exists_1650 : ∃ a b c d : ℕ, 1650 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 43, 0, 0, by norm_num⟩
private theorem exists_1651 : ∃ a b c d : ℕ, 1651 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 43, 1, 0, by norm_num⟩
private theorem exists_1652 : ∃ a b c d : ℕ, 1652 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 56, 0, 0, by norm_num⟩
private theorem exists_1653 : ∃ a b c d : ℕ, 1653 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 56, 1, 0, by norm_num⟩
private theorem exists_1654 : ∃ a b c d : ℕ, 1654 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 57, 0, 0, by norm_num⟩
private theorem exists_1655 : ∃ a b c d : ℕ, 1655 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 57, 0, 0, by norm_num⟩
private theorem exists_1656 : ∃ a b c d : ℕ, 1656 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 57, 1, 0, by norm_num⟩
private theorem exists_1657 : ∃ a b c d : ℕ, 1657 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 57, 0, 0, by norm_num⟩
private theorem exists_1658 : ∃ a b c d : ℕ, 1658 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 57, 1, 0, by norm_num⟩
private theorem exists_1659 : ∃ a b c d : ℕ, 1659 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 56, 3, 0, by norm_num⟩
private theorem exists_1660 : ∃ a b c d : ℕ, 1660 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 57, 0, 0, by norm_num⟩
private theorem exists_1661 : ∃ a b c d : ℕ, 1661 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 55, 0, 0, by norm_num⟩
private theorem exists_1662 : ∃ a b c d : ℕ, 1662 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 55, 1, 0, by norm_num⟩
private theorem exists_1663 : ∃ a b c d : ℕ, 1663 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 56, 0, 0, by norm_num⟩
private theorem exists_1664 : ∃ a b c d : ℕ, 1664 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 57, 0, 0, by norm_num⟩
private theorem exists_1665 : ∃ a b c d : ℕ, 1665 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 57, 1, 0, by norm_num⟩
private theorem exists_1666 : ∃ a b c d : ℕ, 1666 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 45, 0, 0, by norm_num⟩
private theorem exists_1667 : ∃ a b c d : ℕ, 1667 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 45, 1, 0, by norm_num⟩
private theorem exists_1668 : ∃ a b c d : ℕ, 1668 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 55, 3, 0, by norm_num⟩
private theorem exists_1669 : ∃ a b c d : ℕ, 1669 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 57, 0, 0, by norm_num⟩
private theorem exists_1670 : ∃ a b c d : ℕ, 1670 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 57, 1, 0, by norm_num⟩
private theorem exists_1671 : ∃ a b c d : ℕ, 1671 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 57, 3, 0, by norm_num⟩
private theorem exists_1672 : ∃ a b c d : ℕ, 1672 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 57, 2, 0, by norm_num⟩
private theorem exists_1673 : ∃ a b c d : ℕ, 1673 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 48, 0, 0, by norm_num⟩
private theorem exists_1674 : ∃ a b c d : ℕ, 1674 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 48, 1, 0, by norm_num⟩
private theorem exists_1675 : ∃ a b c d : ℕ, 1675 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 57, 0, 0, by norm_num⟩
private theorem exists_1676 : ∃ a b c d : ℕ, 1676 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 54, 0, 0, by norm_num⟩
private theorem exists_1677 : ∃ a b c d : ℕ, 1677 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 55, 0, 0, by norm_num⟩
private theorem exists_1678 : ∃ a b c d : ℕ, 1678 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 51, 0, 0, by norm_num⟩
private theorem exists_1679 : ∃ a b c d : ℕ, 1679 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 52, 0, 0, by norm_num⟩
private theorem exists_1680 : ∃ a b c d : ℕ, 1680 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨24, 52, 1, 0, by norm_num⟩
private theorem exists_1681 : ∃ a b c d : ℕ, 1681 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 51, 2, 0, by norm_num⟩
private theorem exists_1682 : ∃ a b c d : ℕ, 1682 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 57, 0, 0, by norm_num⟩
private theorem exists_1683 : ∃ a b c d : ℕ, 1683 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 57, 1, 0, by norm_num⟩
private theorem exists_1684 : ∃ a b c d : ℕ, 1684 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨39, 42, 0, 0, by norm_num⟩
private theorem exists_1685 : ∃ a b c d : ℕ, 1685 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 53, 0, 0, by norm_num⟩
private theorem exists_1686 : ∃ a b c d : ℕ, 1686 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 53, 1, 0, by norm_num⟩
private theorem exists_1687 : ∃ a b c d : ℕ, 1687 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨39, 42, 2, 0, by norm_num⟩
private theorem exists_1688 : ∃ a b c d : ℕ, 1688 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 56, 0, 0, by norm_num⟩
private theorem exists_1689 : ∃ a b c d : ℕ, 1689 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 56, 1, 0, by norm_num⟩
private theorem exists_1690 : ∃ a b c d : ℕ, 1690 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 57, 0, 0, by norm_num⟩
private theorem exists_1691 : ∃ a b c d : ℕ, 1691 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 49, 0, 0, by norm_num⟩
private theorem exists_1692 : ∃ a b c d : ℕ, 1692 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 49, 1, 0, by norm_num⟩
private theorem exists_1693 : ∃ a b c d : ℕ, 1693 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 57, 2, 0, by norm_num⟩
private theorem exists_1694 : ∃ a b c d : ℕ, 1694 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 55, 0, 0, by norm_num⟩
private theorem exists_1695 : ∃ a b c d : ℕ, 1695 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 55, 1, 0, by norm_num⟩
private theorem exists_1696 : ∃ a b c d : ℕ, 1696 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 54, 0, 0, by norm_num⟩
private theorem exists_1697 : ∃ a b c d : ℕ, 1697 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 54, 1, 0, by norm_num⟩
private theorem exists_1698 : ∃ a b c d : ℕ, 1698 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 49, 3, 0, by norm_num⟩
private theorem exists_1699 : ∃ a b c d : ℕ, 1699 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 57, 0, 0, by norm_num⟩
private theorem exists_1700 : ∃ a b c d : ℕ, 1700 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 57, 1, 0, by norm_num⟩
private theorem exists_1701 : ∃ a b c d : ℕ, 1701 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 55, 3, 0, by norm_num⟩
private theorem exists_1702 : ∃ a b c d : ℕ, 1702 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 56, 0, 0, by norm_num⟩
private theorem exists_1703 : ∃ a b c d : ℕ, 1703 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 56, 1, 0, by norm_num⟩
private theorem exists_1704 : ∃ a b c d : ℕ, 1704 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 52, 0, 0, by norm_num⟩
private theorem exists_1705 : ∃ a b c d : ℕ, 1705 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 51, 0, 0, by norm_num⟩
private theorem exists_1706 : ∃ a b c d : ℕ, 1706 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 51, 1, 0, by norm_num⟩
private theorem exists_1707 : ∃ a b c d : ℕ, 1707 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 52, 2, 0, by norm_num⟩
private theorem exists_1708 : ∃ a b c d : ℕ, 1708 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 53, 0, 0, by norm_num⟩
private theorem exists_1709 : ∃ a b c d : ℕ, 1709 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 57, 0, 0, by norm_num⟩
private theorem exists_1710 : ∃ a b c d : ℕ, 1710 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 57, 1, 0, by norm_num⟩
private theorem exists_1711 : ∃ a b c d : ℕ, 1711 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 50, 0, 0, by norm_num⟩
private theorem exists_1712 : ∃ a b c d : ℕ, 1712 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 58, 0, 0, by norm_num⟩
private theorem exists_1713 : ∃ a b c d : ℕ, 1713 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 58, 0, 0, by norm_num⟩
private theorem exists_1714 : ∃ a b c d : ℕ, 1714 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 58, 1, 0, by norm_num⟩
private theorem exists_1715 : ∃ a b c d : ℕ, 1715 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 58, 0, 0, by norm_num⟩
private theorem exists_1716 : ∃ a b c d : ℕ, 1716 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 58, 1, 0, by norm_num⟩
private theorem exists_1717 : ∃ a b c d : ℕ, 1717 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 56, 0, 0, by norm_num⟩
private theorem exists_1718 : ∃ a b c d : ℕ, 1718 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 58, 0, 0, by norm_num⟩
private theorem exists_1719 : ∃ a b c d : ℕ, 1719 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 58, 1, 0, by norm_num⟩
private theorem exists_1720 : ∃ a b c d : ℕ, 1720 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 57, 0, 0, by norm_num⟩
private theorem exists_1721 : ∃ a b c d : ℕ, 1721 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 57, 1, 0, by norm_num⟩
private theorem exists_1722 : ∃ a b c d : ℕ, 1722 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 58, 0, 0, by norm_num⟩
private theorem exists_1723 : ∃ a b c d : ℕ, 1723 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨41, 41, 0, 0, by norm_num⟩
private theorem exists_1724 : ∃ a b c d : ℕ, 1724 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 47, 0, 0, by norm_num⟩
private theorem exists_1725 : ∃ a b c d : ℕ, 1725 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 47, 1, 0, by norm_num⟩
private theorem exists_1726 : ∃ a b c d : ℕ, 1726 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨41, 41, 2, 0, by norm_num⟩
private theorem exists_1727 : ∃ a b c d : ℕ, 1727 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 58, 0, 0, by norm_num⟩
private theorem exists_1728 : ∃ a b c d : ℕ, 1728 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 58, 1, 0, by norm_num⟩
private theorem exists_1729 : ∃ a b c d : ℕ, 1729 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 58, 3, 0, by norm_num⟩
private theorem exists_1730 : ∃ a b c d : ℕ, 1730 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 52, 0, 0, by norm_num⟩
private theorem exists_1731 : ∃ a b c d : ℕ, 1731 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 55, 0, 0, by norm_num⟩
private theorem exists_1732 : ∃ a b c d : ℕ, 1732 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 57, 0, 0, by norm_num⟩
private theorem exists_1733 : ∃ a b c d : ℕ, 1733 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 58, 0, 0, by norm_num⟩
private theorem exists_1734 : ∃ a b c d : ℕ, 1734 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 58, 1, 0, by norm_num⟩
private theorem exists_1735 : ∃ a b c d : ℕ, 1735 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 57, 2, 0, by norm_num⟩
private theorem exists_1736 : ∃ a b c d : ℕ, 1736 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 58, 2, 0, by norm_num⟩
private theorem exists_1737 : ∃ a b c d : ℕ, 1737 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 52, 3, 0, by norm_num⟩
private theorem exists_1738 : ∃ a b c d : ℕ, 1738 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 48, 0, 0, by norm_num⟩
private theorem exists_1739 : ∃ a b c d : ℕ, 1739 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 54, 0, 0, by norm_num⟩
private theorem exists_1740 : ∃ a b c d : ℕ, 1740 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 58, 0, 0, by norm_num⟩
private theorem exists_1741 : ∃ a b c d : ℕ, 1741 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 50, 0, 0, by norm_num⟩
private theorem exists_1742 : ∃ a b c d : ℕ, 1742 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 50, 1, 0, by norm_num⟩
private theorem exists_1743 : ∃ a b c d : ℕ, 1743 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 58, 2, 0, by norm_num⟩
private theorem exists_1744 : ∃ a b c d : ℕ, 1744 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 50, 2, 0, by norm_num⟩
private theorem exists_1745 : ∃ a b c d : ℕ, 1745 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 57, 0, 0, by norm_num⟩
private theorem exists_1746 : ∃ a b c d : ℕ, 1746 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 57, 1, 0, by norm_num⟩
private theorem exists_1747 : ∃ a b c d : ℕ, 1747 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 58, 3, 0, by norm_num⟩
private theorem exists_1748 : ∃ a b c d : ℕ, 1748 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 58, 0, 0, by norm_num⟩
private theorem exists_1749 : ∃ a b c d : ℕ, 1749 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 58, 1, 0, by norm_num⟩
private theorem exists_1750 : ∃ a b c d : ℕ, 1750 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 56, 0, 0, by norm_num⟩
private theorem exists_1751 : ∃ a b c d : ℕ, 1751 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 55, 0, 0, by norm_num⟩
private theorem exists_1752 : ∃ a b c d : ℕ, 1752 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 55, 1, 0, by norm_num⟩
private theorem exists_1753 : ∃ a b c d : ℕ, 1753 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 56, 2, 0, by norm_num⟩
private theorem exists_1754 : ∃ a b c d : ℕ, 1754 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 49, 0, 0, by norm_num⟩
private theorem exists_1755 : ∃ a b c d : ℕ, 1755 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 49, 1, 0, by norm_num⟩
private theorem exists_1756 : ∃ a b c d : ℕ, 1756 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨30, 50, 4, 0, by norm_num⟩
private theorem exists_1757 : ∃ a b c d : ℕ, 1757 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 58, 0, 0, by norm_num⟩
private theorem exists_1758 : ∃ a b c d : ℕ, 1758 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 58, 1, 0, by norm_num⟩
private theorem exists_1759 : ∃ a b c d : ℕ, 1759 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 57, 0, 0, by norm_num⟩
private theorem exists_1760 : ∃ a b c d : ℕ, 1760 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 57, 1, 0, by norm_num⟩
private theorem exists_1761 : ∃ a b c d : ℕ, 1761 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 49, 3, 0, by norm_num⟩
private theorem exists_1762 : ∃ a b c d : ℕ, 1762 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 54, 0, 0, by norm_num⟩
private theorem exists_1763 : ∃ a b c d : ℕ, 1763 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 54, 1, 0, by norm_num⟩
private theorem exists_1764 : ∃ a b c d : ℕ, 1764 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 58, 3, 0, by norm_num⟩
private theorem exists_1765 : ∃ a b c d : ℕ, 1765 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨41, 42, 0, 0, by norm_num⟩
private theorem exists_1766 : ∃ a b c d : ℕ, 1766 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨41, 42, 1, 0, by norm_num⟩
private theorem exists_1767 : ∃ a b c d : ℕ, 1767 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 58, 0, 0, by norm_num⟩
private theorem exists_1768 : ∃ a b c d : ℕ, 1768 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 56, 0, 0, by norm_num⟩
private theorem exists_1769 : ∃ a b c d : ℕ, 1769 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 56, 1, 0, by norm_num⟩
private theorem exists_1770 : ∃ a b c d : ℕ, 1770 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 58, 2, 0, by norm_num⟩

private theorem block_1621_1645 (n : ℕ) (hlo : 1621 ≤ n) (hhi : n ≤ 1645) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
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
private theorem block_1646_1670 (n : ℕ) (hlo : 1646 ≤ n) (hhi : n ≤ 1670) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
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
private theorem block_1671_1695 (n : ℕ) (hlo : 1671 ≤ n) (hhi : n ≤ 1695) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1671
  · exact exists_1672
  · exact exists_1673
  · exact exists_1674
  · exact exists_1675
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
private theorem block_1696_1720 (n : ℕ) (hlo : 1696 ≤ n) (hhi : n ≤ 1720) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1696
  · exact exists_1697
  · exact exists_1698
  · exact exists_1699
  · exact exists_1700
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
private theorem block_1721_1745 (n : ℕ) (hlo : 1721 ≤ n) (hhi : n ≤ 1745) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1721
  · exact exists_1722
  · exact exists_1723
  · exact exists_1724
  · exact exists_1725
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
private theorem block_1746_1770 (n : ℕ) (hlo : 1746 ≤ n) (hhi : n ≤ 1770) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1746
  · exact exists_1747
  · exact exists_1748
  · exact exists_1749
  · exact exists_1750
  · exact exists_1751
  · exact exists_1752
  · exact exists_1753
  · exact exists_1754
  · exact exists_1755
  · exact exists_1756
  · exact exists_1757
  · exact exists_1758
  · exact exists_1759
  · exact exists_1760
  · exact exists_1761
  · exact exists_1762
  · exact exists_1763
  · exact exists_1764
  · exact exists_1765
  · exact exists_1766
  · exact exists_1767
  · exact exists_1768
  · exact exists_1769
  · exact exists_1770

private theorem of_range (n : ℕ) (hlo : 1621 ≤ n) (hN : n ≤ 1770) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  rcases Nat.lt_or_ge n 1646 with h1646 | h1646
  · exact block_1621_1645 n hlo (Nat.lt_succ_iff.mp h1646)
  rcases Nat.lt_or_ge n 1671 with h1671 | h1671
  · exact block_1646_1670 n h1646 (Nat.lt_succ_iff.mp h1671)
  rcases Nat.lt_or_ge n 1696 with h1696 | h1696
  · exact block_1671_1695 n h1671 (Nat.lt_succ_iff.mp h1696)
  rcases Nat.lt_or_ge n 1721 with h1721 | h1721
  · exact block_1696_1720 n h1696 (Nat.lt_succ_iff.mp h1721)
  rcases Nat.lt_or_ge n 1746 with h1746 | h1746
  · exact block_1721_1745 n h1721 (Nat.lt_succ_iff.mp h1746)
  exact block_1746_1770 n h1746 hN

def H1 : Prop := ∀ n : ℕ, 1620 < n → n ≤ 1770 → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

def H2 : Prop := ∀ n : ℕ, 1770 < n → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1621 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1770
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
