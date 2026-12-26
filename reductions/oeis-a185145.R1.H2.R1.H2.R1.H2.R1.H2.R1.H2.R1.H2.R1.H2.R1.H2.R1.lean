import OMAReductions.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a185145.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1786 (cases in [1637, 1786]). -/

namespace OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1637 (h1n : 1 ≤ 1637) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1637 * s - 1).Prime ∧ (1637 * s + 1).Prime := by
  exact ⟨1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1638 (h1n : 1 ≤ 1638) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1638 * s - 1).Prime ∧ (1638 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1639 (h1n : 1 ≤ 1639) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1639 * s - 1).Prime ∧ (1639 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1640 (h1n : 1 ≤ 1640) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1640 * s - 1).Prime ∧ (1640 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1641 (h1n : 1 ≤ 1641) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1641 * s - 1).Prime ∧ (1641 * s + 1).Prime := by
  exact ⟨1320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1642 (h1n : 1 ≤ 1642) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1642 * s - 1).Prime ∧ (1642 * s + 1).Prime := by
  exact ⟨1320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1643 (h1n : 1 ≤ 1643) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1643 * s - 1).Prime ∧ (1643 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1644 (h1n : 1 ≤ 1644) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1644 * s - 1).Prime ∧ (1644 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1645 (h1n : 1 ≤ 1645) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1645 * s - 1).Prime ∧ (1645 * s + 1).Prime := by
  exact ⟨282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1646 (h1n : 1 ≤ 1646) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1646 * s - 1).Prime ∧ (1646 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1647 (h1n : 1 ≤ 1647) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1647 * s - 1).Prime ∧ (1647 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1648 (h1n : 1 ≤ 1648) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1648 * s - 1).Prime ∧ (1648 * s + 1).Prime := by
  exact ⟨570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1649 (h1n : 1 ≤ 1649) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1649 * s - 1).Prime ∧ (1649 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1650 (h1n : 1 ≤ 1650) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1650 * s - 1).Prime ∧ (1650 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1651 (h1n : 1 ≤ 1651) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1651 * s - 1).Prime ∧ (1651 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1652 (h1n : 1 ≤ 1652) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1652 * s - 1).Prime ∧ (1652 * s + 1).Prime := by
  exact ⟨1620, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1653 (h1n : 1 ≤ 1653) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1653 * s - 1).Prime ∧ (1653 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1654 (h1n : 1 ≤ 1654) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1654 * s - 1).Prime ∧ (1654 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1655 (h1n : 1 ≤ 1655) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1655 * s - 1).Prime ∧ (1655 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1656 (h1n : 1 ≤ 1656) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1656 * s - 1).Prime ∧ (1656 * s + 1).Prime := by
  exact ⟨1320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1657 (h1n : 1 ≤ 1657) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1657 * s - 1).Prime ∧ (1657 * s + 1).Prime := by
  exact ⟨2970, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1658 (h1n : 1 ≤ 1658) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1658 * s - 1).Prime ∧ (1658 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1659 (h1n : 1 ≤ 1659) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1659 * s - 1).Prime ∧ (1659 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1660 (h1n : 1 ≤ 1660) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1660 * s - 1).Prime ∧ (1660 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1661 (h1n : 1 ≤ 1661) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1661 * s - 1).Prime ∧ (1661 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1662 (h1n : 1 ≤ 1662) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1662 * s - 1).Prime ∧ (1662 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1663 (h1n : 1 ≤ 1663) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1663 * s - 1).Prime ∧ (1663 * s + 1).Prime := by
  exact ⟨6360, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1664 (h1n : 1 ≤ 1664) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1664 * s - 1).Prime ∧ (1664 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1665 (h1n : 1 ≤ 1665) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1665 * s - 1).Prime ∧ (1665 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1666 (h1n : 1 ≤ 1666) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1666 * s - 1).Prime ∧ (1666 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1667 (h1n : 1 ≤ 1667) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1667 * s - 1).Prime ∧ (1667 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1668 (h1n : 1 ≤ 1668) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1668 * s - 1).Prime ∧ (1668 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1669 (h1n : 1 ≤ 1669) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1669 * s - 1).Prime ∧ (1669 * s + 1).Prime := by
  exact ⟨1092, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1670 (h1n : 1 ≤ 1670) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1670 * s - 1).Prime ∧ (1670 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1671 (h1n : 1 ≤ 1671) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1671 * s - 1).Prime ∧ (1671 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1672 (h1n : 1 ≤ 1672) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1672 * s - 1).Prime ∧ (1672 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1673 (h1n : 1 ≤ 1673) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1673 * s - 1).Prime ∧ (1673 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1674 (h1n : 1 ≤ 1674) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1674 * s - 1).Prime ∧ (1674 * s + 1).Prime := by
  exact ⟨432, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1675 (h1n : 1 ≤ 1675) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1675 * s - 1).Prime ∧ (1675 * s + 1).Prime := by
  exact ⟨1230, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1676 (h1n : 1 ≤ 1676) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1676 * s - 1).Prime ∧ (1676 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1677 (h1n : 1 ≤ 1677) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1677 * s - 1).Prime ∧ (1677 * s + 1).Prime := by
  exact ⟨3360, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1678 (h1n : 1 ≤ 1678) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1678 * s - 1).Prime ∧ (1678 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1679 (h1n : 1 ≤ 1679) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1679 * s - 1).Prime ∧ (1679 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1680 (h1n : 1 ≤ 1680) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1680 * s - 1).Prime ∧ (1680 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1681 (h1n : 1 ≤ 1681) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1681 * s - 1).Prime ∧ (1681 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1682 (h1n : 1 ≤ 1682) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1682 * s - 1).Prime ∧ (1682 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1683 (h1n : 1 ≤ 1683) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1683 * s - 1).Prime ∧ (1683 * s + 1).Prime := by
  exact ⟨4050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1684 (h1n : 1 ≤ 1684) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1684 * s - 1).Prime ∧ (1684 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1685 (h1n : 1 ≤ 1685) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1685 * s - 1).Prime ∧ (1685 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1686 (h1n : 1 ≤ 1686) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1686 * s - 1).Prime ∧ (1686 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1687 (h1n : 1 ≤ 1687) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1687 * s - 1).Prime ∧ (1687 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1688 (h1n : 1 ≤ 1688) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1688 * s - 1).Prime ∧ (1688 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1689 (h1n : 1 ≤ 1689) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1689 * s - 1).Prime ∧ (1689 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1690 (h1n : 1 ≤ 1690) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1690 * s - 1).Prime ∧ (1690 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1691 (h1n : 1 ≤ 1691) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1691 * s - 1).Prime ∧ (1691 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1692 (h1n : 1 ≤ 1692) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1692 * s - 1).Prime ∧ (1692 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1693 (h1n : 1 ≤ 1693) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1693 * s - 1).Prime ∧ (1693 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1694 (h1n : 1 ≤ 1694) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1694 * s - 1).Prime ∧ (1694 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1695 (h1n : 1 ≤ 1695) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1695 * s - 1).Prime ∧ (1695 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1696 (h1n : 1 ≤ 1696) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1696 * s - 1).Prime ∧ (1696 * s + 1).Prime := by
  exact ⟨198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1697 (h1n : 1 ≤ 1697) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1697 * s - 1).Prime ∧ (1697 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1698 (h1n : 1 ≤ 1698) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1698 * s - 1).Prime ∧ (1698 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1699 (h1n : 1 ≤ 1699) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1699 * s - 1).Prime ∧ (1699 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1700 (h1n : 1 ≤ 1700) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1700 * s - 1).Prime ∧ (1700 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1701 (h1n : 1 ≤ 1701) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1701 * s - 1).Prime ∧ (1701 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1702 (h1n : 1 ≤ 1702) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1702 * s - 1).Prime ∧ (1702 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1703 (h1n : 1 ≤ 1703) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1703 * s - 1).Prime ∧ (1703 * s + 1).Prime := by
  exact ⟨1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1704 (h1n : 1 ≤ 1704) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1704 * s - 1).Prime ∧ (1704 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1705 (h1n : 1 ≤ 1705) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1705 * s - 1).Prime ∧ (1705 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1706 (h1n : 1 ≤ 1706) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1706 * s - 1).Prime ∧ (1706 * s + 1).Prime := by
  exact ⟨882, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1707 (h1n : 1 ≤ 1707) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1707 * s - 1).Prime ∧ (1707 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1708 (h1n : 1 ≤ 1708) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1708 * s - 1).Prime ∧ (1708 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1709 (h1n : 1 ≤ 1709) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1709 * s - 1).Prime ∧ (1709 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1710 (h1n : 1 ≤ 1710) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1710 * s - 1).Prime ∧ (1710 * s + 1).Prime := by
  exact ⟨198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1711 (h1n : 1 ≤ 1711) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1711 * s - 1).Prime ∧ (1711 * s + 1).Prime := by
  exact ⟨192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1712 (h1n : 1 ≤ 1712) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1712 * s - 1).Prime ∧ (1712 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1713 (h1n : 1 ≤ 1713) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1713 * s - 1).Prime ∧ (1713 * s + 1).Prime := by
  exact ⟨660, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1714 (h1n : 1 ≤ 1714) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1714 * s - 1).Prime ∧ (1714 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1715 (h1n : 1 ≤ 1715) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1715 * s - 1).Prime ∧ (1715 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1716 (h1n : 1 ≤ 1716) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1716 * s - 1).Prime ∧ (1716 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1717 (h1n : 1 ≤ 1717) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1717 * s - 1).Prime ∧ (1717 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1718 (h1n : 1 ≤ 1718) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1718 * s - 1).Prime ∧ (1718 * s + 1).Prime := by
  exact ⟨11700, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1719 (h1n : 1 ≤ 1719) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1719 * s - 1).Prime ∧ (1719 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1720 (h1n : 1 ≤ 1720) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1720 * s - 1).Prime ∧ (1720 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1721 (h1n : 1 ≤ 1721) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1721 * s - 1).Prime ∧ (1721 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1722 (h1n : 1 ≤ 1722) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1722 * s - 1).Prime ∧ (1722 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1723 (h1n : 1 ≤ 1723) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1723 * s - 1).Prime ∧ (1723 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1724 (h1n : 1 ≤ 1724) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1724 * s - 1).Prime ∧ (1724 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1725 (h1n : 1 ≤ 1725) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1725 * s - 1).Prime ∧ (1725 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1726 (h1n : 1 ≤ 1726) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1726 * s - 1).Prime ∧ (1726 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1727 (h1n : 1 ≤ 1727) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1727 * s - 1).Prime ∧ (1727 * s + 1).Prime := by
  exact ⟨8010, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1728 (h1n : 1 ≤ 1728) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1728 * s - 1).Prime ∧ (1728 * s + 1).Prime := by
  exact ⟨1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1729 (h1n : 1 ≤ 1729) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1729 * s - 1).Prime ∧ (1729 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1730 (h1n : 1 ≤ 1730) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1730 * s - 1).Prime ∧ (1730 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1731 (h1n : 1 ≤ 1731) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1731 * s - 1).Prime ∧ (1731 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1732 (h1n : 1 ≤ 1732) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1732 * s - 1).Prime ∧ (1732 * s + 1).Prime := by
  exact ⟨6300, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1733 (h1n : 1 ≤ 1733) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1733 * s - 1).Prime ∧ (1733 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1734 (h1n : 1 ≤ 1734) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1734 * s - 1).Prime ∧ (1734 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1735 (h1n : 1 ≤ 1735) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1735 * s - 1).Prime ∧ (1735 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1736 (h1n : 1 ≤ 1736) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1736 * s - 1).Prime ∧ (1736 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1737 (h1n : 1 ≤ 1737) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1737 * s - 1).Prime ∧ (1737 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1738 (h1n : 1 ≤ 1738) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1738 * s - 1).Prime ∧ (1738 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1739 (h1n : 1 ≤ 1739) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1739 * s - 1).Prime ∧ (1739 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1740 (h1n : 1 ≤ 1740) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1740 * s - 1).Prime ∧ (1740 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1741 (h1n : 1 ≤ 1741) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1741 * s - 1).Prime ∧ (1741 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1742 (h1n : 1 ≤ 1742) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1742 * s - 1).Prime ∧ (1742 * s + 1).Prime := by
  exact ⟨2550, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1743 (h1n : 1 ≤ 1743) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1743 * s - 1).Prime ∧ (1743 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1744 (h1n : 1 ≤ 1744) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1744 * s - 1).Prime ∧ (1744 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1745 (h1n : 1 ≤ 1745) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1745 * s - 1).Prime ∧ (1745 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1746 (h1n : 1 ≤ 1746) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1746 * s - 1).Prime ∧ (1746 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1747 (h1n : 1 ≤ 1747) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1747 * s - 1).Prime ∧ (1747 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1748 (h1n : 1 ≤ 1748) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1748 * s - 1).Prime ∧ (1748 * s + 1).Prime := by
  exact ⟨1020, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1749 (h1n : 1 ≤ 1749) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1749 * s - 1).Prime ∧ (1749 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1750 (h1n : 1 ≤ 1750) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1750 * s - 1).Prime ∧ (1750 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1751 (h1n : 1 ≤ 1751) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1751 * s - 1).Prime ∧ (1751 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 (h1n : 1 ≤ 1752) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1752 * s - 1).Prime ∧ (1752 * s + 1).Prime := by
  exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 (h1n : 1 ≤ 1753) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1753 * s - 1).Prime ∧ (1753 * s + 1).Prime := by
  exact ⟨1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 (h1n : 1 ≤ 1754) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1754 * s - 1).Prime ∧ (1754 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 (h1n : 1 ≤ 1755) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1755 * s - 1).Prime ∧ (1755 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 (h1n : 1 ≤ 1756) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1756 * s - 1).Prime ∧ (1756 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 (h1n : 1 ≤ 1757) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1757 * s - 1).Prime ∧ (1757 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 (h1n : 1 ≤ 1758) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1758 * s - 1).Prime ∧ (1758 * s + 1).Prime := by
  exact ⟨2340, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 (h1n : 1 ≤ 1759) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1759 * s - 1).Prime ∧ (1759 * s + 1).Prime := by
  exact ⟨1020, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 (h1n : 1 ≤ 1760) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1760 * s - 1).Prime ∧ (1760 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 (h1n : 1 ≤ 1761) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1761 * s - 1).Prime ∧ (1761 * s + 1).Prime := by
  exact ⟨1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 (h1n : 1 ≤ 1762) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1762 * s - 1).Prime ∧ (1762 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 (h1n : 1 ≤ 1763) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1763 * s - 1).Prime ∧ (1763 * s + 1).Prime := by
  exact ⟨1290, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 (h1n : 1 ≤ 1764) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1764 * s - 1).Prime ∧ (1764 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 (h1n : 1 ≤ 1765) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1765 * s - 1).Prime ∧ (1765 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 (h1n : 1 ≤ 1766) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1766 * s - 1).Prime ∧ (1766 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 (h1n : 1 ≤ 1767) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1767 * s - 1).Prime ∧ (1767 * s + 1).Prime := by
  exact ⟨2730, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 (h1n : 1 ≤ 1768) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1768 * s - 1).Prime ∧ (1768 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 (h1n : 1 ≤ 1769) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1769 * s - 1).Prime ∧ (1769 * s + 1).Prime := by
  exact ⟨282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 (h1n : 1 ≤ 1770) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1770 * s - 1).Prime ∧ (1770 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1771 (h1n : 1 ≤ 1771) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1771 * s - 1).Prime ∧ (1771 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 (h1n : 1 ≤ 1772) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1772 * s - 1).Prime ∧ (1772 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1773 (h1n : 1 ≤ 1773) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1773 * s - 1).Prime ∧ (1773 * s + 1).Prime := by
  exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 (h1n : 1 ≤ 1774) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1774 * s - 1).Prime ∧ (1774 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1775 (h1n : 1 ≤ 1775) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1775 * s - 1).Prime ∧ (1775 * s + 1).Prime := by
  exact ⟨1278, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 (h1n : 1 ≤ 1776) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1776 * s - 1).Prime ∧ (1776 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1777 (h1n : 1 ≤ 1777) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1777 * s - 1).Prime ∧ (1777 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 (h1n : 1 ≤ 1778) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1778 * s - 1).Prime ∧ (1778 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1779 (h1n : 1 ≤ 1779) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1779 * s - 1).Prime ∧ (1779 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 (h1n : 1 ≤ 1780) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1780 * s - 1).Prime ∧ (1780 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1781 (h1n : 1 ≤ 1781) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1781 * s - 1).Prime ∧ (1781 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 (h1n : 1 ≤ 1782) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1782 * s - 1).Prime ∧ (1782 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1783 (h1n : 1 ≤ 1783) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1783 * s - 1).Prime ∧ (1783 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 (h1n : 1 ≤ 1784) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1784 * s - 1).Prime ∧ (1784 * s + 1).Prime := by
  exact ⟨312, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1785 (h1n : 1 ≤ 1785) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1785 * s - 1).Prime ∧ (1785 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 (h1n : 1 ≤ 1786) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1786 * s - 1).Prime ∧ (1786 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1637_1661 (n : ℕ) (hlo : 1637 ≤ n) (hhi : n ≤ 1661) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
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
private theorem block_1662_1686 (n : ℕ) (hlo : 1662 ≤ n) (hhi : n ≤ 1686) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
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
private theorem block_1687_1711 (n : ℕ) (hlo : 1687 ≤ n) (hhi : n ≤ 1711) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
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
private theorem block_1712_1736 (n : ℕ) (hlo : 1712 ≤ n) (hhi : n ≤ 1736) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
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
private theorem block_1737_1761 (n : ℕ) (hlo : 1737 ≤ n) (hhi : n ≤ 1761) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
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
  · exact exists_1751 h0
  · exact exists_1752 h0
  · exact exists_1753 h0
  · exact exists_1754 h0
  · exact exists_1755 h0
  · exact exists_1756 h0
  · exact exists_1757 h0
  · exact exists_1758 h0
  · exact exists_1759 h0
  · exact exists_1760 h0
  · exact exists_1761 h0
private theorem block_1762_1786 (n : ℕ) (hlo : 1762 ≤ n) (hhi : n ≤ 1786) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_1762 h0
  · exact exists_1763 h0
  · exact exists_1764 h0
  · exact exists_1765 h0
  · exact exists_1766 h0
  · exact exists_1767 h0
  · exact exists_1768 h0
  · exact exists_1769 h0
  · exact exists_1770 h0
  · exact exists_1771 h0
  · exact exists_1772 h0
  · exact exists_1773 h0
  · exact exists_1774 h0
  · exact exists_1775 h0
  · exact exists_1776 h0
  · exact exists_1777 h0
  · exact exists_1778 h0
  · exact exists_1779 h0
  · exact exists_1780 h0
  · exact exists_1781 h0
  · exact exists_1782 h0
  · exact exists_1783 h0
  · exact exists_1784 h0
  · exact exists_1785 h0
  · exact exists_1786 h0

private theorem of_range (n : ℕ) (hlo : 1637 ≤ n) (hN : n ≤ 1786) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  rcases Nat.lt_or_ge n 1662 with h1662 | h1662
  · exact block_1637_1661 n hlo (Nat.lt_succ_iff.mp h1662) h0
  rcases Nat.lt_or_ge n 1687 with h1687 | h1687
  · exact block_1662_1686 n h1662 (Nat.lt_succ_iff.mp h1687) h0
  rcases Nat.lt_or_ge n 1712 with h1712 | h1712
  · exact block_1687_1711 n h1687 (Nat.lt_succ_iff.mp h1712) h0
  rcases Nat.lt_or_ge n 1737 with h1737 | h1737
  · exact block_1712_1736 n h1712 (Nat.lt_succ_iff.mp h1737) h0
  rcases Nat.lt_or_ge n 1762 with h1762 | h1762
  · exact block_1737_1761 n h1737 (Nat.lt_succ_iff.mp h1762) h0
  exact block_1762_1786 n h1762 hN h0

def H1 : Prop := ∀ n : ℕ, 1636 < n → n ≤ 1786 → 1 ≤ n → ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

def H2 : Prop := ∀ n : ℕ, 1786 < n → 1 ≤ n → ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1637 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1786
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
