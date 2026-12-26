import OMAReductions.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a262956.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1820 (cases in [1671, 1820]). -/

namespace OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1671 : ∃ x w y : ℕ, 0 < y ∧ (1671 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1671 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 40, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1672 : ∃ x w y : ℕ, 0 < y ∧ (1672 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1672 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 15, 53, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1673 : ∃ x w y : ℕ, 0 < y ∧ (1673 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1673 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 39, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1674 : ∃ x w y : ℕ, 0 < y ∧ (1674 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1674 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1675 : ∃ x w y : ℕ, 0 < y ∧ (1675 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1675 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1676 : ∃ x w y : ℕ, 0 < y ∧ (1676 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1676 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1677 : ∃ x w y : ℕ, 0 < y ∧ (1677 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1677 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 9, 56, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1678 : ∃ x w y : ℕ, 0 < y ∧ (1678 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1678 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1679 : ∃ x w y : ℕ, 0 < y ∧ (1679 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1679 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 40, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1680 : ∃ x w y : ℕ, 0 < y ∧ (1680 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1680 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1681 : ∃ x w y : ℕ, 0 < y ∧ (1681 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1681 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 14, 54, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1682 : ∃ x w y : ℕ, 0 < y ∧ (1682 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1682 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1683 : ∃ x w y : ℕ, 0 < y ∧ (1683 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1683 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 41, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1684 : ∃ x w y : ℕ, 0 < y ∧ (1684 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1684 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1685 : ∃ x w y : ℕ, 0 < y ∧ (1685 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1685 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 41, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1686 : ∃ x w y : ℕ, 0 < y ∧ (1686 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1686 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 3, 56, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1687 : ∃ x w y : ℕ, 0 < y ∧ (1687 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1687 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1688 : ∃ x w y : ℕ, 0 < y ∧ (1688 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1688 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 41, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1689 : ∃ x w y : ℕ, 0 < y ∧ (1689 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1689 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 6, 57, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1690 : ∃ x w y : ℕ, 0 < y ∧ (1690 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1690 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1691 : ∃ x w y : ℕ, 0 < y ∧ (1691 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1691 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1692 : ∃ x w y : ℕ, 0 < y ∧ (1692 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1692 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1693 : ∃ x w y : ℕ, 0 < y ∧ (1693 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1693 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1694 : ∃ x w y : ℕ, 0 < y ∧ (1694 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1694 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1695 : ∃ x w y : ℕ, 0 < y ∧ (1695 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1695 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1696 : ∃ x w y : ℕ, 0 < y ∧ (1696 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1696 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1697 : ∃ x w y : ℕ, 0 < y ∧ (1697 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1697 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1698 : ∃ x w y : ℕ, 0 < y ∧ (1698 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1698 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 22, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1699 : ∃ x w y : ℕ, 0 < y ∧ (1699 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1699 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨6, 20, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1700 : ∃ x w y : ℕ, 0 < y ∧ (1700 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1700 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 41, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1701 : ∃ x w y : ℕ, 0 < y ∧ (1701 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1701 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 38, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1702 : ∃ x w y : ℕ, 0 < y ∧ (1702 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1702 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1703 : ∃ x w y : ℕ, 0 < y ∧ (1703 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1703 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 41, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1704 : ∃ x w y : ℕ, 0 < y ∧ (1704 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1704 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 24, 47, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1705 : ∃ x w y : ℕ, 0 < y ∧ (1705 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1705 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1706 : ∃ x w y : ℕ, 0 < y ∧ (1706 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1706 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 25, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1707 : ∃ x w y : ℕ, 0 < y ∧ (1707 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1707 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 25, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1708 : ∃ x w y : ℕ, 0 < y ∧ (1708 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1708 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 39, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1709 : ∃ x w y : ℕ, 0 < y ∧ (1709 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1709 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1710 : ∃ x w y : ℕ, 0 < y ∧ (1710 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1710 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 15, 54, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1711 : ∃ x w y : ℕ, 0 < y ∧ (1711 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1711 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1712 : ∃ x w y : ℕ, 0 < y ∧ (1712 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1712 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 1, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1713 : ∃ x w y : ℕ, 0 < y ∧ (1713 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1713 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 1, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1714 : ∃ x w y : ℕ, 0 < y ∧ (1714 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1714 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 2, 58, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1715 : ∃ x w y : ℕ, 0 < y ∧ (1715 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1715 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 2, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1716 : ∃ x w y : ℕ, 0 < y ∧ (1716 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1716 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 21, 50, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1717 : ∃ x w y : ℕ, 0 < y ∧ (1717 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1717 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1718 : ∃ x w y : ℕ, 0 < y ∧ (1718 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1718 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 41, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1719 : ∃ x w y : ℕ, 0 < y ∧ (1719 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1719 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 35, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1720 : ∃ x w y : ℕ, 0 < y ∧ (1720 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1720 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1721 : ∃ x w y : ℕ, 0 < y ∧ (1721 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1721 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1722 : ∃ x w y : ℕ, 0 < y ∧ (1722 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1722 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 35, 31, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1723 : ∃ x w y : ℕ, 0 < y ∧ (1723 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1723 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 36, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1724 : ∃ x w y : ℕ, 0 < y ∧ (1724 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1724 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 33, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1725 : ∃ x w y : ℕ, 0 < y ∧ (1725 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1725 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 41, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1726 : ∃ x w y : ℕ, 0 < y ∧ (1726 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1726 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1727 : ∃ x w y : ℕ, 0 < y ∧ (1727 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1727 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 32, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1728 : ∃ x w y : ℕ, 0 < y ∧ (1728 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1728 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 32, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1729 : ∃ x w y : ℕ, 0 < y ∧ (1729 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1729 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 33, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1730 : ∃ x w y : ℕ, 0 < y ∧ (1730 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1730 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 28, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1731 : ∃ x w y : ℕ, 0 < y ∧ (1731 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1731 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1732 : ∃ x w y : ℕ, 0 < y ∧ (1732 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1732 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1733 : ∃ x w y : ℕ, 0 < y ∧ (1733 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1733 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 41, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1734 : ∃ x w y : ℕ, 0 < y ∧ (1734 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1734 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 9, 57, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1735 : ∃ x w y : ℕ, 0 < y ∧ (1735 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1735 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 9, 57, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1736 : ∃ x w y : ℕ, 0 < y ∧ (1736 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1736 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1737 : ∃ x w y : ℕ, 0 < y ∧ (1737 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1737 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 41, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1738 : ∃ x w y : ℕ, 0 < y ∧ (1738 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1738 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 39, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1739 : ∃ x w y : ℕ, 0 < y ∧ (1739 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1739 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 19, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1740 : ∃ x w y : ℕ, 0 < y ∧ (1740 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1740 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 12, 56, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1741 : ∃ x w y : ℕ, 0 < y ∧ (1741 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1741 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1742 : ∃ x w y : ℕ, 0 < y ∧ (1742 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1742 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 39, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1743 : ∃ x w y : ℕ, 0 < y ∧ (1743 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1743 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 32, 37, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1744 : ∃ x w y : ℕ, 0 < y ∧ (1744 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1744 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1745 : ∃ x w y : ℕ, 0 < y ∧ (1745 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1745 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 38, 24, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1746 : ∃ x w y : ℕ, 0 < y ∧ (1746 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1746 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 28, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1747 : ∃ x w y : ℕ, 0 < y ∧ (1747 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1747 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1748 : ∃ x w y : ℕ, 0 < y ∧ (1748 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1748 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 41, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1749 : ∃ x w y : ℕ, 0 < y ∧ (1749 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1749 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 23, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1750 : ∃ x w y : ℕ, 0 < y ∧ (1750 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1750 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 9, 57, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1751 : ∃ x w y : ℕ, 0 < y ∧ (1751 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1751 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 34, 34, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1752 : ∃ x w y : ℕ, 0 < y ∧ (1752 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1752 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 21, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1753 : ∃ x w y : ℕ, 0 < y ∧ (1753 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1753 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 17, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1754 : ∃ x w y : ℕ, 0 < y ∧ (1754 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1754 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 23, 49, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1755 : ∃ x w y : ℕ, 0 < y ∧ (1755 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1755 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 33, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1756 : ∃ x w y : ℕ, 0 < y ∧ (1756 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1756 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 33, 36, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1757 : ∃ x w y : ℕ, 0 < y ∧ (1757 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1757 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 26, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1758 : ∃ x w y : ℕ, 0 < y ∧ (1758 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1758 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 26, 46, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1759 : ∃ x w y : ℕ, 0 < y ∧ (1759 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1759 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 12, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1760 : ∃ x w y : ℕ, 0 < y ∧ (1760 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1760 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 7, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1761 : ∃ x w y : ℕ, 0 < y ∧ (1761 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1761 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 36, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1762 : ∃ x w y : ℕ, 0 < y ∧ (1762 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1762 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 36, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1763 : ∃ x w y : ℕ, 0 < y ∧ (1763 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1763 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 41, 11, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1764 : ∃ x w y : ℕ, 0 < y ∧ (1764 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1764 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 27, 45, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1765 : ∃ x w y : ℕ, 0 < y ∧ (1765 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1765 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1766 : ∃ x w y : ℕ, 0 < y ∧ (1766 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1766 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 42, 1, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1767 : ∃ x w y : ℕ, 0 < y ∧ (1767 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1767 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1768 : ∃ x w y : ℕ, 0 < y ∧ (1768 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1768 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 42, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1769 : ∃ x w y : ℕ, 0 < y ∧ (1769 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1769 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 25, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1770 : ∃ x w y : ℕ, 0 < y ∧ (1770 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1770 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 3, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1771 : ∃ x w y : ℕ, 0 < y ∧ (1771 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1771 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 18, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1772 : ∃ x w y : ℕ, 0 < y ∧ (1772 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1772 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1773 : ∃ x w y : ℕ, 0 < y ∧ (1773 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1773 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 41, 13, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1774 : ∃ x w y : ℕ, 0 < y ∧ (1774 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1774 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 4, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1775 : ∃ x w y : ℕ, 0 < y ∧ (1775 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1775 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1776 : ∃ x w y : ℕ, 0 < y ∧ (1776 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1776 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 28, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1777 : ∃ x w y : ℕ, 0 < y ∧ (1777 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1777 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 36, 30, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1778 : ∃ x w y : ℕ, 0 < y ∧ (1778 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1778 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 20, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1779 : ∃ x w y : ℕ, 0 < y ∧ (1779 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1779 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1780 : ∃ x w y : ℕ, 0 < y ∧ (1780 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1780 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 42, 5, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1781 : ∃ x w y : ℕ, 0 < y ∧ (1781 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1781 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 31, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1782 : ∃ x w y : ℕ, 0 < y ∧ (1782 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1782 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 31, 40, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1783 : ∃ x w y : ℕ, 0 < y ∧ (1783 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1783 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 42, 2, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1784 : ∃ x w y : ℕ, 0 < y ∧ (1784 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1784 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨4, 25, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1785 : ∃ x w y : ℕ, 0 < y ∧ (1785 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1785 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 6, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1786 : ∃ x w y : ℕ, 0 < y ∧ (1786 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1786 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 14, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1787 : ∃ x w y : ℕ, 0 < y ∧ (1787 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1787 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 29, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1788 : ∃ x w y : ℕ, 0 < y ∧ (1788 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1788 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 29, 43, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1789 : ∃ x w y : ℕ, 0 < y ∧ (1789 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1789 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨5, 27, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1790 : ∃ x w y : ℕ, 0 < y ∧ (1790 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1790 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1791 : ∃ x w y : ℕ, 0 < y ∧ (1791 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1791 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 40, 19, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1792 : ∃ x w y : ℕ, 0 < y ∧ (1792 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1792 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1793 : ∃ x w y : ℕ, 0 < y ∧ (1793 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1793 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 42, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1794 : ∃ x w y : ℕ, 0 < y ∧ (1794 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1794 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 20, 52, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1795 : ∃ x w y : ℕ, 0 < y ∧ (1795 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1795 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 38, 26, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1796 : ∃ x w y : ℕ, 0 < y ∧ (1796 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1796 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 16, 55, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1797 : ∃ x w y : ℕ, 0 < y ∧ (1797 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1797 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 39, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1798 : ∃ x w y : ℕ, 0 < y ∧ (1798 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1798 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 39, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1799 : ∃ x w y : ℕ, 0 < y ∧ (1799 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1799 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 8, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1800 : ∃ x w y : ℕ, 0 < y ∧ (1800 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1800 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1801 : ∃ x w y : ℕ, 0 < y ∧ (1801 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1801 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1802 : ∃ x w y : ℕ, 0 < y ∧ (1802 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1802 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 41, 15, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1803 : ∃ x w y : ℕ, 0 < y ∧ (1803 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1803 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 30, 42, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1804 : ∃ x w y : ℕ, 0 < y ∧ (1804 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1804 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 37, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1805 : ∃ x w y : ℕ, 0 < y ∧ (1805 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1805 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 37, 29, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1806 : ∃ x w y : ℕ, 0 < y ∧ (1806 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1806 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 6, 59, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1807 : ∃ x w y : ℕ, 0 < y ∧ (1807 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1807 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 6, 59, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1808 : ∃ x w y : ℕ, 0 < y ∧ (1808 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1808 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 42, 7, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1809 : ∃ x w y : ℕ, 0 < y ∧ (1809 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1809 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 9, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1810 : ∃ x w y : ℕ, 0 < y ∧ (1810 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1810 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 40, 20, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1811 : ∃ x w y : ℕ, 0 < y ∧ (1811 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1811 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 10, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1812 : ∃ x w y : ℕ, 0 < y ∧ (1812 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1812 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 10, 58, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1813 : ∃ x w y : ℕ, 0 < y ∧ (1813 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1813 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 39, 23, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1814 : ∃ x w y : ℕ, 0 < y ∧ (1814 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1814 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 9, 57, by norm_num, Or.inr (by norm_num)⟩
private theorem exists_1815 : ∃ x w y : ℕ, 0 < y ∧ (1815 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1815 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨3, 9, 57, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1816 : ∃ x w y : ℕ, 0 < y ∧ (1816 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1816 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨2, 42, 8, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1817 : ∃ x w y : ℕ, 0 < y ∧ (1817 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1817 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 41, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1818 : ∃ x w y : ℕ, 0 < y ∧ (1818 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1818 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨1, 41, 16, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1819 : ∃ x w y : ℕ, 0 < y ∧ (1819 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1819 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 42, 10, by norm_num, Or.inl (by norm_num)⟩
private theorem exists_1820 : ∃ x w y : ℕ, 0 < y ∧ (1820 = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ 1820 + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) :=
  ⟨0, 35, 34, by norm_num, Or.inl (by norm_num)⟩

private theorem block_1671_1695 (n : ℕ) (hlo : 1671 ≤ n) (hhi : n ≤ 1695) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1696_1720 (n : ℕ) (hlo : 1696 ≤ n) (hhi : n ≤ 1720) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1721_1745 (n : ℕ) (hlo : 1721 ≤ n) (hhi : n ≤ 1745) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1746_1770 (n : ℕ) (hlo : 1746 ≤ n) (hhi : n ≤ 1770) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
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
private theorem block_1771_1795 (n : ℕ) (hlo : 1771 ≤ n) (hhi : n ≤ 1795) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1771
  · exact exists_1772
  · exact exists_1773
  · exact exists_1774
  · exact exists_1775
  · exact exists_1776
  · exact exists_1777
  · exact exists_1778
  · exact exists_1779
  · exact exists_1780
  · exact exists_1781
  · exact exists_1782
  · exact exists_1783
  · exact exists_1784
  · exact exists_1785
  · exact exists_1786
  · exact exists_1787
  · exact exists_1788
  · exact exists_1789
  · exact exists_1790
  · exact exists_1791
  · exact exists_1792
  · exact exists_1793
  · exact exists_1794
  · exact exists_1795
private theorem block_1796_1820 (n : ℕ) (hlo : 1796 ≤ n) (hhi : n ≤ 1820) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  interval_cases n
  · exact exists_1796
  · exact exists_1797
  · exact exists_1798
  · exact exists_1799
  · exact exists_1800
  · exact exists_1801
  · exact exists_1802
  · exact exists_1803
  · exact exists_1804
  · exact exists_1805
  · exact exists_1806
  · exact exists_1807
  · exact exists_1808
  · exact exists_1809
  · exact exists_1810
  · exact exists_1811
  · exact exists_1812
  · exact exists_1813
  · exact exists_1814
  · exact exists_1815
  · exact exists_1816
  · exact exists_1817
  · exact exists_1818
  · exact exists_1819
  · exact exists_1820

private theorem of_range (n : ℕ) (hlo : 1671 ≤ n) (hN : n ≤ 1820) (h0 : 0 < n) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  rcases Nat.lt_or_ge n 1696 with h1696 | h1696
  · exact block_1671_1695 n hlo (Nat.lt_succ_iff.mp h1696) h0
  rcases Nat.lt_or_ge n 1721 with h1721 | h1721
  · exact block_1696_1720 n h1696 (Nat.lt_succ_iff.mp h1721) h0
  rcases Nat.lt_or_ge n 1746 with h1746 | h1746
  · exact block_1721_1745 n h1721 (Nat.lt_succ_iff.mp h1746) h0
  rcases Nat.lt_or_ge n 1771 with h1771 | h1771
  · exact block_1746_1770 n h1746 (Nat.lt_succ_iff.mp h1771) h0
  rcases Nat.lt_or_ge n 1796 with h1796 | h1796
  · exact block_1771_1795 n h1771 (Nat.lt_succ_iff.mp h1796) h0
  exact block_1796_1820 n h1796 hN h0

def H1 : Prop := ∀ n : ℕ, 1670 < n → n ≤ 1820 → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

def H2 : Prop := ∀ n : ℕ, 1820 < n → 0 < n → ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨ n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1671 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1820
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a262956_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
