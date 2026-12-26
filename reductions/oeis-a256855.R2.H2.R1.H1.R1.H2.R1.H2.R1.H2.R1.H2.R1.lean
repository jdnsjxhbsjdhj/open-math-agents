import OMAReductions.R_oeis_a256855_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a256855.R2.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1 at n = 1900 (cases in [1751, 1900]). -/

namespace OMA.R_oeis_a256855_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1751 : ∃ x y : ℕ, ∃ z : ℤ, (1751 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 11, -23, by norm_num⟩
private theorem exists_1752 : ∃ x y : ℕ, ∃ z : ℤ, (1752 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 0, 24, by norm_num⟩
private theorem exists_1753 : ∃ x y : ℕ, ∃ z : ℤ, (1753 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 34, -1, by norm_num⟩
private theorem exists_1754 : ∃ x y : ℕ, ∃ z : ℤ, (1754 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 1, 24, by norm_num⟩
private theorem exists_1755 : ∃ x y : ℕ, ∃ z : ℤ, (1755 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 34, 1, by norm_num⟩
private theorem exists_1756 : ∃ x y : ℕ, ∃ z : ℤ, (1756 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 34, 1, by norm_num⟩
private theorem exists_1757 : ∃ x y : ℕ, ∃ z : ℤ, (1757 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 0, 24, by norm_num⟩
private theorem exists_1758 : ∃ x y : ℕ, ∃ z : ℤ, (1758 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 34, -1, by norm_num⟩
private theorem exists_1759 : ∃ x y : ℕ, ∃ z : ℤ, (1759 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 2, 24, by norm_num⟩
private theorem exists_1760 : ∃ x y : ℕ, ∃ z : ℤ, (1760 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 24, 17, by norm_num⟩
private theorem exists_1761 : ∃ x y : ℕ, ∃ z : ℤ, (1761 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 6, -24, by norm_num⟩
private theorem exists_1762 : ∃ x y : ℕ, ∃ z : ℤ, (1762 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 6, -24, by norm_num⟩
private theorem exists_1763 : ∃ x y : ℕ, ∃ z : ℤ, (1763 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 11, -23, by norm_num⟩
private theorem exists_1764 : ∃ x y : ℕ, ∃ z : ℤ, (1764 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 28, -14, by norm_num⟩
private theorem exists_1765 : ∃ x y : ℕ, ∃ z : ℤ, (1765 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 10, 23, by norm_num⟩
private theorem exists_1766 : ∃ x y : ℕ, ∃ z : ℤ, (1766 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 10, 23, by norm_num⟩
private theorem exists_1767 : ∃ x y : ℕ, ∃ z : ℤ, (1767 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 3, 24, by norm_num⟩
private theorem exists_1768 : ∃ x y : ℕ, ∃ z : ℤ, (1768 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 3, 24, by norm_num⟩
private theorem exists_1769 : ∃ x y : ℕ, ∃ z : ℤ, (1769 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 28, -14, by norm_num⟩
private theorem exists_1770 : ∃ x y : ℕ, ∃ z : ℤ, (1770 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 29, -13, by norm_num⟩
private theorem exists_1771 : ∃ x y : ℕ, ∃ z : ℤ, (1771 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 19, 20, by norm_num⟩
private theorem exists_1772 : ∃ x y : ℕ, ∃ z : ℤ, (1772 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 19, 20, by norm_num⟩
private theorem exists_1773 : ∃ x y : ℕ, ∃ z : ℤ, (1773 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 6, -24, by norm_num⟩
private theorem exists_1774 : ∃ x y : ℕ, ∃ z : ℤ, (1774 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 21, 19, by norm_num⟩
private theorem exists_1775 : ∃ x y : ℕ, ∃ z : ℤ, (1775 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 14, 22, by norm_num⟩
private theorem exists_1776 : ∃ x y : ℕ, ∃ z : ℤ, (1776 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 14, 22, by norm_num⟩
private theorem exists_1777 : ∃ x y : ℕ, ∃ z : ℤ, (1777 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 10, 23, by norm_num⟩
private theorem exists_1778 : ∃ x y : ℕ, ∃ z : ℤ, (1778 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 4, 24, by norm_num⟩
private theorem exists_1779 : ∃ x y : ℕ, ∃ z : ℤ, (1779 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 26, -16, by norm_num⟩
private theorem exists_1780 : ∃ x y : ℕ, ∃ z : ℤ, (1780 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 26, -16, by norm_num⟩
private theorem exists_1781 : ∃ x y : ℕ, ∃ z : ℤ, (1781 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 7, -24, by norm_num⟩
private theorem exists_1782 : ∃ x y : ℕ, ∃ z : ℤ, (1782 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 7, -24, by norm_num⟩
private theorem exists_1783 : ∃ x y : ℕ, ∃ z : ℤ, (1783 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 4, 24, by norm_num⟩
private theorem exists_1784 : ∃ x y : ℕ, ∃ z : ℤ, (1784 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 26, -16, by norm_num⟩
private theorem exists_1785 : ∃ x y : ℕ, ∃ z : ℤ, (1785 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 30, -12, by norm_num⟩
private theorem exists_1786 : ∃ x y : ℕ, ∃ z : ℤ, (1786 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 12, -23, by norm_num⟩
private theorem exists_1787 : ∃ x y : ℕ, ∃ z : ℤ, (1787 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 12, -23, by norm_num⟩
private theorem exists_1788 : ∃ x y : ℕ, ∃ z : ℤ, (1788 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨5, 34, -1, by norm_num⟩
private theorem exists_1789 : ∃ x y : ℕ, ∃ z : ℤ, (1789 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 3, 24, by norm_num⟩
private theorem exists_1790 : ∃ x y : ℕ, ∃ z : ℤ, (1790 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 20, -20, by norm_num⟩
private theorem exists_1791 : ∃ x y : ℕ, ∃ z : ℤ, (1791 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 20, -20, by norm_num⟩
private theorem exists_1792 : ∃ x y : ℕ, ∃ z : ℤ, (1792 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 5, 24, by norm_num⟩
private theorem exists_1793 : ∃ x y : ℕ, ∃ z : ℤ, (1793 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 5, 24, by norm_num⟩
private theorem exists_1794 : ∃ x y : ℕ, ∃ z : ℤ, (1794 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨5, 2, 24, by norm_num⟩
private theorem exists_1795 : ∃ x y : ℕ, ∃ z : ℤ, (1795 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 23, 18, by norm_num⟩
private theorem exists_1796 : ∃ x y : ℕ, ∃ z : ℤ, (1796 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 29, 13, by norm_num⟩
private theorem exists_1797 : ∃ x y : ℕ, ∃ z : ℤ, (1797 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 11, 23, by norm_num⟩
private theorem exists_1798 : ∃ x y : ℕ, ∃ z : ℤ, (1798 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 11, 23, by norm_num⟩
private theorem exists_1799 : ∃ x y : ℕ, ∃ z : ℤ, (1799 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨5, 28, -14, by norm_num⟩
private theorem exists_1800 : ∃ x y : ℕ, ∃ z : ℤ, (1800 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 25, -17, by norm_num⟩
private theorem exists_1801 : ∃ x y : ℕ, ∃ z : ℤ, (1801 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 22, -19, by norm_num⟩
private theorem exists_1802 : ∃ x y : ℕ, ∃ z : ℤ, (1802 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 22, -19, by norm_num⟩
private theorem exists_1803 : ∃ x y : ℕ, ∃ z : ℤ, (1803 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 34, 4, by norm_num⟩
private theorem exists_1804 : ∃ x y : ℕ, ∃ z : ℤ, (1804 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 8, -24, by norm_num⟩
private theorem exists_1805 : ∃ x y : ℕ, ∃ z : ℤ, (1805 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 8, -24, by norm_num⟩
private theorem exists_1806 : ∃ x y : ℕ, ∃ z : ℤ, (1806 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 22, -19, by norm_num⟩
private theorem exists_1807 : ∃ x y : ℕ, ∃ z : ℤ, (1807 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 23, 18, by norm_num⟩
private theorem exists_1808 : ∃ x y : ℕ, ∃ z : ℤ, (1808 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 34, 4, by norm_num⟩
private theorem exists_1809 : ∃ x y : ℕ, ∃ z : ℤ, (1809 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 6, 24, by norm_num⟩
private theorem exists_1810 : ∃ x y : ℕ, ∃ z : ℤ, (1810 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 6, 24, by norm_num⟩
private theorem exists_1811 : ∃ x y : ℕ, ∃ z : ℤ, (1811 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 26, 16, by norm_num⟩
private theorem exists_1812 : ∃ x y : ℕ, ∃ z : ℤ, (1812 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 26, 16, by norm_num⟩
private theorem exists_1813 : ∃ x y : ℕ, ∃ z : ℤ, (1813 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 22, -19, by norm_num⟩
private theorem exists_1814 : ∃ x y : ℕ, ∃ z : ℤ, (1814 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 6, 24, by norm_num⟩
private theorem exists_1815 : ∃ x y : ℕ, ∃ z : ℤ, (1815 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 34, 4, by norm_num⟩
private theorem exists_1816 : ∃ x y : ℕ, ∃ z : ℤ, (1816 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 26, 16, by norm_num⟩
private theorem exists_1817 : ∃ x y : ℕ, ∃ z : ℤ, (1817 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 23, 18, by norm_num⟩
private theorem exists_1818 : ∃ x y : ℕ, ∃ z : ℤ, (1818 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 29, 13, by norm_num⟩
private theorem exists_1819 : ∃ x y : ℕ, ∃ z : ℤ, (1819 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 15, 22, by norm_num⟩
private theorem exists_1820 : ∃ x y : ℕ, ∃ z : ℤ, (1820 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 15, 22, by norm_num⟩
private theorem exists_1821 : ∃ x y : ℕ, ∃ z : ℤ, (1821 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 34, -5, by norm_num⟩
private theorem exists_1822 : ∃ x y : ℕ, ∃ z : ℤ, (1822 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 16, -22, by norm_num⟩
private theorem exists_1823 : ∃ x y : ℕ, ∃ z : ℤ, (1823 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 16, -22, by norm_num⟩
private theorem exists_1824 : ∃ x y : ℕ, ∃ z : ℤ, (1824 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 13, -23, by norm_num⟩
private theorem exists_1825 : ∃ x y : ℕ, ∃ z : ℤ, (1825 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 13, -23, by norm_num⟩
private theorem exists_1826 : ∃ x y : ℕ, ∃ z : ℤ, (1826 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 34, -5, by norm_num⟩
private theorem exists_1827 : ∃ x y : ℕ, ∃ z : ℤ, (1827 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 16, -22, by norm_num⟩
private theorem exists_1828 : ∃ x y : ℕ, ∃ z : ℤ, (1828 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨8, 9, 23, by norm_num⟩
private theorem exists_1829 : ∃ x y : ℕ, ∃ z : ℤ, (1829 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 7, 24, by norm_num⟩
private theorem exists_1830 : ∃ x y : ℕ, ∃ z : ℤ, (1830 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 9, -24, by norm_num⟩
private theorem exists_1831 : ∃ x y : ℕ, ∃ z : ℤ, (1831 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 31, 11, by norm_num⟩
private theorem exists_1832 : ∃ x y : ℕ, ∃ z : ℤ, (1832 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 12, 23, by norm_num⟩
private theorem exists_1833 : ∃ x y : ℕ, ∃ z : ℤ, (1833 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 12, 23, by norm_num⟩
private theorem exists_1834 : ∃ x y : ℕ, ∃ z : ℤ, (1834 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 25, 17, by norm_num⟩
private theorem exists_1835 : ∃ x y : ℕ, ∃ z : ℤ, (1835 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 25, 17, by norm_num⟩
private theorem exists_1836 : ∃ x y : ℕ, ∃ z : ℤ, (1836 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 31, 11, by norm_num⟩
private theorem exists_1837 : ∃ x y : ℕ, ∃ z : ℤ, (1837 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 12, 23, by norm_num⟩
private theorem exists_1838 : ∃ x y : ℕ, ∃ z : ℤ, (1838 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨5, 34, 4, by norm_num⟩
private theorem exists_1839 : ∃ x y : ℕ, ∃ z : ℤ, (1839 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 18, 21, by norm_num⟩
private theorem exists_1840 : ∃ x y : ℕ, ∃ z : ℤ, (1840 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 18, 21, by norm_num⟩
private theorem exists_1841 : ∃ x y : ℕ, ∃ z : ℤ, (1841 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 7, 24, by norm_num⟩
private theorem exists_1842 : ∃ x y : ℕ, ∃ z : ℤ, (1842 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 32, -10, by norm_num⟩
private theorem exists_1843 : ∃ x y : ℕ, ∃ z : ℤ, (1843 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 32, -10, by norm_num⟩
private theorem exists_1844 : ∃ x y : ℕ, ∃ z : ℤ, (1844 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 18, 21, by norm_num⟩
private theorem exists_1845 : ∃ x y : ℕ, ∃ z : ℤ, (1845 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨7, 14, 22, by norm_num⟩
private theorem exists_1846 : ∃ x y : ℕ, ∃ z : ℤ, (1846 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 25, 17, by norm_num⟩
private theorem exists_1847 : ∃ x y : ℕ, ∃ z : ℤ, (1847 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 32, -10, by norm_num⟩
private theorem exists_1848 : ∃ x y : ℕ, ∃ z : ℤ, (1848 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨6, 11, 23, by norm_num⟩
private theorem exists_1849 : ∃ x y : ℕ, ∃ z : ℤ, (1849 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨7, 26, -16, by norm_num⟩
private theorem exists_1850 : ∃ x y : ℕ, ∃ z : ℤ, (1850 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 0, -25, by norm_num⟩
private theorem exists_1851 : ∃ x y : ℕ, ∃ z : ℤ, (1851 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 0, -25, by norm_num⟩
private theorem exists_1852 : ∃ x y : ℕ, ∃ z : ℤ, (1852 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 1, -25, by norm_num⟩
private theorem exists_1853 : ∃ x y : ℕ, ∃ z : ℤ, (1853 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 19, -21, by norm_num⟩
private theorem exists_1854 : ∃ x y : ℕ, ∃ z : ℤ, (1854 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 19, -21, by norm_num⟩
private theorem exists_1855 : ∃ x y : ℕ, ∃ z : ℤ, (1855 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 35, 0, by norm_num⟩
private theorem exists_1856 : ∃ x y : ℕ, ∃ z : ℤ, (1856 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 35, 0, by norm_num⟩
private theorem exists_1857 : ∃ x y : ℕ, ∃ z : ℤ, (1857 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 2, -25, by norm_num⟩
private theorem exists_1858 : ∃ x y : ℕ, ∃ z : ℤ, (1858 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 2, -25, by norm_num⟩
private theorem exists_1859 : ∃ x y : ℕ, ∃ z : ℤ, (1859 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 10, -24, by norm_num⟩
private theorem exists_1860 : ∃ x y : ℕ, ∃ z : ℤ, (1860 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 10, -24, by norm_num⟩
private theorem exists_1861 : ∃ x y : ℕ, ∃ z : ℤ, (1861 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 18, 21, by norm_num⟩
private theorem exists_1862 : ∃ x y : ℕ, ∃ z : ℤ, (1862 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 32, 10, by norm_num⟩
private theorem exists_1863 : ∃ x y : ℕ, ∃ z : ℤ, (1863 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 32, 10, by norm_num⟩
private theorem exists_1864 : ∃ x y : ℕ, ∃ z : ℤ, (1864 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 10, -24, by norm_num⟩
private theorem exists_1865 : ∃ x y : ℕ, ∃ z : ℤ, (1865 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 3, -25, by norm_num⟩
private theorem exists_1866 : ∃ x y : ℕ, ∃ z : ℤ, (1866 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 16, 22, by norm_num⟩
private theorem exists_1867 : ∃ x y : ℕ, ∃ z : ℤ, (1867 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 16, 22, by norm_num⟩
private theorem exists_1868 : ∃ x y : ℕ, ∃ z : ℤ, (1868 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨9, 11, -23, by norm_num⟩
private theorem exists_1869 : ∃ x y : ℕ, ∃ z : ℤ, (1869 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 23, -19, by norm_num⟩
private theorem exists_1870 : ∃ x y : ℕ, ∃ z : ℤ, (1870 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 13, 23, by norm_num⟩
private theorem exists_1871 : ∃ x y : ℕ, ∃ z : ℤ, (1871 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 13, 23, by norm_num⟩
private theorem exists_1872 : ∃ x y : ℕ, ∃ z : ℤ, (1872 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 17, -22, by norm_num⟩
private theorem exists_1873 : ∃ x y : ℕ, ∃ z : ℤ, (1873 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 17, -22, by norm_num⟩
private theorem exists_1874 : ∃ x y : ℕ, ∃ z : ℤ, (1874 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 23, -19, by norm_num⟩
private theorem exists_1875 : ∃ x y : ℕ, ∃ z : ℤ, (1875 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 13, 23, by norm_num⟩
private theorem exists_1876 : ∃ x y : ℕ, ∃ z : ℤ, (1876 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 4, -25, by norm_num⟩
private theorem exists_1877 : ∃ x y : ℕ, ∃ z : ℤ, (1877 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 26, -17, by norm_num⟩
private theorem exists_1878 : ∃ x y : ℕ, ∃ z : ℤ, (1878 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 9, 24, by norm_num⟩
private theorem exists_1879 : ∃ x y : ℕ, ∃ z : ℤ, (1879 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 35, -3, by norm_num⟩
private theorem exists_1880 : ∃ x y : ℕ, ∃ z : ℤ, (1880 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 28, 15, by norm_num⟩
private theorem exists_1881 : ∃ x y : ℕ, ∃ z : ℤ, (1881 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 28, 15, by norm_num⟩
private theorem exists_1882 : ∃ x y : ℕ, ∃ z : ℤ, (1882 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 26, -17, by norm_num⟩
private theorem exists_1883 : ∃ x y : ℕ, ∃ z : ℤ, (1883 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 9, 24, by norm_num⟩
private theorem exists_1884 : ∃ x y : ℕ, ∃ z : ℤ, (1884 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 33, -9, by norm_num⟩
private theorem exists_1885 : ∃ x y : ℕ, ∃ z : ℤ, (1885 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 30, 13, by norm_num⟩
private theorem exists_1886 : ∃ x y : ℕ, ∃ z : ℤ, (1886 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 30, 13, by norm_num⟩
private theorem exists_1887 : ∃ x y : ℕ, ∃ z : ℤ, (1887 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 3, -25, by norm_num⟩
private theorem exists_1888 : ∃ x y : ℕ, ∃ z : ℤ, (1888 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨3, 4, -25, by norm_num⟩
private theorem exists_1889 : ∃ x y : ℕ, ∃ z : ℤ, (1889 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 33, -9, by norm_num⟩
private theorem exists_1890 : ∃ x y : ℕ, ∃ z : ℤ, (1890 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 5, -25, by norm_num⟩
private theorem exists_1891 : ∃ x y : ℕ, ∃ z : ℤ, (1891 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 11, -24, by norm_num⟩
private theorem exists_1892 : ∃ x y : ℕ, ∃ z : ℤ, (1892 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 21, 20, by norm_num⟩
private theorem exists_1893 : ∃ x y : ℕ, ∃ z : ℤ, (1893 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 21, 20, by norm_num⟩
private theorem exists_1894 : ∃ x y : ℕ, ∃ z : ℤ, (1894 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 17, -22, by norm_num⟩
private theorem exists_1895 : ∃ x y : ℕ, ∃ z : ℤ, (1895 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 19, 21, by norm_num⟩
private theorem exists_1896 : ∃ x y : ℕ, ∃ z : ℤ, (1896 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨1, 19, 21, by norm_num⟩
private theorem exists_1897 : ∃ x y : ℕ, ∃ z : ℤ, (1897 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨2, 21, 20, by norm_num⟩
private theorem exists_1898 : ∃ x y : ℕ, ∃ z : ℤ, (1898 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨4, 4, -25, by norm_num⟩
private theorem exists_1899 : ∃ x y : ℕ, ∃ z : ℤ, (1899 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 35, -4, by norm_num⟩
private theorem exists_1900 : ∃ x y : ℕ, ∃ z : ℤ, (1900 : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) :=
  ⟨0, 0, 25, by norm_num⟩

private theorem block_1751_1775 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1775) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
  interval_cases n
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
  · exact exists_1771
  · exact exists_1772
  · exact exists_1773
  · exact exists_1774
  · exact exists_1775
private theorem block_1776_1800 (n : ℕ) (hlo : 1776 ≤ n) (hhi : n ≤ 1800) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
  interval_cases n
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
  · exact exists_1796
  · exact exists_1797
  · exact exists_1798
  · exact exists_1799
  · exact exists_1800
private theorem block_1801_1825 (n : ℕ) (hlo : 1801 ≤ n) (hhi : n ≤ 1825) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
  interval_cases n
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
  · exact exists_1821
  · exact exists_1822
  · exact exists_1823
  · exact exists_1824
  · exact exists_1825
private theorem block_1826_1850 (n : ℕ) (hlo : 1826 ≤ n) (hhi : n ≤ 1850) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
  interval_cases n
  · exact exists_1826
  · exact exists_1827
  · exact exists_1828
  · exact exists_1829
  · exact exists_1830
  · exact exists_1831
  · exact exists_1832
  · exact exists_1833
  · exact exists_1834
  · exact exists_1835
  · exact exists_1836
  · exact exists_1837
  · exact exists_1838
  · exact exists_1839
  · exact exists_1840
  · exact exists_1841
  · exact exists_1842
  · exact exists_1843
  · exact exists_1844
  · exact exists_1845
  · exact exists_1846
  · exact exists_1847
  · exact exists_1848
  · exact exists_1849
  · exact exists_1850
private theorem block_1851_1875 (n : ℕ) (hlo : 1851 ≤ n) (hhi : n ≤ 1875) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
  interval_cases n
  · exact exists_1851
  · exact exists_1852
  · exact exists_1853
  · exact exists_1854
  · exact exists_1855
  · exact exists_1856
  · exact exists_1857
  · exact exists_1858
  · exact exists_1859
  · exact exists_1860
  · exact exists_1861
  · exact exists_1862
  · exact exists_1863
  · exact exists_1864
  · exact exists_1865
  · exact exists_1866
  · exact exists_1867
  · exact exists_1868
  · exact exists_1869
  · exact exists_1870
  · exact exists_1871
  · exact exists_1872
  · exact exists_1873
  · exact exists_1874
  · exact exists_1875
private theorem block_1876_1900 (n : ℕ) (hlo : 1876 ≤ n) (hhi : n ≤ 1900) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
  interval_cases n
  · exact exists_1876
  · exact exists_1877
  · exact exists_1878
  · exact exists_1879
  · exact exists_1880
  · exact exists_1881
  · exact exists_1882
  · exact exists_1883
  · exact exists_1884
  · exact exists_1885
  · exact exists_1886
  · exact exists_1887
  · exact exists_1888
  · exact exists_1889
  · exact exists_1890
  · exact exists_1891
  · exact exists_1892
  · exact exists_1893
  · exact exists_1894
  · exact exists_1895
  · exact exists_1896
  · exact exists_1897
  · exact exists_1898
  · exact exists_1899
  · exact exists_1900

private theorem of_range (n : ℕ) (hlo : 1751 ≤ n) (hN : n ≤ 1900) :
    ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1) := by
  rcases Nat.lt_or_ge n 1776 with h1776 | h1776
  · exact block_1751_1775 n hlo (Nat.lt_succ_iff.mp h1776)
  rcases Nat.lt_or_ge n 1801 with h1801 | h1801
  · exact block_1776_1800 n h1776 (Nat.lt_succ_iff.mp h1801)
  rcases Nat.lt_or_ge n 1826 with h1826 | h1826
  · exact block_1801_1825 n h1801 (Nat.lt_succ_iff.mp h1826)
  rcases Nat.lt_or_ge n 1851 with h1851 | h1851
  · exact block_1826_1850 n h1826 (Nat.lt_succ_iff.mp h1851)
  rcases Nat.lt_or_ge n 1876 with h1876 | h1876
  · exact block_1851_1875 n h1851 (Nat.lt_succ_iff.mp h1876)
  exact block_1876_1900 n h1876 hN

def H1 : Prop := ∀ n : ℕ, 1750 < n → n ≤ 1900 → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1)

def H2 : Prop := ∀ n : ℕ, 1900 < n → ∃ x y : ℕ, ∃ z : ℤ, (n : ℤ) = (x : ℤ) * (3 * x - 1) / 2 + (y : ℤ) * (3 * y + 1) / 2 + z * (3 * z + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1751 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a256855_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1900
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a256855_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
