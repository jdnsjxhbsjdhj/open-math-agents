import OMAReductions.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a308621.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1920 (cases in [1771, 1920]). -/

namespace OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1771 : ∃ a b c d : ℕ, 1771 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 59, 0, 0, by norm_num⟩
private theorem exists_1772 : ∃ a b c d : ℕ, 1772 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 59, 0, 0, by norm_num⟩
private theorem exists_1773 : ∃ a b c d : ℕ, 1773 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 59, 1, 0, by norm_num⟩
private theorem exists_1774 : ∃ a b c d : ℕ, 1774 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 59, 0, 0, by norm_num⟩
private theorem exists_1775 : ∃ a b c d : ℕ, 1775 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 59, 1, 0, by norm_num⟩
private theorem exists_1776 : ∃ a b c d : ℕ, 1776 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 57, 5, 0, by norm_num⟩
private theorem exists_1777 : ∃ a b c d : ℕ, 1777 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 59, 0, 0, by norm_num⟩
private theorem exists_1778 : ∃ a b c d : ℕ, 1778 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 58, 0, 0, by norm_num⟩
private theorem exists_1779 : ∃ a b c d : ℕ, 1779 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 58, 1, 0, by norm_num⟩
private theorem exists_1780 : ∃ a b c d : ℕ, 1780 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 59, 2, 0, by norm_num⟩
private theorem exists_1781 : ∃ a b c d : ℕ, 1781 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 59, 0, 0, by norm_num⟩
private theorem exists_1782 : ∃ a b c d : ℕ, 1782 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 59, 1, 0, by norm_num⟩
private theorem exists_1783 : ∃ a b c d : ℕ, 1783 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 53, 0, 0, by norm_num⟩
private theorem exists_1784 : ∃ a b c d : ℕ, 1784 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨26, 53, 1, 0, by norm_num⟩
private theorem exists_1785 : ∃ a b c d : ℕ, 1785 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 52, 0, 0, by norm_num⟩
private theorem exists_1786 : ∃ a b c d : ℕ, 1786 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 59, 0, 0, by norm_num⟩
private theorem exists_1787 : ∃ a b c d : ℕ, 1787 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 56, 0, 0, by norm_num⟩
private theorem exists_1788 : ∃ a b c d : ℕ, 1788 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 56, 1, 0, by norm_num⟩
private theorem exists_1789 : ∃ a b c d : ℕ, 1789 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 59, 2, 0, by norm_num⟩
private theorem exists_1790 : ∃ a b c d : ℕ, 1790 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 58, 0, 0, by norm_num⟩
private theorem exists_1791 : ∃ a b c d : ℕ, 1791 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 58, 1, 0, by norm_num⟩
private theorem exists_1792 : ∃ a b c d : ℕ, 1792 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 59, 0, 0, by norm_num⟩
private theorem exists_1793 : ∃ a b c d : ℕ, 1793 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 59, 1, 0, by norm_num⟩
private theorem exists_1794 : ∃ a b c d : ℕ, 1794 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 55, 0, 0, by norm_num⟩
private theorem exists_1795 : ∃ a b c d : ℕ, 1795 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 47, 0, 0, by norm_num⟩
private theorem exists_1796 : ∃ a b c d : ℕ, 1796 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 47, 1, 0, by norm_num⟩
private theorem exists_1797 : ∃ a b c d : ℕ, 1797 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 55, 2, 0, by norm_num⟩
private theorem exists_1798 : ∃ a b c d : ℕ, 1798 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 47, 2, 0, by norm_num⟩
private theorem exists_1799 : ∃ a b c d : ℕ, 1799 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 59, 0, 0, by norm_num⟩
private theorem exists_1800 : ∃ a b c d : ℕ, 1800 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 59, 1, 0, by norm_num⟩
private theorem exists_1801 : ∃ a b c d : ℕ, 1801 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 55, 3, 0, by norm_num⟩
private theorem exists_1802 : ∃ a b c d : ℕ, 1802 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 59, 2, 0, by norm_num⟩
private theorem exists_1803 : ∃ a b c d : ℕ, 1803 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 58, 0, 0, by norm_num⟩
private theorem exists_1804 : ∃ a b c d : ℕ, 1804 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 50, 0, 0, by norm_num⟩
private theorem exists_1805 : ∃ a b c d : ℕ, 1805 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 50, 1, 0, by norm_num⟩
private theorem exists_1806 : ∃ a b c d : ℕ, 1806 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 58, 2, 0, by norm_num⟩
private theorem exists_1807 : ∃ a b c d : ℕ, 1807 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 59, 0, 0, by norm_num⟩
private theorem exists_1808 : ∃ a b c d : ℕ, 1808 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨41, 43, 0, 0, by norm_num⟩
private theorem exists_1809 : ∃ a b c d : ℕ, 1809 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨41, 43, 1, 0, by norm_num⟩
private theorem exists_1810 : ∃ a b c d : ℕ, 1810 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 53, 0, 0, by norm_num⟩
private theorem exists_1811 : ∃ a b c d : ℕ, 1811 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 54, 0, 0, by norm_num⟩
private theorem exists_1812 : ∃ a b c d : ℕ, 1812 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 54, 1, 0, by norm_num⟩
private theorem exists_1813 : ∃ a b c d : ℕ, 1813 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 53, 2, 0, by norm_num⟩
private theorem exists_1814 : ∃ a b c d : ℕ, 1814 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 52, 0, 0, by norm_num⟩
private theorem exists_1815 : ∃ a b c d : ℕ, 1815 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨29, 52, 1, 0, by norm_num⟩
private theorem exists_1816 : ∃ a b c d : ℕ, 1816 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 59, 0, 0, by norm_num⟩
private theorem exists_1817 : ∃ a b c d : ℕ, 1817 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 58, 0, 0, by norm_num⟩
private theorem exists_1818 : ∃ a b c d : ℕ, 1818 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 58, 1, 0, by norm_num⟩
private theorem exists_1819 : ∃ a b c d : ℕ, 1819 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 59, 2, 0, by norm_num⟩
private theorem exists_1820 : ∃ a b c d : ℕ, 1820 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨14, 58, 2, 0, by norm_num⟩
private theorem exists_1821 : ∃ a b c d : ℕ, 1821 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 49, 0, 0, by norm_num⟩
private theorem exists_1822 : ∃ a b c d : ℕ, 1822 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 49, 1, 0, by norm_num⟩
private theorem exists_1823 : ∃ a b c d : ℕ, 1823 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 51, 0, 0, by norm_num⟩
private theorem exists_1824 : ∃ a b c d : ℕ, 1824 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 51, 1, 0, by norm_num⟩
private theorem exists_1825 : ∃ a b c d : ℕ, 1825 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 57, 0, 0, by norm_num⟩
private theorem exists_1826 : ∃ a b c d : ℕ, 1826 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 59, 0, 0, by norm_num⟩
private theorem exists_1827 : ∃ a b c d : ℕ, 1827 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 59, 1, 0, by norm_num⟩
private theorem exists_1828 : ∃ a b c d : ℕ, 1828 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 56, 0, 0, by norm_num⟩
private theorem exists_1829 : ∃ a b c d : ℕ, 1829 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 56, 1, 0, by norm_num⟩
private theorem exists_1830 : ∃ a b c d : ℕ, 1830 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 51, 3, 0, by norm_num⟩
private theorem exists_1831 : ∃ a b c d : ℕ, 1831 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 60, 0, 0, by norm_num⟩
private theorem exists_1832 : ∃ a b c d : ℕ, 1832 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 60, 0, 0, by norm_num⟩
private theorem exists_1833 : ∃ a b c d : ℕ, 1833 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 60, 1, 0, by norm_num⟩
private theorem exists_1834 : ∃ a b c d : ℕ, 1834 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 60, 0, 0, by norm_num⟩
private theorem exists_1835 : ∃ a b c d : ℕ, 1835 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 60, 1, 0, by norm_num⟩
private theorem exists_1836 : ∃ a b c d : ℕ, 1836 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 49, 4, 0, by norm_num⟩
private theorem exists_1837 : ∃ a b c d : ℕ, 1837 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 60, 0, 0, by norm_num⟩
private theorem exists_1838 : ∃ a b c d : ℕ, 1838 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 53, 0, 0, by norm_num⟩
private theorem exists_1839 : ∃ a b c d : ℕ, 1839 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨28, 53, 1, 0, by norm_num⟩
private theorem exists_1840 : ∃ a b c d : ℕ, 1840 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 60, 2, 0, by norm_num⟩
private theorem exists_1841 : ∃ a b c d : ℕ, 1841 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 60, 0, 0, by norm_num⟩
private theorem exists_1842 : ∃ a b c d : ℕ, 1842 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 60, 1, 0, by norm_num⟩
private theorem exists_1843 : ∃ a b c d : ℕ, 1843 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨36, 48, 0, 0, by norm_num⟩
private theorem exists_1844 : ∃ a b c d : ℕ, 1844 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 57, 0, 0, by norm_num⟩
private theorem exists_1845 : ∃ a b c d : ℕ, 1845 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨19, 57, 1, 0, by norm_num⟩
private theorem exists_1846 : ∃ a b c d : ℕ, 1846 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 60, 0, 0, by norm_num⟩
private theorem exists_1847 : ∃ a b c d : ℕ, 1847 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 60, 1, 0, by norm_num⟩
private theorem exists_1848 : ∃ a b c d : ℕ, 1848 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨16, 58, 0, 0, by norm_num⟩
private theorem exists_1849 : ∃ a b c d : ℕ, 1849 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 59, 0, 0, by norm_num⟩
private theorem exists_1850 : ∃ a b c d : ℕ, 1850 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 56, 0, 0, by norm_num⟩
private theorem exists_1851 : ∃ a b c d : ℕ, 1851 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨22, 56, 1, 0, by norm_num⟩
private theorem exists_1852 : ∃ a b c d : ℕ, 1852 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 60, 0, 0, by norm_num⟩
private theorem exists_1853 : ∃ a b c d : ℕ, 1853 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 60, 1, 0, by norm_num⟩
private theorem exists_1854 : ∃ a b c d : ℕ, 1854 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 51, 5, 0, by norm_num⟩
private theorem exists_1855 : ∃ a b c d : ℕ, 1855 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 51, 0, 0, by norm_num⟩
private theorem exists_1856 : ∃ a b c d : ℕ, 1856 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 49, 0, 0, by norm_num⟩
private theorem exists_1857 : ∃ a b c d : ℕ, 1857 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 49, 1, 0, by norm_num⟩
private theorem exists_1858 : ∃ a b c d : ℕ, 1858 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨32, 51, 2, 0, by norm_num⟩
private theorem exists_1859 : ∃ a b c d : ℕ, 1859 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 60, 0, 0, by norm_num⟩
private theorem exists_1860 : ∃ a b c d : ℕ, 1860 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 60, 1, 0, by norm_num⟩
private theorem exists_1861 : ∃ a b c d : ℕ, 1861 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 60, 4, 0, by norm_num⟩
private theorem exists_1862 : ∃ a b c d : ℕ, 1862 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 59, 0, 0, by norm_num⟩
private theorem exists_1863 : ∃ a b c d : ℕ, 1863 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨13, 59, 1, 0, by norm_num⟩
private theorem exists_1864 : ∃ a b c d : ℕ, 1864 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨20, 57, 0, 0, by norm_num⟩
private theorem exists_1865 : ∃ a b c d : ℕ, 1865 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨17, 58, 0, 0, by norm_num⟩
private theorem exists_1866 : ∃ a b c d : ℕ, 1866 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 55, 0, 0, by norm_num⟩
private theorem exists_1867 : ∃ a b c d : ℕ, 1867 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 60, 0, 0, by norm_num⟩
private theorem exists_1868 : ∃ a b c d : ℕ, 1868 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨8, 60, 1, 0, by norm_num⟩
private theorem exists_1869 : ∃ a b c d : ℕ, 1869 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨25, 55, 2, 0, by norm_num⟩
private theorem exists_1870 : ∃ a b c d : ℕ, 1870 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 47, 0, 0, by norm_num⟩
private theorem exists_1871 : ∃ a b c d : ℕ, 1871 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 50, 0, 0, by norm_num⟩
private theorem exists_1872 : ∃ a b c d : ℕ, 1872 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨34, 50, 1, 0, by norm_num⟩
private theorem exists_1873 : ∃ a b c d : ℕ, 1873 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 56, 0, 0, by norm_num⟩
private theorem exists_1874 : ∃ a b c d : ℕ, 1874 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨23, 56, 1, 0, by norm_num⟩
private theorem exists_1875 : ∃ a b c d : ℕ, 1875 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 52, 0, 0, by norm_num⟩
private theorem exists_1876 : ∃ a b c d : ℕ, 1876 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 60, 0, 0, by norm_num⟩
private theorem exists_1877 : ∃ a b c d : ℕ, 1877 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 60, 1, 0, by norm_num⟩
private theorem exists_1878 : ∃ a b c d : ℕ, 1878 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 52, 2, 0, by norm_num⟩
private theorem exists_1879 : ∃ a b c d : ℕ, 1879 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨9, 60, 2, 0, by norm_num⟩
private theorem exists_1880 : ∃ a b c d : ℕ, 1880 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 48, 0, 0, by norm_num⟩
private theorem exists_1881 : ∃ a b c d : ℕ, 1881 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 48, 1, 0, by norm_num⟩
private theorem exists_1882 : ∃ a b c d : ℕ, 1882 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨31, 52, 3, 0, by norm_num⟩
private theorem exists_1883 : ∃ a b c d : ℕ, 1883 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 58, 0, 0, by norm_num⟩
private theorem exists_1884 : ∃ a b c d : ℕ, 1884 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 58, 1, 0, by norm_num⟩
private theorem exists_1885 : ∃ a b c d : ℕ, 1885 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨21, 57, 0, 0, by norm_num⟩
private theorem exists_1886 : ∃ a b c d : ℕ, 1886 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 60, 0, 0, by norm_num⟩
private theorem exists_1887 : ∃ a b c d : ℕ, 1887 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨10, 60, 1, 0, by norm_num⟩
private theorem exists_1888 : ∃ a b c d : ℕ, 1888 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 51, 0, 0, by norm_num⟩
private theorem exists_1889 : ∃ a b c d : ℕ, 1889 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨33, 51, 1, 0, by norm_num⟩
private theorem exists_1890 : ∃ a b c d : ℕ, 1890 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨18, 58, 3, 0, by norm_num⟩
private theorem exists_1891 : ∃ a b c d : ℕ, 1891 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨15, 59, 0, 0, by norm_num⟩
private theorem exists_1892 : ∃ a b c d : ℕ, 1892 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨0, 61, 0, 0, by norm_num⟩
private theorem exists_1893 : ∃ a b c d : ℕ, 1893 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨1, 61, 0, 0, by norm_num⟩
private theorem exists_1894 : ∃ a b c d : ℕ, 1894 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨42, 44, 0, 0, by norm_num⟩
private theorem exists_1895 : ∃ a b c d : ℕ, 1895 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 61, 0, 0, by norm_num⟩
private theorem exists_1896 : ∃ a b c d : ℕ, 1896 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨2, 61, 1, 0, by norm_num⟩
private theorem exists_1897 : ∃ a b c d : ℕ, 1897 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 60, 0, 0, by norm_num⟩
private theorem exists_1898 : ∃ a b c d : ℕ, 1898 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 61, 0, 0, by norm_num⟩
private theorem exists_1899 : ∃ a b c d : ℕ, 1899 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 61, 1, 0, by norm_num⟩
private theorem exists_1900 : ∃ a b c d : ℕ, 1900 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 60, 2, 0, by norm_num⟩
private theorem exists_1901 : ∃ a b c d : ℕ, 1901 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨3, 61, 2, 0, by norm_num⟩
private theorem exists_1902 : ∃ a b c d : ℕ, 1902 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 61, 0, 0, by norm_num⟩
private theorem exists_1903 : ∃ a b c d : ℕ, 1903 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 61, 1, 0, by norm_num⟩
private theorem exists_1904 : ∃ a b c d : ℕ, 1904 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨11, 60, 3, 0, by norm_num⟩
private theorem exists_1905 : ∃ a b c d : ℕ, 1905 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 61, 2, 0, by norm_num⟩
private theorem exists_1906 : ∃ a b c d : ℕ, 1906 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨35, 50, 0, 0, by norm_num⟩
private theorem exists_1907 : ∃ a b c d : ℕ, 1907 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 61, 0, 0, by norm_num⟩
private theorem exists_1908 : ∃ a b c d : ℕ, 1908 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨5, 61, 1, 0, by norm_num⟩
private theorem exists_1909 : ∃ a b c d : ℕ, 1909 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 60, 0, 0, by norm_num⟩
private theorem exists_1910 : ∃ a b c d : ℕ, 1910 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 60, 1, 0, by norm_num⟩
private theorem exists_1911 : ∃ a b c d : ℕ, 1911 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨37, 48, 5, 0, by norm_num⟩
private theorem exists_1912 : ∃ a b c d : ℕ, 1912 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨12, 60, 2, 0, by norm_num⟩
private theorem exists_1913 : ∃ a b c d : ℕ, 1913 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 61, 0, 0, by norm_num⟩
private theorem exists_1914 : ∃ a b c d : ℕ, 1914 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 61, 1, 0, by norm_num⟩
private theorem exists_1915 : ∃ a b c d : ℕ, 1915 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 60, 6, 0, by norm_num⟩
private theorem exists_1916 : ∃ a b c d : ℕ, 1916 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨6, 61, 2, 0, by norm_num⟩
private theorem exists_1917 : ∃ a b c d : ℕ, 1917 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨4, 61, 4, 0, by norm_num⟩
private theorem exists_1918 : ∃ a b c d : ℕ, 1918 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨38, 48, 0, 0, by norm_num⟩
private theorem exists_1919 : ∃ a b c d : ℕ, 1919 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨27, 55, 0, 0, by norm_num⟩
private theorem exists_1920 : ∃ a b c d : ℕ, 1920 = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) :=
  ⟨7, 61, 0, 0, by norm_num⟩

private theorem block_1771_1795 (n : ℕ) (hlo : 1771 ≤ n) (hhi : n ≤ 1795) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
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
private theorem block_1796_1820 (n : ℕ) (hlo : 1796 ≤ n) (hhi : n ≤ 1820) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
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
private theorem block_1821_1845 (n : ℕ) (hlo : 1821 ≤ n) (hhi : n ≤ 1845) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1821
  · exact exists_1822
  · exact exists_1823
  · exact exists_1824
  · exact exists_1825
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
private theorem block_1846_1870 (n : ℕ) (hlo : 1846 ≤ n) (hhi : n ≤ 1870) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1846
  · exact exists_1847
  · exact exists_1848
  · exact exists_1849
  · exact exists_1850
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
private theorem block_1871_1895 (n : ℕ) (hlo : 1871 ≤ n) (hhi : n ≤ 1895) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1871
  · exact exists_1872
  · exact exists_1873
  · exact exists_1874
  · exact exists_1875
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
private theorem block_1896_1920 (n : ℕ) (hlo : 1896 ≤ n) (hhi : n ≤ 1920) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  interval_cases n
  · exact exists_1896
  · exact exists_1897
  · exact exists_1898
  · exact exists_1899
  · exact exists_1900
  · exact exists_1901
  · exact exists_1902
  · exact exists_1903
  · exact exists_1904
  · exact exists_1905
  · exact exists_1906
  · exact exists_1907
  · exact exists_1908
  · exact exists_1909
  · exact exists_1910
  · exact exists_1911
  · exact exists_1912
  · exact exists_1913
  · exact exists_1914
  · exact exists_1915
  · exact exists_1916
  · exact exists_1917
  · exact exists_1918
  · exact exists_1919
  · exact exists_1920

private theorem of_range (n : ℕ) (hlo : 1771 ≤ n) (hN : n ≤ 1920) :
    ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d) := by
  rcases Nat.lt_or_ge n 1796 with h1796 | h1796
  · exact block_1771_1795 n hlo (Nat.lt_succ_iff.mp h1796)
  rcases Nat.lt_or_ge n 1821 with h1821 | h1821
  · exact block_1796_1820 n h1796 (Nat.lt_succ_iff.mp h1821)
  rcases Nat.lt_or_ge n 1846 with h1846 | h1846
  · exact block_1821_1845 n h1821 (Nat.lt_succ_iff.mp h1846)
  rcases Nat.lt_or_ge n 1871 with h1871 | h1871
  · exact block_1846_1870 n h1846 (Nat.lt_succ_iff.mp h1871)
  rcases Nat.lt_or_ge n 1896 with h1896 | h1896
  · exact block_1871_1895 n h1871 (Nat.lt_succ_iff.mp h1896)
  exact block_1896_1920 n h1896 hN

def H1 : Prop := ∀ n : ℕ, 1770 < n → n ≤ 1920 → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

def H2 : Prop := ∀ n : ℕ, 1920 < n → ∃ a b c d : ℕ, n = a * (a + 1) / 2 + b * (b + 1) / 2 + 2 ^ c * 5 ^ (3 * d)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1771 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1920
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a308621_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
