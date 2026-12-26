import OMAReductions.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a303702.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1921 (cases in [1772, 1921]). -/

namespace OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1772 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1772 :=
  ⟨3541, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1773 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1773 :=
  ⟨3541, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1774 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1774 :=
  ⟨3541, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1775 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1775 :=
  ⟨3547, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1776 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1776 :=
  ⟨3547, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1777 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1777 :=
  ⟨3547, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1778 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1778 :=
  ⟨3527, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1779 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1779 :=
  ⟨3547, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1780 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1780 :=
  ⟨3557, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1781 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1781 :=
  ⟨3559, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1782 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1782 :=
  ⟨3559, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1783 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1783 :=
  ⟨3559, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1784 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1784 :=
  ⟨3557, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1785 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1785 :=
  ⟨3559, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1786 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1786 :=
  ⟨3559, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1787 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1787 :=
  ⟨3571, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1788 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1788 :=
  ⟨3571, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1789 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1789 :=
  ⟨3571, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1790 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1790 :=
  ⟨3571, 3, 0, by norm_num, by norm_num⟩
private theorem exists_1791 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1791 :=
  ⟨3571, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1792 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1792 :=
  ⟨3581, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1793 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1793 :=
  ⟨3583, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1794 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1794 :=
  ⟨3583, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1795 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1795 :=
  ⟨3583, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1796 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1796 :=
  ⟨3581, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1797 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1797 :=
  ⟨3583, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1798 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1798 :=
  ⟨3593, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1799 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1799 :=
  ⟨3593, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1800 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1800 :=
  ⟨3571, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1801 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1801 :=
  ⟨3571, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1802 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1802 :=
  ⟨3593, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1803 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1803 :=
  ⟨3361, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1804 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1804 :=
  ⟨3361, 2, 5, by norm_num, by norm_num⟩
private theorem exists_1805 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1805 :=
  ⟨3607, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1806 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1806 :=
  ⟨3607, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1807 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1807 :=
  ⟨3607, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1808 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1808 :=
  ⟨3613, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1809 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1809 :=
  ⟨3613, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1810 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1810 :=
  ⟨3617, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1811 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1811 :=
  ⟨3617, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1812 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1812 :=
  ⟨3613, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1813 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1813 :=
  ⟨3623, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1814 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1814 :=
  ⟨3623, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1815 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1815 :=
  ⟨3547, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1816 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1816 :=
  ⟨3547, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1817 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1817 :=
  ⟨3631, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1818 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1818 :=
  ⟨3631, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1819 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1819 :=
  ⟨3631, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1820 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1820 :=
  ⟨3637, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1821 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1821 :=
  ⟨3637, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1822 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1822 :=
  ⟨3637, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1823 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1823 :=
  ⟨3643, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1824 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1824 :=
  ⟨3643, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1825 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1825 :=
  ⟨3643, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1826 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1826 :=
  ⟨3623, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1827 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1827 :=
  ⟨3643, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1828 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1828 :=
  ⟨3643, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1829 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1829 :=
  ⟨3413, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1830 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1830 :=
  ⟨3631, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1831 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1831 :=
  ⟨3659, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1832 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1832 :=
  ⟨3659, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1833 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1833 :=
  ⟨3637, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1834 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1834 :=
  ⟨3637, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1835 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1835 :=
  ⟨3659, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1836 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1836 :=
  ⟨3643, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1837 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1837 :=
  ⟨3671, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1838 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1838 :=
  ⟨3673, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1839 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1839 :=
  ⟨3673, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1840 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1840 :=
  ⟨3677, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1841 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1841 :=
  ⟨3677, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1842 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1842 :=
  ⟨3673, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1843 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1843 :=
  ⟨3673, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1844 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1844 :=
  ⟨3677, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1845 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1845 :=
  ⟨3607, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1846 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1846 :=
  ⟨3607, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1847 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1847 :=
  ⟨3691, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1848 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1848 :=
  ⟨3691, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1849 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1849 :=
  ⟨3691, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1850 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1850 :=
  ⟨3697, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1851 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1851 :=
  ⟨3697, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1852 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1852 :=
  ⟨3701, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1853 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1853 :=
  ⟨3701, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1854 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1854 :=
  ⟨3697, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1855 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1855 :=
  ⟨3697, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1856 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1856 :=
  ⟨3709, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1857 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1857 :=
  ⟨3709, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1858 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1858 :=
  ⟨3709, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1859 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1859 :=
  ⟨3709, 3, 0, by norm_num, by norm_num⟩
private theorem exists_1860 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1860 :=
  ⟨3709, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1861 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1861 :=
  ⟨3719, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1862 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1862 :=
  ⟨3719, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1863 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1863 :=
  ⟨3697, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1864 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1864 :=
  ⟨3697, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1865 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1865 :=
  ⟨3727, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1866 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1866 :=
  ⟨3727, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1867 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1867 :=
  ⟨3727, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1868 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1868 :=
  ⟨3733, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1869 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1869 :=
  ⟨3733, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1870 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1870 :=
  ⟨3733, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1871 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1871 :=
  ⟨3739, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1872 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1872 :=
  ⟨3739, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1873 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1873 :=
  ⟨3739, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1874 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1874 :=
  ⟨3719, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1875 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1875 :=
  ⟨3739, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1876 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1876 :=
  ⟨3739, 2, 2, by norm_num, by norm_num⟩
private theorem exists_1877 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1877 :=
  ⟨3671, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1878 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1878 :=
  ⟨3727, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1879 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1879 :=
  ⟨3727, 2, 3, by norm_num, by norm_num⟩
private theorem exists_1880 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1880 :=
  ⟨3677, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1881 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1881 :=
  ⟨3733, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1882 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1882 :=
  ⟨3761, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1883 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1883 :=
  ⟨3761, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1884 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1884 :=
  ⟨3739, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1885 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1885 :=
  ⟨3767, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1886 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1886 :=
  ⟨3769, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1887 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1887 :=
  ⟨3769, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1888 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1888 :=
  ⟨3769, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1889 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1889 :=
  ⟨3767, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1890 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1890 :=
  ⟨3769, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1891 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1891 :=
  ⟨3779, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1892 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1892 :=
  ⟨3779, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1893 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1893 :=
  ⟨3541, 1, 5, by norm_num, by norm_num⟩
private theorem exists_1894 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1894 :=
  ⟨3541, 2, 5, by norm_num, by norm_num⟩
private theorem exists_1895 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1895 :=
  ⟨3779, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1896 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1896 :=
  ⟨3709, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1897 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1897 :=
  ⟨3709, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1898 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1898 :=
  ⟨3793, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1899 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1899 :=
  ⟨3793, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1900 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1900 :=
  ⟨3797, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1901 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1901 :=
  ⟨3797, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1902 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1902 :=
  ⟨3793, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1903 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1903 :=
  ⟨3803, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1904 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1904 :=
  ⟨3803, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1905 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1905 :=
  ⟨3727, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1906 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1906 :=
  ⟨3727, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1907 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1907 :=
  ⟨3803, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1908 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1908 :=
  ⟨3733, 1, 4, by norm_num, by norm_num⟩
private theorem exists_1909 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1909 :=
  ⟨3733, 2, 4, by norm_num, by norm_num⟩
private theorem exists_1910 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1910 :=
  ⟨3089, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1911 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1911 :=
  ⟨3793, 1, 3, by norm_num, by norm_num⟩
private theorem exists_1912 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1912 :=
  ⟨3821, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1913 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1913 :=
  ⟨3823, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1914 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1914 :=
  ⟨3823, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1915 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1915 :=
  ⟨3823, 2, 1, by norm_num, by norm_num⟩
private theorem exists_1916 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1916 :=
  ⟨3821, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1917 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1917 :=
  ⟨3823, 1, 2, by norm_num, by norm_num⟩
private theorem exists_1918 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1918 :=
  ⟨3833, 1, 0, by norm_num, by norm_num⟩
private theorem exists_1919 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1919 :=
  ⟨3833, 1, 1, by norm_num, by norm_num⟩
private theorem exists_1920 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1920 :=
  ⟨3109, 1, 6, by norm_num, by norm_num⟩
private theorem exists_1921 : ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * 1921 :=
  ⟨3109, 2, 6, by norm_num, by norm_num⟩

private theorem block_1772_1796 (n : ℕ) (hlo : 1772 ≤ n) (hhi : n ≤ 1796) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1796
private theorem block_1797_1821 (n : ℕ) (hlo : 1797 ≤ n) (hhi : n ≤ 1821) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1821
private theorem block_1822_1846 (n : ℕ) (hlo : 1822 ≤ n) (hhi : n ≤ 1846) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1846
private theorem block_1847_1871 (n : ℕ) (hlo : 1847 ≤ n) (hhi : n ≤ 1871) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1871
private theorem block_1872_1896 (n : ℕ) (hlo : 1872 ≤ n) (hhi : n ≤ 1896) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1896
private theorem block_1897_1921 (n : ℕ) (hlo : 1897 ≤ n) (hhi : n ≤ 1921) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  interval_cases n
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
  · exact exists_1921

private theorem of_range (n : ℕ) (hlo : 1772 ≤ n) (hN : n ≤ 1921) (h0 : 1 < n) :
    ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n := by
  rcases Nat.lt_or_ge n 1797 with h1797 | h1797
  · exact block_1772_1796 n hlo (Nat.lt_succ_iff.mp h1797) h0
  rcases Nat.lt_or_ge n 1822 with h1822 | h1822
  · exact block_1797_1821 n h1797 (Nat.lt_succ_iff.mp h1822) h0
  rcases Nat.lt_or_ge n 1847 with h1847 | h1847
  · exact block_1822_1846 n h1822 (Nat.lt_succ_iff.mp h1847) h0
  rcases Nat.lt_or_ge n 1872 with h1872 | h1872
  · exact block_1847_1871 n h1847 (Nat.lt_succ_iff.mp h1872) h0
  rcases Nat.lt_or_ge n 1897 with h1897 | h1897
  · exact block_1872_1896 n h1872 (Nat.lt_succ_iff.mp h1897) h0
  exact block_1897_1921 n h1897 hN h0

def H1 : Prop := ∀ n : ℕ, 1771 < n → n ≤ 1921 → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

def H2 : Prop := ∀ n : ℕ, 1921 < n → 1 < n → ∃ p k m : ℕ, Nat.Prime p ∧ p + 2 ^ k + 3 ^ m = 2 * n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1772 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1921
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a303702_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
