import OMAReductions.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a185145.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1936 (cases in [1787, 1936]). -/

namespace OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1787 (h1n : 1 ≤ 1787) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1787 * s - 1).Prime ∧ (1787 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 (h1n : 1 ≤ 1788) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1788 * s - 1).Prime ∧ (1788 * s + 1).Prime := by
  exact ⟨1050, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1789 (h1n : 1 ≤ 1789) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1789 * s - 1).Prime ∧ (1789 * s + 1).Prime := by
  exact ⟨570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 (h1n : 1 ≤ 1790) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1790 * s - 1).Prime ∧ (1790 * s + 1).Prime := by
  exact ⟨2970, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1791 (h1n : 1 ≤ 1791) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1791 * s - 1).Prime ∧ (1791 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 (h1n : 1 ≤ 1792) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1792 * s - 1).Prime ∧ (1792 * s + 1).Prime := by
  exact ⟨3120, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1793 (h1n : 1 ≤ 1793) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1793 * s - 1).Prime ∧ (1793 * s + 1).Prime := by
  exact ⟨1950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 (h1n : 1 ≤ 1794) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1794 * s - 1).Prime ∧ (1794 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1795 (h1n : 1 ≤ 1795) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1795 * s - 1).Prime ∧ (1795 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 (h1n : 1 ≤ 1796) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1796 * s - 1).Prime ∧ (1796 * s + 1).Prime := by
  exact ⟨570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1797 (h1n : 1 ≤ 1797) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1797 * s - 1).Prime ∧ (1797 * s + 1).Prime := by
  exact ⟨2550, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 (h1n : 1 ≤ 1798) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1798 * s - 1).Prime ∧ (1798 * s + 1).Prime := by
  exact ⟨1620, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1799 (h1n : 1 ≤ 1799) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1799 * s - 1).Prime ∧ (1799 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 (h1n : 1 ≤ 1800) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1800 * s - 1).Prime ∧ (1800 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1801 (h1n : 1 ≤ 1801) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1801 * s - 1).Prime ∧ (1801 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 (h1n : 1 ≤ 1802) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1802 * s - 1).Prime ∧ (1802 * s + 1).Prime := by
  exact ⟨11550, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1803 (h1n : 1 ≤ 1803) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1803 * s - 1).Prime ∧ (1803 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 (h1n : 1 ≤ 1804) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1804 * s - 1).Prime ∧ (1804 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1805 (h1n : 1 ≤ 1805) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1805 * s - 1).Prime ∧ (1805 * s + 1).Prime := by
  exact ⟨192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 (h1n : 1 ≤ 1806) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1806 * s - 1).Prime ∧ (1806 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1807 (h1n : 1 ≤ 1807) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1807 * s - 1).Prime ∧ (1807 * s + 1).Prime := by
  exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 (h1n : 1 ≤ 1808) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1808 * s - 1).Prime ∧ (1808 * s + 1).Prime := by
  exact ⟨1230, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1809 (h1n : 1 ≤ 1809) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1809 * s - 1).Prime ∧ (1809 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 (h1n : 1 ≤ 1810) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1810 * s - 1).Prime ∧ (1810 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1811 (h1n : 1 ≤ 1811) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1811 * s - 1).Prime ∧ (1811 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 (h1n : 1 ≤ 1812) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1812 * s - 1).Prime ∧ (1812 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1813 (h1n : 1 ≤ 1813) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1813 * s - 1).Prime ∧ (1813 * s + 1).Prime := by
  exact ⟨2970, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 (h1n : 1 ≤ 1814) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1814 * s - 1).Prime ∧ (1814 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1815 (h1n : 1 ≤ 1815) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1815 * s - 1).Prime ∧ (1815 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 (h1n : 1 ≤ 1816) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1816 * s - 1).Prime ∧ (1816 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1817 (h1n : 1 ≤ 1817) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1817 * s - 1).Prime ∧ (1817 * s + 1).Prime := by
  exact ⟨1620, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 (h1n : 1 ≤ 1818) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1818 * s - 1).Prime ∧ (1818 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1819 (h1n : 1 ≤ 1819) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1819 * s - 1).Prime ∧ (1819 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 (h1n : 1 ≤ 1820) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1820 * s - 1).Prime ∧ (1820 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1821 (h1n : 1 ≤ 1821) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1821 * s - 1).Prime ∧ (1821 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 (h1n : 1 ≤ 1822) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1822 * s - 1).Prime ∧ (1822 * s + 1).Prime := by
  exact ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1823 (h1n : 1 ≤ 1823) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1823 * s - 1).Prime ∧ (1823 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 (h1n : 1 ≤ 1824) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1824 * s - 1).Prime ∧ (1824 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1825 (h1n : 1 ≤ 1825) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1825 * s - 1).Prime ∧ (1825 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 (h1n : 1 ≤ 1826) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1826 * s - 1).Prime ∧ (1826 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1827 (h1n : 1 ≤ 1827) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1827 * s - 1).Prime ∧ (1827 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 (h1n : 1 ≤ 1828) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1828 * s - 1).Prime ∧ (1828 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1829 (h1n : 1 ≤ 1829) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1829 * s - 1).Prime ∧ (1829 * s + 1).Prime := by
  exact ⟨1092, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 (h1n : 1 ≤ 1830) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1830 * s - 1).Prime ∧ (1830 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1831 (h1n : 1 ≤ 1831) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1831 * s - 1).Prime ∧ (1831 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 (h1n : 1 ≤ 1832) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1832 * s - 1).Prime ∧ (1832 * s + 1).Prime := by
  exact ⟨1020, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1833 (h1n : 1 ≤ 1833) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1833 * s - 1).Prime ∧ (1833 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 (h1n : 1 ≤ 1834) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1834 * s - 1).Prime ∧ (1834 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1835 (h1n : 1 ≤ 1835) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1835 * s - 1).Prime ∧ (1835 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 (h1n : 1 ≤ 1836) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1836 * s - 1).Prime ∧ (1836 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1837 (h1n : 1 ≤ 1837) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1837 * s - 1).Prime ∧ (1837 * s + 1).Prime := by
  exact ⟨3300, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 (h1n : 1 ≤ 1838) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1838 * s - 1).Prime ∧ (1838 * s + 1).Prime := by
  exact ⟨1950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1839 (h1n : 1 ≤ 1839) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1839 * s - 1).Prime ∧ (1839 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 (h1n : 1 ≤ 1840) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1840 * s - 1).Prime ∧ (1840 * s + 1).Prime := by
  exact ⟨432, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1841 (h1n : 1 ≤ 1841) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1841 * s - 1).Prime ∧ (1841 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 (h1n : 1 ≤ 1842) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1842 * s - 1).Prime ∧ (1842 * s + 1).Prime := by
  exact ⟨1020, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1843 (h1n : 1 ≤ 1843) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1843 * s - 1).Prime ∧ (1843 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 (h1n : 1 ≤ 1844) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1844 * s - 1).Prime ∧ (1844 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1845 (h1n : 1 ≤ 1845) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1845 * s - 1).Prime ∧ (1845 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 (h1n : 1 ≤ 1846) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1846 * s - 1).Prime ∧ (1846 * s + 1).Prime := by
  exact ⟨198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1847 (h1n : 1 ≤ 1847) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1847 * s - 1).Prime ∧ (1847 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 (h1n : 1 ≤ 1848) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1848 * s - 1).Prime ∧ (1848 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1849 (h1n : 1 ≤ 1849) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1849 * s - 1).Prime ∧ (1849 * s + 1).Prime := by
  exact ⟨192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 (h1n : 1 ≤ 1850) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1850 * s - 1).Prime ∧ (1850 * s + 1).Prime := by
  exact ⟨240, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1851 (h1n : 1 ≤ 1851) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1851 * s - 1).Prime ∧ (1851 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 (h1n : 1 ≤ 1852) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1852 * s - 1).Prime ∧ (1852 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1853 (h1n : 1 ≤ 1853) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1853 * s - 1).Prime ∧ (1853 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1854 (h1n : 1 ≤ 1854) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1854 * s - 1).Prime ∧ (1854 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1855 (h1n : 1 ≤ 1855) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1855 * s - 1).Prime ∧ (1855 * s + 1).Prime := by
  exact ⟨462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 (h1n : 1 ≤ 1856) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1856 * s - 1).Prime ∧ (1856 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1857 (h1n : 1 ≤ 1857) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1857 * s - 1).Prime ∧ (1857 * s + 1).Prime := by
  exact ⟨6960, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 (h1n : 1 ≤ 1858) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1858 * s - 1).Prime ∧ (1858 * s + 1).Prime := by
  exact ⟨570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1859 (h1n : 1 ≤ 1859) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1859 * s - 1).Prime ∧ (1859 * s + 1).Prime := by
  exact ⟨102, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 (h1n : 1 ≤ 1860) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1860 * s - 1).Prime ∧ (1860 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1861 (h1n : 1 ≤ 1861) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1861 * s - 1).Prime ∧ (1861 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 (h1n : 1 ≤ 1862) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1862 * s - 1).Prime ∧ (1862 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1863 (h1n : 1 ≤ 1863) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1863 * s - 1).Prime ∧ (1863 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1864 (h1n : 1 ≤ 1864) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1864 * s - 1).Prime ∧ (1864 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1865 (h1n : 1 ≤ 1865) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1865 * s - 1).Prime ∧ (1865 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 (h1n : 1 ≤ 1866) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1866 * s - 1).Prime ∧ (1866 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1867 (h1n : 1 ≤ 1867) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1867 * s - 1).Prime ∧ (1867 * s + 1).Prime := by
  exact ⟨3540, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1868 (h1n : 1 ≤ 1868) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1868 * s - 1).Prime ∧ (1868 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1869 (h1n : 1 ≤ 1869) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1869 * s - 1).Prime ∧ (1869 * s + 1).Prime := by
  exact ⟨432, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1870 (h1n : 1 ≤ 1870) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1870 * s - 1).Prime ∧ (1870 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1871 (h1n : 1 ≤ 1871) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1871 * s - 1).Prime ∧ (1871 * s + 1).Prime := by
  exact ⟨1608, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1872 (h1n : 1 ≤ 1872) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1872 * s - 1).Prime ∧ (1872 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1873 (h1n : 1 ≤ 1873) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1873 * s - 1).Prime ∧ (1873 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1874 (h1n : 1 ≤ 1874) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1874 * s - 1).Prime ∧ (1874 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1875 (h1n : 1 ≤ 1875) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1875 * s - 1).Prime ∧ (1875 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1876 (h1n : 1 ≤ 1876) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1876 * s - 1).Prime ∧ (1876 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1877 (h1n : 1 ≤ 1877) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1877 * s - 1).Prime ∧ (1877 * s + 1).Prime := by
  exact ⟨150, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1878 (h1n : 1 ≤ 1878) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1878 * s - 1).Prime ∧ (1878 * s + 1).Prime := by
  exact ⟨7560, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1879 (h1n : 1 ≤ 1879) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1879 * s - 1).Prime ∧ (1879 * s + 1).Prime := by
  exact ⟨108, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1880 (h1n : 1 ≤ 1880) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1880 * s - 1).Prime ∧ (1880 * s + 1).Prime := by
  exact ⟨462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1881 (h1n : 1 ≤ 1881) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1881 * s - 1).Prime ∧ (1881 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1882 (h1n : 1 ≤ 1882) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1882 * s - 1).Prime ∧ (1882 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1883 (h1n : 1 ≤ 1883) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1883 * s - 1).Prime ∧ (1883 * s + 1).Prime := by
  exact ⟨1950, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1884 (h1n : 1 ≤ 1884) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1884 * s - 1).Prime ∧ (1884 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1885 (h1n : 1 ≤ 1885) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1885 * s - 1).Prime ∧ (1885 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1886 (h1n : 1 ≤ 1886) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1886 * s - 1).Prime ∧ (1886 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1887 (h1n : 1 ≤ 1887) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1887 * s - 1).Prime ∧ (1887 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1888 (h1n : 1 ≤ 1888) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1888 * s - 1).Prime ∧ (1888 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1889 (h1n : 1 ≤ 1889) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1889 * s - 1).Prime ∧ (1889 * s + 1).Prime := by
  exact ⟨1482, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1890 (h1n : 1 ≤ 1890) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1890 * s - 1).Prime ∧ (1890 * s + 1).Prime := by
  exact ⟨4, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1891 (h1n : 1 ≤ 1891) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1891 * s - 1).Prime ∧ (1891 * s + 1).Prime := by
  exact ⟨282, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1892 (h1n : 1 ≤ 1892) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1892 * s - 1).Prime ∧ (1892 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1893 (h1n : 1 ≤ 1893) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1893 * s - 1).Prime ∧ (1893 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1894 (h1n : 1 ≤ 1894) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1894 * s - 1).Prime ∧ (1894 * s + 1).Prime := by
  exact ⟨228, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1895 (h1n : 1 ≤ 1895) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1895 * s - 1).Prime ∧ (1895 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1896 (h1n : 1 ≤ 1896) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1896 * s - 1).Prime ∧ (1896 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1897 (h1n : 1 ≤ 1897) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1897 * s - 1).Prime ∧ (1897 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1898 (h1n : 1 ≤ 1898) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1898 * s - 1).Prime ∧ (1898 * s + 1).Prime := by
  exact ⟨4020, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1899 (h1n : 1 ≤ 1899) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1899 * s - 1).Prime ∧ (1899 * s + 1).Prime := by
  exact ⟨198, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1900 (h1n : 1 ≤ 1900) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1900 * s - 1).Prime ∧ (1900 * s + 1).Prime := by
  exact ⟨270, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1901 (h1n : 1 ≤ 1901) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1901 * s - 1).Prime ∧ (1901 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1902 (h1n : 1 ≤ 1902) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1902 * s - 1).Prime ∧ (1902 * s + 1).Prime := by
  exact ⟨810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1903 (h1n : 1 ≤ 1903) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1903 * s - 1).Prime ∧ (1903 * s + 1).Prime := by
  exact ⟨810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1904 (h1n : 1 ≤ 1904) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1904 * s - 1).Prime ∧ (1904 * s + 1).Prime := by
  exact ⟨72, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1905 (h1n : 1 ≤ 1905) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1905 * s - 1).Prime ∧ (1905 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1906 (h1n : 1 ≤ 1906) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1906 * s - 1).Prime ∧ (1906 * s + 1).Prime := by
  exact ⟨420, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1907 (h1n : 1 ≤ 1907) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1907 * s - 1).Prime ∧ (1907 * s + 1).Prime := by
  exact ⟨570, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1908 (h1n : 1 ≤ 1908) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1908 * s - 1).Prime ∧ (1908 * s + 1).Prime := by
  exact ⟨1320, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1909 (h1n : 1 ≤ 1909) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1909 * s - 1).Prime ∧ (1909 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1910 (h1n : 1 ≤ 1910) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1910 * s - 1).Prime ∧ (1910 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1911 (h1n : 1 ≤ 1911) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1911 * s - 1).Prime ∧ (1911 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1912 (h1n : 1 ≤ 1912) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1912 * s - 1).Prime ∧ (1912 * s + 1).Prime := by
  exact ⟨810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1913 (h1n : 1 ≤ 1913) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1913 * s - 1).Prime ∧ (1913 * s + 1).Prime := by
  exact ⟨810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1914 (h1n : 1 ≤ 1914) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1914 * s - 1).Prime ∧ (1914 * s + 1).Prime := by
  exact ⟨462, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1915 (h1n : 1 ≤ 1915) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1915 * s - 1).Prime ∧ (1915 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1916 (h1n : 1 ≤ 1916) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1916 * s - 1).Prime ∧ (1916 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1917 (h1n : 1 ≤ 1917) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1917 * s - 1).Prime ∧ (1917 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1918 (h1n : 1 ≤ 1918) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1918 * s - 1).Prime ∧ (1918 * s + 1).Prime := by
  exact ⟨2730, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1919 (h1n : 1 ≤ 1919) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1919 * s - 1).Prime ∧ (1919 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1920 (h1n : 1 ≤ 1920) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1920 * s - 1).Prime ∧ (1920 * s + 1).Prime := by
  exact ⟨12, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1921 (h1n : 1 ≤ 1921) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1921 * s - 1).Prime ∧ (1921 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1922 (h1n : 1 ≤ 1922) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1922 * s - 1).Prime ∧ (1922 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1923 (h1n : 1 ≤ 1923) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1923 * s - 1).Prime ∧ (1923 * s + 1).Prime := by
  exact ⟨180, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1924 (h1n : 1 ≤ 1924) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1924 * s - 1).Prime ∧ (1924 * s + 1).Prime := by
  exact ⟨138, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1925 (h1n : 1 ≤ 1925) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1925 * s - 1).Prime ∧ (1925 * s + 1).Prime := by
  exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1926 (h1n : 1 ≤ 1926) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1926 * s - 1).Prime ∧ (1926 * s + 1).Prime := by
  exact ⟨192, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1927 (h1n : 1 ≤ 1927) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1927 * s - 1).Prime ∧ (1927 * s + 1).Prime := by
  exact ⟨5280, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1928 (h1n : 1 ≤ 1928) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1928 * s - 1).Prime ∧ (1928 * s + 1).Prime := by
  exact ⟨2730, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1929 (h1n : 1 ≤ 1929) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1929 * s - 1).Prime ∧ (1929 * s + 1).Prime := by
  exact ⟨42, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1930 (h1n : 1 ≤ 1930) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1930 * s - 1).Prime ∧ (1930 * s + 1).Prime := by
  exact ⟨30, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1931 (h1n : 1 ≤ 1931) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1931 * s - 1).Prime ∧ (1931 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1932 (h1n : 1 ≤ 1932) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1932 * s - 1).Prime ∧ (1932 * s + 1).Prime := by
  exact ⟨600, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1933 (h1n : 1 ≤ 1933) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1933 * s - 1).Prime ∧ (1933 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1934 (h1n : 1 ≤ 1934) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1934 * s - 1).Prime ∧ (1934 * s + 1).Prime := by
  exact ⟨1302, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1935 (h1n : 1 ≤ 1935) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1935 * s - 1).Prime ∧ (1935 * s + 1).Prime := by
  exact ⟨60, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1936 (h1n : 1 ≤ 1936) : ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (1936 * s - 1).Prime ∧ (1936 * s + 1).Prime := by
  exact ⟨18, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1787_1811 (n : ℕ) (hlo : 1787 ≤ n) (hhi : n ≤ 1811) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_1787 h0
  · exact exists_1788 h0
  · exact exists_1789 h0
  · exact exists_1790 h0
  · exact exists_1791 h0
  · exact exists_1792 h0
  · exact exists_1793 h0
  · exact exists_1794 h0
  · exact exists_1795 h0
  · exact exists_1796 h0
  · exact exists_1797 h0
  · exact exists_1798 h0
  · exact exists_1799 h0
  · exact exists_1800 h0
  · exact exists_1801 h0
  · exact exists_1802 h0
  · exact exists_1803 h0
  · exact exists_1804 h0
  · exact exists_1805 h0
  · exact exists_1806 h0
  · exact exists_1807 h0
  · exact exists_1808 h0
  · exact exists_1809 h0
  · exact exists_1810 h0
  · exact exists_1811 h0
private theorem block_1812_1836 (n : ℕ) (hlo : 1812 ≤ n) (hhi : n ≤ 1836) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_1812 h0
  · exact exists_1813 h0
  · exact exists_1814 h0
  · exact exists_1815 h0
  · exact exists_1816 h0
  · exact exists_1817 h0
  · exact exists_1818 h0
  · exact exists_1819 h0
  · exact exists_1820 h0
  · exact exists_1821 h0
  · exact exists_1822 h0
  · exact exists_1823 h0
  · exact exists_1824 h0
  · exact exists_1825 h0
  · exact exists_1826 h0
  · exact exists_1827 h0
  · exact exists_1828 h0
  · exact exists_1829 h0
  · exact exists_1830 h0
  · exact exists_1831 h0
  · exact exists_1832 h0
  · exact exists_1833 h0
  · exact exists_1834 h0
  · exact exists_1835 h0
  · exact exists_1836 h0
private theorem block_1837_1861 (n : ℕ) (hlo : 1837 ≤ n) (hhi : n ≤ 1861) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_1837 h0
  · exact exists_1838 h0
  · exact exists_1839 h0
  · exact exists_1840 h0
  · exact exists_1841 h0
  · exact exists_1842 h0
  · exact exists_1843 h0
  · exact exists_1844 h0
  · exact exists_1845 h0
  · exact exists_1846 h0
  · exact exists_1847 h0
  · exact exists_1848 h0
  · exact exists_1849 h0
  · exact exists_1850 h0
  · exact exists_1851 h0
  · exact exists_1852 h0
  · exact exists_1853 h0
  · exact exists_1854 h0
  · exact exists_1855 h0
  · exact exists_1856 h0
  · exact exists_1857 h0
  · exact exists_1858 h0
  · exact exists_1859 h0
  · exact exists_1860 h0
  · exact exists_1861 h0
private theorem block_1862_1886 (n : ℕ) (hlo : 1862 ≤ n) (hhi : n ≤ 1886) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_1862 h0
  · exact exists_1863 h0
  · exact exists_1864 h0
  · exact exists_1865 h0
  · exact exists_1866 h0
  · exact exists_1867 h0
  · exact exists_1868 h0
  · exact exists_1869 h0
  · exact exists_1870 h0
  · exact exists_1871 h0
  · exact exists_1872 h0
  · exact exists_1873 h0
  · exact exists_1874 h0
  · exact exists_1875 h0
  · exact exists_1876 h0
  · exact exists_1877 h0
  · exact exists_1878 h0
  · exact exists_1879 h0
  · exact exists_1880 h0
  · exact exists_1881 h0
  · exact exists_1882 h0
  · exact exists_1883 h0
  · exact exists_1884 h0
  · exact exists_1885 h0
  · exact exists_1886 h0
private theorem block_1887_1911 (n : ℕ) (hlo : 1887 ≤ n) (hhi : n ≤ 1911) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_1887 h0
  · exact exists_1888 h0
  · exact exists_1889 h0
  · exact exists_1890 h0
  · exact exists_1891 h0
  · exact exists_1892 h0
  · exact exists_1893 h0
  · exact exists_1894 h0
  · exact exists_1895 h0
  · exact exists_1896 h0
  · exact exists_1897 h0
  · exact exists_1898 h0
  · exact exists_1899 h0
  · exact exists_1900 h0
  · exact exists_1901 h0
  · exact exists_1902 h0
  · exact exists_1903 h0
  · exact exists_1904 h0
  · exact exists_1905 h0
  · exact exists_1906 h0
  · exact exists_1907 h0
  · exact exists_1908 h0
  · exact exists_1909 h0
  · exact exists_1910 h0
  · exact exists_1911 h0
private theorem block_1912_1936 (n : ℕ) (hlo : 1912 ≤ n) (hhi : n ≤ 1936) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  interval_cases n
  · exact exists_1912 h0
  · exact exists_1913 h0
  · exact exists_1914 h0
  · exact exists_1915 h0
  · exact exists_1916 h0
  · exact exists_1917 h0
  · exact exists_1918 h0
  · exact exists_1919 h0
  · exact exists_1920 h0
  · exact exists_1921 h0
  · exact exists_1922 h0
  · exact exists_1923 h0
  · exact exists_1924 h0
  · exact exists_1925 h0
  · exact exists_1926 h0
  · exact exists_1927 h0
  · exact exists_1928 h0
  · exact exists_1929 h0
  · exact exists_1930 h0
  · exact exists_1931 h0
  · exact exists_1932 h0
  · exact exists_1933 h0
  · exact exists_1934 h0
  · exact exists_1935 h0
  · exact exists_1936 h0

private theorem of_range (n : ℕ) (hlo : 1787 ≤ n) (hN : n ≤ 1936) (h0 : 1 ≤ n) :
    ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime := by
  rcases Nat.lt_or_ge n 1812 with h1812 | h1812
  · exact block_1787_1811 n hlo (Nat.lt_succ_iff.mp h1812) h0
  rcases Nat.lt_or_ge n 1837 with h1837 | h1837
  · exact block_1812_1836 n h1812 (Nat.lt_succ_iff.mp h1837) h0
  rcases Nat.lt_or_ge n 1862 with h1862 | h1862
  · exact block_1837_1861 n h1837 (Nat.lt_succ_iff.mp h1862) h0
  rcases Nat.lt_or_ge n 1887 with h1887 | h1887
  · exact block_1862_1886 n h1862 (Nat.lt_succ_iff.mp h1887) h0
  rcases Nat.lt_or_ge n 1912 with h1912 | h1912
  · exact block_1887_1911 n h1887 (Nat.lt_succ_iff.mp h1912) h0
  exact block_1912_1936 n h1912 hN h0

def H1 : Prop := ∀ n : ℕ, 1786 < n → n ≤ 1936 → 1 ≤ n → ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

def H2 : Prop := ∀ n : ℕ, 1936 < n → 1 ≤ n → ∃ s : ℕ, (s - 1).Prime ∧ (s + 1).Prime ∧ (n * s - 1).Prime ∧ (n * s + 1).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1787 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1936
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a185145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
