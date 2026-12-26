import OMAReductions.R_oeis_a236968_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a236968.R1.H2.R1.H2.R1.H2.R1 at n = 1951 (cases in [1802, 1951]). -/

namespace OMA.R_oeis_a236968_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1802 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1802 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1803 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1803 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1780, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1804 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1804 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1803, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1805 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1805 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1782, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1806 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1806 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1807 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1807 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1800, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1808 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1808 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1809 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1809 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1802, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1810 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1810 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1805, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1811 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1811 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1806, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1812 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1812 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1813 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1813 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1812, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1814 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1814 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1809, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1815 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1815 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1814, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1816 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1816 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1815, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1817 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1817 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1810, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1818 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1818 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1815, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1819 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1819 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1818, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1820 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1820 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1819, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1821 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1821 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1820, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1822 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1822 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1823 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1823 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1822, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1824 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1824 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1823, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1825 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1825 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1824, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1826 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1826 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1827 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1827 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1826, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1828 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1828 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1829 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1829 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1826, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1830 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1830 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1831 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1831 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1808, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1832 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1832 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1833 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1833 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1826, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1834 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1834 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1817, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1835 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1835 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1828, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1836 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1836 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1837 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1837 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1838 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1838 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1833, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1839 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1839 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1838, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1840 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1840 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1841 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1841 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1834, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1842 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1842 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1835, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1843 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1843 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1842, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1844 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1844 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1845 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1845 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1840, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1846 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1846 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1847 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1847 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1842, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1848 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1848 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1847, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1849 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1849 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1842, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1850 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1850 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1827, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1851 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1851 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1834, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1852 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1852 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1845, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1853 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1853 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1836, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1854 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1854 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1855 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1855 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1854, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1856 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1856 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1855, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1857 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1857 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1852, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1858 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1858 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1859 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1859 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1858, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1860 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1860 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1835, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1861 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1861 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1854, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1862 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1862 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1861, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1863 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1863 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1862, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1864 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1864 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1865 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1865 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1864, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1866 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1866 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1865, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1867 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1867 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1862, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1868 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1868 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1869 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1869 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1852, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1870 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1870 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1865, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1871 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1871 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1870, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1872 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1872 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1873 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1873 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1872, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1874 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1874 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1873, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1875 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1875 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1874, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1876 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1876 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1877 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1877 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1870, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1878 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1878 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1877, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1879 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1879 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1874, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1880 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1880 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1879, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1881 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1881 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1876, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1882 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1882 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1859, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1883 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1883 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1882, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1884 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1884 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1885 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1885 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1878, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1886 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1886 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨95, 1791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1887 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1887 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1886, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1888 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1888 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1889 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1889 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1888, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1890 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1890 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1891 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1891 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1890, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1892 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1892 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1893 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1893 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1886, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1894 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1894 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨103, 1791, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1895 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1895 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1894, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1896 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1896 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨45, 1851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1897 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1897 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1890, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1898 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1898 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1899 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1899 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨33, 1866, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1900 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1900 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨135, 1765, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1901 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1901 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1894, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1902 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1902 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1903 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1903 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1896, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1904 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1904 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1903, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1905 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1905 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1904, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1906 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1906 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1905, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1907 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1907 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1906, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1908 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1908 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1909 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1909 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1904, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1910 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1910 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1905, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1911 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1911 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1910, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1912 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1912 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1913 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1913 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1912, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1914 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1914 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1915 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1915 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1908, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1916 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1916 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1917 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1917 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1914, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1918 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1918 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨3, 1915, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1919 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1919 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1896, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1920 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1920 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1919, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1921 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1921 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1898, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1922 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1922 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1923 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1923 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1924 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1924 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨87, 1837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1925 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1925 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1918, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1926 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1926 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1925, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1927 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1927 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨77, 1850, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1928 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1928 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1905, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1929 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1929 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1922, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1930 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1930 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨25, 1905, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1931 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1931 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1930, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1932 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1932 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1933 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1933 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1926, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1934 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1934 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1933, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1935 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1935 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1934, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1936 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1936 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1935, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1937 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1937 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1936, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1938 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1938 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1939 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1939 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1938, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1940 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1940 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1941 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1941 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1940, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1942 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1942 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1925, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1943 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1943 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1942, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1944 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1944 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨7, 1937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1945 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1945 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1940, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1946 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1946 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1945, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1947 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1947 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1946, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1948 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1948 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨23, 1925, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1949 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1949 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨5, 1944, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1950 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1950 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨1, 1949, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩
private theorem exists_1951 : ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = 1951 ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime :=
  ⟨17, 1934, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by set_option maxRecDepth 100000 in decide⟩

private theorem block_1802_1826 (n : ℕ) (hlo : 1802 ≤ n) (hhi : n ≤ 1826) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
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
  · exact exists_1826
private theorem block_1827_1851 (n : ℕ) (hlo : 1827 ≤ n) (hhi : n ≤ 1851) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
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
  · exact exists_1851
private theorem block_1852_1876 (n : ℕ) (hlo : 1852 ≤ n) (hhi : n ≤ 1876) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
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
  · exact exists_1876
private theorem block_1877_1901 (n : ℕ) (hlo : 1877 ≤ n) (hhi : n ≤ 1901) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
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
  · exact exists_1901
private theorem block_1902_1926 (n : ℕ) (hlo : 1902 ≤ n) (hhi : n ≤ 1926) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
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
  · exact exists_1922
  · exact exists_1923
  · exact exists_1924
  · exact exists_1925
  · exact exists_1926
private theorem block_1927_1951 (n : ℕ) (hlo : 1927 ≤ n) (hhi : n ≤ 1951) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  interval_cases n
  · exact exists_1927
  · exact exists_1928
  · exact exists_1929
  · exact exists_1930
  · exact exists_1931
  · exact exists_1932
  · exact exists_1933
  · exact exists_1934
  · exact exists_1935
  · exact exists_1936
  · exact exists_1937
  · exact exists_1938
  · exact exists_1939
  · exact exists_1940
  · exact exists_1941
  · exact exists_1942
  · exact exists_1943
  · exact exists_1944
  · exact exists_1945
  · exact exists_1946
  · exact exists_1947
  · exact exists_1948
  · exact exists_1949
  · exact exists_1950
  · exact exists_1951

private theorem of_range (n : ℕ) (hlo : 1802 ≤ n) (hN : n ≤ 1951) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime := by
  rcases Nat.lt_or_ge n 1827 with h1827 | h1827
  · exact block_1802_1826 n hlo (Nat.lt_succ_iff.mp h1827)
  rcases Nat.lt_or_ge n 1852 with h1852 | h1852
  · exact block_1827_1851 n h1827 (Nat.lt_succ_iff.mp h1852)
  rcases Nat.lt_or_ge n 1877 with h1877 | h1877
  · exact block_1852_1876 n h1852 (Nat.lt_succ_iff.mp h1877)
  rcases Nat.lt_or_ge n 1902 with h1902 | h1902
  · exact block_1877_1901 n h1877 (Nat.lt_succ_iff.mp h1902)
  rcases Nat.lt_or_ge n 1927 with h1927 | h1927
  · exact block_1902_1926 n h1902 (Nat.lt_succ_iff.mp h1927)
  exact block_1927_1951 n h1927 hN

def H1 : Prop := ∀ n : ℕ, 1801 < n → n ≤ 1951 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime

def H2 : Prop := ∀ n : ℕ, 1951 < n → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ k + m = n ∧ (6 * k - 1).Prime ∧ (6 * k + 1).Prime ∧ (k + Nat.totient m).Prime

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1802 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a236968_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1951
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a236968_R1_H2_R1_H2_R1_H2_R1_H2_R1
