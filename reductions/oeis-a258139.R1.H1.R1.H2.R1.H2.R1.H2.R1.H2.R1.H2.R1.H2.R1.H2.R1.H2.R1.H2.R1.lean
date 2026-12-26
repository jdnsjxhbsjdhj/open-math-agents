import OMAReductions.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a258139.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1900 (cases in [1751, 1900]). -/

namespace OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1751 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1751 + r :=
  ⟨0, 2, 1747, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1752 + r :=
  ⟨0, 13, 1583, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1753 + r :=
  ⟨1, 41, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1754 + r :=
  ⟨0, 41, 73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1755 + r :=
  ⟨1, 3, 1747, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1756 + r :=
  ⟨0, 3, 1747, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1757 + r :=
  ⟨0, 2, 1753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1758 + r :=
  ⟨0, 5, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1759 + r :=
  ⟨1, 17, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1760 + r :=
  ⟨0, 17, 1471, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1761 + r :=
  ⟨1, 3, 1753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1762 + r :=
  ⟨0, 3, 1753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1763 + r :=
  ⟨0, 2, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1764 + r :=
  ⟨0, 41, 83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1765 + r :=
  ⟨1, 5, 1741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1766 + r :=
  ⟨0, 5, 1741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1767 + r :=
  ⟨1, 3, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1768 + r :=
  ⟨0, 3, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1769 + r :=
  ⟨1, 7, 1721, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1770 + r :=
  ⟨0, 7, 1721, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1771 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1771 + r :=
  ⟨1, 5, 1747, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1772 + r :=
  ⟨0, 5, 1747, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1773 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1773 + r :=
  ⟨3, 13, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1774 + r :=
  ⟨2, 13, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1775 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1775 + r :=
  ⟨1, 13, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1776 + r :=
  ⟨0, 13, 1607, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1777 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1777 + r :=
  ⟨1, 5, 1753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1778 + r :=
  ⟨0, 5, 1753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1779 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1779 + r :=
  ⟨2, 2, 1777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1780 + r :=
  ⟨1, 2, 1777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1781 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1781 + r :=
  ⟨0, 2, 1777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1782 + r :=
  ⟨0, 7, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1783 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1783 + r :=
  ⟨1, 5, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1784 + r :=
  ⟨0, 5, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1785 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1785 + r :=
  ⟨1, 3, 1777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1786 + r :=
  ⟨0, 3, 1777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1787 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1787 + r :=
  ⟨0, 2, 1783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1788 + r :=
  ⟨0, 11, 1667, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1789 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1789 + r :=
  ⟨1, 7, 1741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1790 + r :=
  ⟨0, 7, 1741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1791 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1791 + r :=
  ⟨0, 2, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1792 + r :=
  ⟨0, 3, 1783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1793 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1793 + r :=
  ⟨0, 2, 1789, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1794 + r :=
  ⟨0, 19, 1433, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1795 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1795 + r :=
  ⟨1, 3, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1796 + r :=
  ⟨0, 3, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1797 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1797 + r :=
  ⟨1, 3, 1789, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1798 + r :=
  ⟨0, 3, 1789, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1799 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1799 + r :=
  ⟨1, 17, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1800 + r :=
  ⟨0, 17, 1511, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1801 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1801 + r :=
  ⟨1, 5, 1777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1802 + r :=
  ⟨0, 5, 1777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1803 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1803 + r :=
  ⟨2, 2, 1801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1804 + r :=
  ⟨1, 2, 1801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1805 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1805 + r :=
  ⟨0, 2, 1801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1806 + r :=
  ⟨0, 13, 1637, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1807 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1807 + r :=
  ⟨1, 5, 1783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1808 + r :=
  ⟨0, 5, 1783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1809 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1809 + r :=
  ⟨1, 3, 1801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1810 + r :=
  ⟨0, 3, 1801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1811 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1811 + r :=
  ⟨1, 5, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1812 + r :=
  ⟨0, 5, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1813 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1813 + r :=
  ⟨1, 5, 1789, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1814 + r :=
  ⟨0, 5, 1789, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1815 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1815 + r :=
  ⟨0, 2, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1816 + r :=
  ⟨2, 11, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1817 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1817 + r :=
  ⟨1, 11, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1818 + r :=
  ⟨0, 11, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1819 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1819 + r :=
  ⟨1, 3, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1820 + r :=
  ⟨0, 3, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1821 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1821 + r :=
  ⟨3, 29, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1822 + r :=
  ⟨2, 29, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1823 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1823 + r :=
  ⟨1, 29, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1824 + r :=
  ⟨0, 29, 983, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1825 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1825 + r :=
  ⟨1, 5, 1801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1826 + r :=
  ⟨0, 5, 1801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1827 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1827 + r :=
  ⟨0, 2, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1828 + r :=
  ⟨2, 11, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1829 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1829 + r :=
  ⟨1, 11, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1830 + r :=
  ⟨0, 11, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1831 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1831 + r :=
  ⟨1, 3, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1832 + r :=
  ⟨0, 3, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1833 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1833 + r :=
  ⟨2, 2, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1834 + r :=
  ⟨1, 2, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1835 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1835 + r :=
  ⟨0, 2, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1836 + r :=
  ⟨0, 5, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1837 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1837 + r :=
  ⟨1, 7, 1789, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1838 + r :=
  ⟨0, 7, 1789, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1839 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1839 + r :=
  ⟨1, 3, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1840 + r :=
  ⟨0, 3, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1841 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1841 + r :=
  ⟨1, 11, 1721, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1842 + r :=
  ⟨0, 11, 1721, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1843 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1843 + r :=
  ⟨1, 11, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1844 + r :=
  ⟨0, 11, 1723, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1845 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1845 + r :=
  ⟨3, 5, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1846 + r :=
  ⟨2, 5, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1847 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1847 + r :=
  ⟨1, 5, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1848 + r :=
  ⟨0, 5, 1823, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1849 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1849 + r :=
  ⟨1, 7, 1801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1850 + r :=
  ⟨0, 7, 1801, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1851 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1851 + r :=
  ⟨0, 2, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1852 + r :=
  ⟨0, 43, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1853 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1853 + r :=
  ⟨1, 11, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1854 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1854 + r :=
  ⟨0, 11, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1855 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1855 + r :=
  ⟨1, 3, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1856 + r :=
  ⟨0, 3, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1857 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1857 + r :=
  ⟨3, 7, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1858 + r :=
  ⟨2, 7, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1859 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1859 + r :=
  ⟨1, 7, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1860 + r :=
  ⟨0, 7, 1811, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1861 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1861 + r :=
  ⟨1, 11, 1741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1862 + r :=
  ⟨0, 11, 1741, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1863 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1863 + r :=
  ⟨2, 2, 1861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1864 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1864 + r :=
  ⟨1, 2, 1861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1865 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1865 + r :=
  ⟨0, 2, 1861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1866 + r :=
  ⟨0, 13, 1697, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1867 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1867 + r :=
  ⟨1, 11, 1747, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1868 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1868 + r :=
  ⟨0, 11, 1747, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1869 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1869 + r :=
  ⟨1, 3, 1861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1870 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1870 + r :=
  ⟨0, 3, 1861, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1871 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1871 + r :=
  ⟨0, 2, 1867, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1872 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1872 + r :=
  ⟨0, 5, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1873 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1873 + r :=
  ⟨1, 11, 1753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1874 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1874 + r :=
  ⟨0, 11, 1753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1875 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1875 + r :=
  ⟨0, 2, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1876 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1876 + r :=
  ⟨0, 3, 1867, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1877 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1877 + r :=
  ⟨0, 2, 1873, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1878 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1878 + r :=
  ⟨0, 13, 1709, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1879 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1879 + r :=
  ⟨1, 3, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1880 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1880 + r :=
  ⟨0, 3, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1881 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1881 + r :=
  ⟨0, 2, 1877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1882 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1882 + r :=
  ⟨0, 3, 1873, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1883 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1883 + r :=
  ⟨0, 2, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1884 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1884 + r :=
  ⟨0, 19, 1523, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1885 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1885 + r :=
  ⟨1, 3, 1877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1886 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1886 + r :=
  ⟨0, 3, 1877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1887 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1887 + r :=
  ⟨1, 3, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1888 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1888 + r :=
  ⟨0, 3, 1879, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1889 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1889 + r :=
  ⟨1, 13, 1721, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1890 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1890 + r :=
  ⟨0, 13, 1721, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1891 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1891 + r :=
  ⟨1, 5, 1867, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1892 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1892 + r :=
  ⟨0, 5, 1867, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1893 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1893 + r :=
  ⟨0, 2, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1894 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1894 + r :=
  ⟨2, 5, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1895 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1895 + r :=
  ⟨1, 5, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1896 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1896 + r :=
  ⟨0, 5, 1871, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1897 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1897 + r :=
  ⟨1, 3, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1898 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1898 + r :=
  ⟨0, 3, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1899 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1899 + r :=
  ⟨3, 5, 1877, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1900 : ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = 1900 + r :=
  ⟨2, 5, 1877, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1751_1775 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1775) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1776_1800 (n : ℕ) (hlo : 1776 ≤ n) (hhi : n ≤ 1800) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1801_1825 (n : ℕ) (hlo : 1801 ≤ n) (hhi : n ≤ 1825) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1826_1850 (n : ℕ) (hlo : 1826 ≤ n) (hhi : n ≤ 1850) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1851_1875 (n : ℕ) (hlo : 1851 ≤ n) (hhi : n ≤ 1875) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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
private theorem block_1876_1900 (n : ℕ) (hlo : 1876 ≤ n) (hhi : n ≤ 1900) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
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

private theorem of_range (n : ℕ) (hlo : 1751 ≤ n) (hN : n ≤ 1900) (h0 : 0 < n) :
    ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r := by
  rcases Nat.lt_or_ge n 1776 with h1776 | h1776
  · exact block_1751_1775 n hlo (Nat.lt_succ_iff.mp h1776) h0
  rcases Nat.lt_or_ge n 1801 with h1801 | h1801
  · exact block_1776_1800 n h1776 (Nat.lt_succ_iff.mp h1801) h0
  rcases Nat.lt_or_ge n 1826 with h1826 | h1826
  · exact block_1801_1825 n h1801 (Nat.lt_succ_iff.mp h1826) h0
  rcases Nat.lt_or_ge n 1851 with h1851 | h1851
  · exact block_1826_1850 n h1826 (Nat.lt_succ_iff.mp h1851) h0
  rcases Nat.lt_or_ge n 1876 with h1876 | h1876
  · exact block_1851_1875 n h1851 (Nat.lt_succ_iff.mp h1876) h0
  exact block_1876_1900 n h1876 hN h0

def H1 : Prop := ∀ n : ℕ, 1750 < n → n ≤ 1900 → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

def H2 : Prop := ∀ n : ℕ, 1900 < n → 0 < n → ∃ r p q : ℕ, r ≤ 5 ∧ p.Prime ∧ q.Prime ∧ p ^ 2 + q = n + r

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a258139_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
