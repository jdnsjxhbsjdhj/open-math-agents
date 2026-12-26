import OMAReductions.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a171751.R1.H2.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1900 (cases in [1751, 1900]). -/

namespace OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1751 (hm : 1751 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1751 ∧ (1751 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 (hm : 1752 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1752 ∧ (1752 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1753 (hm : 1753 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1753 ∧ (1753 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 (hm : 1754 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1754 ∧ (1754 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1755 (hm : 1755 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1755 ∧ (1755 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 (hm : 1756 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1756 ∧ (1756 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1757 (hm : 1757 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1757 ∧ (1757 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 (hm : 1758 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1758 ∧ (1758 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1759 (hm : 1759 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1759 ∧ (1759 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 (hm : 1760 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1760 ∧ (1760 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1761 (hm : 1761 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1761 ∧ (1761 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 (hm : 1762 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1762 ∧ (1762 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1763 (hm : 1763 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1763 ∧ (1763 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 (hm : 1764 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1764 ∧ (1764 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1765 (hm : 1765 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1765 ∧ (1765 * k + 1).Prime :=
  ⟨18, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 (hm : 1766 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1766 ∧ (1766 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1767 (hm : 1767 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1767 ∧ (1767 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 (hm : 1768 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1768 ∧ (1768 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1769 (hm : 1769 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1769 ∧ (1769 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 (hm : 1770 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1770 ∧ (1770 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1771 (hm : 1771 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1771 ∧ (1771 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 (hm : 1772 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1772 ∧ (1772 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1773 (hm : 1773 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1773 ∧ (1773 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 (hm : 1774 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1774 ∧ (1774 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1775 (hm : 1775 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1775 ∧ (1775 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 (hm : 1776 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1776 ∧ (1776 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1777 (hm : 1777 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1777 ∧ (1777 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 (hm : 1778 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1778 ∧ (1778 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1779 (hm : 1779 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1779 ∧ (1779 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 (hm : 1780 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1780 ∧ (1780 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1781 (hm : 1781 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1781 ∧ (1781 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 (hm : 1782 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1782 ∧ (1782 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1783 (hm : 1783 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1783 ∧ (1783 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 (hm : 1784 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1784 ∧ (1784 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1785 (hm : 1785 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1785 ∧ (1785 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 (hm : 1786 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1786 ∧ (1786 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1787 (hm : 1787 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1787 ∧ (1787 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 (hm : 1788 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1788 ∧ (1788 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1789 (hm : 1789 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1789 ∧ (1789 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 (hm : 1790 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1790 ∧ (1790 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1791 (hm : 1791 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1791 ∧ (1791 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 (hm : 1792 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1792 ∧ (1792 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1793 (hm : 1793 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1793 ∧ (1793 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 (hm : 1794 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1794 ∧ (1794 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1795 (hm : 1795 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1795 ∧ (1795 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 (hm : 1796 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1796 ∧ (1796 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1797 (hm : 1797 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1797 ∧ (1797 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 (hm : 1798 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1798 ∧ (1798 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1799 (hm : 1799 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1799 ∧ (1799 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 (hm : 1800 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1800 ∧ (1800 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1801 (hm : 1801 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1801 ∧ (1801 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 (hm : 1802 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1802 ∧ (1802 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1803 (hm : 1803 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1803 ∧ (1803 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 (hm : 1804 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1804 ∧ (1804 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1805 (hm : 1805 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1805 ∧ (1805 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 (hm : 1806 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1806 ∧ (1806 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1807 (hm : 1807 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1807 ∧ (1807 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 (hm : 1808 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1808 ∧ (1808 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1809 (hm : 1809 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1809 ∧ (1809 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 (hm : 1810 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1810 ∧ (1810 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1811 (hm : 1811 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1811 ∧ (1811 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 (hm : 1812 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1812 ∧ (1812 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1813 (hm : 1813 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1813 ∧ (1813 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 (hm : 1814 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1814 ∧ (1814 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1815 (hm : 1815 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1815 ∧ (1815 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 (hm : 1816 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1816 ∧ (1816 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1817 (hm : 1817 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1817 ∧ (1817 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 (hm : 1818 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1818 ∧ (1818 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1819 (hm : 1819 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1819 ∧ (1819 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 (hm : 1820 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1820 ∧ (1820 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1821 (hm : 1821 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1821 ∧ (1821 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 (hm : 1822 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1822 ∧ (1822 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1823 (hm : 1823 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1823 ∧ (1823 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 (hm : 1824 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1824 ∧ (1824 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1825 (hm : 1825 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1825 ∧ (1825 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 (hm : 1826 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1826 ∧ (1826 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1827 (hm : 1827 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1827 ∧ (1827 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 (hm : 1828 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1828 ∧ (1828 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1829 (hm : 1829 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1829 ∧ (1829 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 (hm : 1830 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1830 ∧ (1830 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1831 (hm : 1831 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1831 ∧ (1831 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 (hm : 1832 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1832 ∧ (1832 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1833 (hm : 1833 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1833 ∧ (1833 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 (hm : 1834 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1834 ∧ (1834 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1835 (hm : 1835 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1835 ∧ (1835 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 (hm : 1836 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1836 ∧ (1836 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1837 (hm : 1837 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1837 ∧ (1837 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 (hm : 1838 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1838 ∧ (1838 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1839 (hm : 1839 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1839 ∧ (1839 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 (hm : 1840 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1840 ∧ (1840 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1841 (hm : 1841 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1841 ∧ (1841 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 (hm : 1842 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1842 ∧ (1842 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1843 (hm : 1843 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1843 ∧ (1843 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 (hm : 1844 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1844 ∧ (1844 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1845 (hm : 1845 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1845 ∧ (1845 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 (hm : 1846 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1846 ∧ (1846 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1847 (hm : 1847 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1847 ∧ (1847 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 (hm : 1848 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1848 ∧ (1848 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1849 (hm : 1849 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1849 ∧ (1849 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 (hm : 1850 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1850 ∧ (1850 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1851 (hm : 1851 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1851 ∧ (1851 * k + 1).Prime :=
  ⟨20, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 (hm : 1852 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1852 ∧ (1852 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1853 (hm : 1853 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1853 ∧ (1853 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1854 (hm : 1854 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1854 ∧ (1854 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1855 (hm : 1855 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1855 ∧ (1855 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 (hm : 1856 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1856 ∧ (1856 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1857 (hm : 1857 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1857 ∧ (1857 * k + 1).Prime :=
  ⟨14, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 (hm : 1858 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1858 ∧ (1858 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1859 (hm : 1859 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1859 ∧ (1859 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 (hm : 1860 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1860 ∧ (1860 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1861 (hm : 1861 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1861 ∧ (1861 * k + 1).Prime :=
  ⟨40, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 (hm : 1862 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1862 ∧ (1862 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1863 (hm : 1863 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1863 ∧ (1863 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1864 (hm : 1864 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1864 ∧ (1864 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1865 (hm : 1865 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1865 ∧ (1865 * k + 1).Prime :=
  ⟨12, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 (hm : 1866 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1866 ∧ (1866 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1867 (hm : 1867 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1867 ∧ (1867 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1868 (hm : 1868 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1868 ∧ (1868 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1869 (hm : 1869 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1869 ∧ (1869 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1870 (hm : 1870 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1870 ∧ (1870 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1871 (hm : 1871 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1871 ∧ (1871 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1872 (hm : 1872 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1872 ∧ (1872 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1873 (hm : 1873 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1873 ∧ (1873 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1874 (hm : 1874 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1874 ∧ (1874 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1875 (hm : 1875 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1875 ∧ (1875 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1876 (hm : 1876 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1876 ∧ (1876 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1877 (hm : 1877 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1877 ∧ (1877 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1878 (hm : 1878 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1878 ∧ (1878 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1879 (hm : 1879 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1879 ∧ (1879 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1880 (hm : 1880 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1880 ∧ (1880 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1881 (hm : 1881 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1881 ∧ (1881 * k + 1).Prime :=
  ⟨6, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1882 (hm : 1882 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1882 ∧ (1882 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1883 (hm : 1883 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1883 ∧ (1883 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1884 (hm : 1884 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1884 ∧ (1884 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1885 (hm : 1885 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1885 ∧ (1885 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1886 (hm : 1886 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1886 ∧ (1886 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1887 (hm : 1887 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1887 ∧ (1887 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1888 (hm : 1888 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1888 ∧ (1888 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1889 (hm : 1889 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1889 ∧ (1889 * k + 1).Prime :=
  ⟨2, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1890 (hm : 1890 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1890 ∧ (1890 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1891 (hm : 1891 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1891 ∧ (1891 * k + 1).Prime :=
  ⟨10, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1892 (hm : 1892 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1892 ∧ (1892 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1893 (hm : 1893 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1893 ∧ (1893 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1894 (hm : 1894 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1894 ∧ (1894 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1895 (hm : 1895 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1895 ∧ (1895 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1896 (hm : 1896 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1896 ∧ (1896 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1897 (hm : 1897 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1897 ∧ (1897 * k + 1).Prime :=
  ⟨4, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1898 (hm : 1898 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1898 ∧ (1898 * k + 1).Prime :=
  absurd hm (by norm_num)
private theorem exists_1899 (hm : 1899 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1899 ∧ (1899 * k + 1).Prime :=
  ⟨8, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1900 (hm : 1900 % 2 = 1) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1900 ∧ (1900 * k + 1).Prime :=
  absurd hm (by norm_num)

private theorem block_1751_1775 (m : ℕ) (hlo : 1751 ≤ m) (hhi : m ≤ 1775) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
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
private theorem block_1776_1800 (m : ℕ) (hlo : 1776 ≤ m) (hhi : m ≤ 1800) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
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
private theorem block_1801_1825 (m : ℕ) (hlo : 1801 ≤ m) (hhi : m ≤ 1825) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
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
private theorem block_1826_1850 (m : ℕ) (hlo : 1826 ≤ m) (hhi : m ≤ 1850) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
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
private theorem block_1851_1875 (m : ℕ) (hlo : 1851 ≤ m) (hhi : m ≤ 1875) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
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
private theorem block_1876_1900 (m : ℕ) (hlo : 1876 ≤ m) (hhi : m ≤ 1900) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  interval_cases m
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

private theorem of_range (m : ℕ) (hlo : 1751 ≤ m) (hN : m ≤ 1900) (h0 : m % 2 = 1) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime := by
  rcases Nat.lt_or_ge m 1776 with h1776 | h1776
  · exact block_1751_1775 m hlo (Nat.lt_succ_iff.mp h1776) h0
  rcases Nat.lt_or_ge m 1801 with h1801 | h1801
  · exact block_1776_1800 m h1776 (Nat.lt_succ_iff.mp h1801) h0
  rcases Nat.lt_or_ge m 1826 with h1826 | h1826
  · exact block_1801_1825 m h1801 (Nat.lt_succ_iff.mp h1826) h0
  rcases Nat.lt_or_ge m 1851 with h1851 | h1851
  · exact block_1826_1850 m h1826 (Nat.lt_succ_iff.mp h1851) h0
  rcases Nat.lt_or_ge m 1876 with h1876 | h1876
  · exact block_1851_1875 m h1851 (Nat.lt_succ_iff.mp h1876) h0
  exact block_1876_1900 m h1876 hN h0

def H1 : Prop := ∀ m : ℕ, 1750 < m → m ≤ 1900 → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

def H2 : Prop := ∀ m : ℕ, 1900 < m → m % 2 = 1 → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (m * k + 1).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1751 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1900
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a171751_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
