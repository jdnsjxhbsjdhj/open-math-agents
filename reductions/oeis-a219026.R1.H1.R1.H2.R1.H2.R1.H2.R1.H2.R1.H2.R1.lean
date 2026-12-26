import OMAReductions.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a219026.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1900 (cases in [1751, 1900]). -/

namespace OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1751 (ho : Odd 1751) : ∃ p : ℕ, p ≤ 1751 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1751 - p) ∧ Nat.Prime (2 * 1751 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 (ho : Odd 1752) : ∃ p : ℕ, p ≤ 1752 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1752 - p) ∧ Nat.Prime (2 * 1752 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1753 (ho : Odd 1753) : ∃ p : ℕ, p ≤ 1753 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1753 - p) ∧ Nat.Prime (2 * 1753 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 (ho : Odd 1754) : ∃ p : ℕ, p ≤ 1754 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1754 - p) ∧ Nat.Prime (2 * 1754 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1755 (ho : Odd 1755) : ∃ p : ℕ, p ≤ 1755 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1755 - p) ∧ Nat.Prime (2 * 1755 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 (ho : Odd 1756) : ∃ p : ℕ, p ≤ 1756 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1756 - p) ∧ Nat.Prime (2 * 1756 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1757 (ho : Odd 1757) : ∃ p : ℕ, p ≤ 1757 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1757 - p) ∧ Nat.Prime (2 * 1757 + p - 2) :=
  ⟨47, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 (ho : Odd 1758) : ∃ p : ℕ, p ≤ 1758 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1758 - p) ∧ Nat.Prime (2 * 1758 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1759 (ho : Odd 1759) : ∃ p : ℕ, p ≤ 1759 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1759 - p) ∧ Nat.Prime (2 * 1759 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 (ho : Odd 1760) : ∃ p : ℕ, p ≤ 1760 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1760 - p) ∧ Nat.Prime (2 * 1760 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1761 (ho : Odd 1761) : ∃ p : ℕ, p ≤ 1761 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1761 - p) ∧ Nat.Prime (2 * 1761 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 (ho : Odd 1762) : ∃ p : ℕ, p ≤ 1762 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1762 - p) ∧ Nat.Prime (2 * 1762 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1763 (ho : Odd 1763) : ∃ p : ℕ, p ≤ 1763 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1763 - p) ∧ Nat.Prime (2 * 1763 + p - 2) :=
  ⟨59, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 (ho : Odd 1764) : ∃ p : ℕ, p ≤ 1764 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1764 - p) ∧ Nat.Prime (2 * 1764 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1765 (ho : Odd 1765) : ∃ p : ℕ, p ≤ 1765 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1765 - p) ∧ Nat.Prime (2 * 1765 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 (ho : Odd 1766) : ∃ p : ℕ, p ≤ 1766 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1766 - p) ∧ Nat.Prime (2 * 1766 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1767 (ho : Odd 1767) : ∃ p : ℕ, p ≤ 1767 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1767 - p) ∧ Nat.Prime (2 * 1767 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 (ho : Odd 1768) : ∃ p : ℕ, p ≤ 1768 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1768 - p) ∧ Nat.Prime (2 * 1768 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1769 (ho : Odd 1769) : ∃ p : ℕ, p ≤ 1769 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1769 - p) ∧ Nat.Prime (2 * 1769 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 (ho : Odd 1770) : ∃ p : ℕ, p ≤ 1770 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1770 - p) ∧ Nat.Prime (2 * 1770 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1771 (ho : Odd 1771) : ∃ p : ℕ, p ≤ 1771 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1771 - p) ∧ Nat.Prime (2 * 1771 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 (ho : Odd 1772) : ∃ p : ℕ, p ≤ 1772 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1772 - p) ∧ Nat.Prime (2 * 1772 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1773 (ho : Odd 1773) : ∃ p : ℕ, p ≤ 1773 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1773 - p) ∧ Nat.Prime (2 * 1773 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 (ho : Odd 1774) : ∃ p : ℕ, p ≤ 1774 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1774 - p) ∧ Nat.Prime (2 * 1774 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1775 (ho : Odd 1775) : ∃ p : ℕ, p ≤ 1775 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1775 - p) ∧ Nat.Prime (2 * 1775 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 (ho : Odd 1776) : ∃ p : ℕ, p ≤ 1776 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1776 - p) ∧ Nat.Prime (2 * 1776 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1777 (ho : Odd 1777) : ∃ p : ℕ, p ≤ 1777 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1777 - p) ∧ Nat.Prime (2 * 1777 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 (ho : Odd 1778) : ∃ p : ℕ, p ≤ 1778 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1778 - p) ∧ Nat.Prime (2 * 1778 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1779 (ho : Odd 1779) : ∃ p : ℕ, p ≤ 1779 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1779 - p) ∧ Nat.Prime (2 * 1779 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 (ho : Odd 1780) : ∃ p : ℕ, p ≤ 1780 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1780 - p) ∧ Nat.Prime (2 * 1780 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1781 (ho : Odd 1781) : ∃ p : ℕ, p ≤ 1781 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1781 - p) ∧ Nat.Prime (2 * 1781 + p - 2) :=
  ⟨23, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 (ho : Odd 1782) : ∃ p : ℕ, p ≤ 1782 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1782 - p) ∧ Nat.Prime (2 * 1782 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1783 (ho : Odd 1783) : ∃ p : ℕ, p ≤ 1783 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1783 - p) ∧ Nat.Prime (2 * 1783 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 (ho : Odd 1784) : ∃ p : ℕ, p ≤ 1784 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1784 - p) ∧ Nat.Prime (2 * 1784 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1785 (ho : Odd 1785) : ∃ p : ℕ, p ≤ 1785 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1785 - p) ∧ Nat.Prime (2 * 1785 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 (ho : Odd 1786) : ∃ p : ℕ, p ≤ 1786 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1786 - p) ∧ Nat.Prime (2 * 1786 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1787 (ho : Odd 1787) : ∃ p : ℕ, p ≤ 1787 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1787 - p) ∧ Nat.Prime (2 * 1787 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 (ho : Odd 1788) : ∃ p : ℕ, p ≤ 1788 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1788 - p) ∧ Nat.Prime (2 * 1788 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1789 (ho : Odd 1789) : ∃ p : ℕ, p ≤ 1789 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1789 - p) ∧ Nat.Prime (2 * 1789 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 (ho : Odd 1790) : ∃ p : ℕ, p ≤ 1790 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1790 - p) ∧ Nat.Prime (2 * 1790 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1791 (ho : Odd 1791) : ∃ p : ℕ, p ≤ 1791 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1791 - p) ∧ Nat.Prime (2 * 1791 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 (ho : Odd 1792) : ∃ p : ℕ, p ≤ 1792 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1792 - p) ∧ Nat.Prime (2 * 1792 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1793 (ho : Odd 1793) : ∃ p : ℕ, p ≤ 1793 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1793 - p) ∧ Nat.Prime (2 * 1793 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 (ho : Odd 1794) : ∃ p : ℕ, p ≤ 1794 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1794 - p) ∧ Nat.Prime (2 * 1794 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1795 (ho : Odd 1795) : ∃ p : ℕ, p ≤ 1795 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1795 - p) ∧ Nat.Prime (2 * 1795 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 (ho : Odd 1796) : ∃ p : ℕ, p ≤ 1796 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1796 - p) ∧ Nat.Prime (2 * 1796 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1797 (ho : Odd 1797) : ∃ p : ℕ, p ≤ 1797 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1797 - p) ∧ Nat.Prime (2 * 1797 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 (ho : Odd 1798) : ∃ p : ℕ, p ≤ 1798 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1798 - p) ∧ Nat.Prime (2 * 1798 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1799 (ho : Odd 1799) : ∃ p : ℕ, p ≤ 1799 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1799 - p) ∧ Nat.Prime (2 * 1799 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 (ho : Odd 1800) : ∃ p : ℕ, p ≤ 1800 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1800 - p) ∧ Nat.Prime (2 * 1800 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1801 (ho : Odd 1801) : ∃ p : ℕ, p ≤ 1801 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1801 - p) ∧ Nat.Prime (2 * 1801 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 (ho : Odd 1802) : ∃ p : ℕ, p ≤ 1802 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1802 - p) ∧ Nat.Prime (2 * 1802 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1803 (ho : Odd 1803) : ∃ p : ℕ, p ≤ 1803 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1803 - p) ∧ Nat.Prime (2 * 1803 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 (ho : Odd 1804) : ∃ p : ℕ, p ≤ 1804 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1804 - p) ∧ Nat.Prime (2 * 1804 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1805 (ho : Odd 1805) : ∃ p : ℕ, p ≤ 1805 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1805 - p) ∧ Nat.Prime (2 * 1805 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 (ho : Odd 1806) : ∃ p : ℕ, p ≤ 1806 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1806 - p) ∧ Nat.Prime (2 * 1806 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1807 (ho : Odd 1807) : ∃ p : ℕ, p ≤ 1807 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1807 - p) ∧ Nat.Prime (2 * 1807 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 (ho : Odd 1808) : ∃ p : ℕ, p ≤ 1808 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1808 - p) ∧ Nat.Prime (2 * 1808 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1809 (ho : Odd 1809) : ∃ p : ℕ, p ≤ 1809 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1809 - p) ∧ Nat.Prime (2 * 1809 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 (ho : Odd 1810) : ∃ p : ℕ, p ≤ 1810 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1810 - p) ∧ Nat.Prime (2 * 1810 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1811 (ho : Odd 1811) : ∃ p : ℕ, p ≤ 1811 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1811 - p) ∧ Nat.Prime (2 * 1811 + p - 2) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 (ho : Odd 1812) : ∃ p : ℕ, p ≤ 1812 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1812 - p) ∧ Nat.Prime (2 * 1812 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1813 (ho : Odd 1813) : ∃ p : ℕ, p ≤ 1813 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1813 - p) ∧ Nat.Prime (2 * 1813 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 (ho : Odd 1814) : ∃ p : ℕ, p ≤ 1814 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1814 - p) ∧ Nat.Prime (2 * 1814 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1815 (ho : Odd 1815) : ∃ p : ℕ, p ≤ 1815 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1815 - p) ∧ Nat.Prime (2 * 1815 + p - 2) :=
  ⟨73, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 (ho : Odd 1816) : ∃ p : ℕ, p ≤ 1816 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1816 - p) ∧ Nat.Prime (2 * 1816 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1817 (ho : Odd 1817) : ∃ p : ℕ, p ≤ 1817 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1817 - p) ∧ Nat.Prime (2 * 1817 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 (ho : Odd 1818) : ∃ p : ℕ, p ≤ 1818 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1818 - p) ∧ Nat.Prime (2 * 1818 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1819 (ho : Odd 1819) : ∃ p : ℕ, p ≤ 1819 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1819 - p) ∧ Nat.Prime (2 * 1819 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 (ho : Odd 1820) : ∃ p : ℕ, p ≤ 1820 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1820 - p) ∧ Nat.Prime (2 * 1820 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1821 (ho : Odd 1821) : ∃ p : ℕ, p ≤ 1821 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1821 - p) ∧ Nat.Prime (2 * 1821 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 (ho : Odd 1822) : ∃ p : ℕ, p ≤ 1822 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1822 - p) ∧ Nat.Prime (2 * 1822 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1823 (ho : Odd 1823) : ∃ p : ℕ, p ≤ 1823 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1823 - p) ∧ Nat.Prime (2 * 1823 + p - 2) :=
  ⟨29, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 (ho : Odd 1824) : ∃ p : ℕ, p ≤ 1824 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1824 - p) ∧ Nat.Prime (2 * 1824 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1825 (ho : Odd 1825) : ∃ p : ℕ, p ≤ 1825 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1825 - p) ∧ Nat.Prime (2 * 1825 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 (ho : Odd 1826) : ∃ p : ℕ, p ≤ 1826 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1826 - p) ∧ Nat.Prime (2 * 1826 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1827 (ho : Odd 1827) : ∃ p : ℕ, p ≤ 1827 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1827 - p) ∧ Nat.Prime (2 * 1827 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 (ho : Odd 1828) : ∃ p : ℕ, p ≤ 1828 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1828 - p) ∧ Nat.Prime (2 * 1828 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1829 (ho : Odd 1829) : ∃ p : ℕ, p ≤ 1829 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1829 - p) ∧ Nat.Prime (2 * 1829 + p - 2) :=
  ⟨41, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 (ho : Odd 1830) : ∃ p : ℕ, p ≤ 1830 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1830 - p) ∧ Nat.Prime (2 * 1830 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1831 (ho : Odd 1831) : ∃ p : ℕ, p ≤ 1831 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1831 - p) ∧ Nat.Prime (2 * 1831 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 (ho : Odd 1832) : ∃ p : ℕ, p ≤ 1832 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1832 - p) ∧ Nat.Prime (2 * 1832 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1833 (ho : Odd 1833) : ∃ p : ℕ, p ≤ 1833 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1833 - p) ∧ Nat.Prime (2 * 1833 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 (ho : Odd 1834) : ∃ p : ℕ, p ≤ 1834 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1834 - p) ∧ Nat.Prime (2 * 1834 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1835 (ho : Odd 1835) : ∃ p : ℕ, p ≤ 1835 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1835 - p) ∧ Nat.Prime (2 * 1835 + p - 2) :=
  ⟨179, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 (ho : Odd 1836) : ∃ p : ℕ, p ≤ 1836 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1836 - p) ∧ Nat.Prime (2 * 1836 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1837 (ho : Odd 1837) : ∃ p : ℕ, p ≤ 1837 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1837 - p) ∧ Nat.Prime (2 * 1837 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 (ho : Odd 1838) : ∃ p : ℕ, p ≤ 1838 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1838 - p) ∧ Nat.Prime (2 * 1838 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1839 (ho : Odd 1839) : ∃ p : ℕ, p ≤ 1839 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1839 - p) ∧ Nat.Prime (2 * 1839 + p - 2) :=
  ⟨271, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 (ho : Odd 1840) : ∃ p : ℕ, p ≤ 1840 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1840 - p) ∧ Nat.Prime (2 * 1840 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1841 (ho : Odd 1841) : ∃ p : ℕ, p ≤ 1841 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1841 - p) ∧ Nat.Prime (2 * 1841 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 (ho : Odd 1842) : ∃ p : ℕ, p ≤ 1842 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1842 - p) ∧ Nat.Prime (2 * 1842 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1843 (ho : Odd 1843) : ∃ p : ℕ, p ≤ 1843 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1843 - p) ∧ Nat.Prime (2 * 1843 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 (ho : Odd 1844) : ∃ p : ℕ, p ≤ 1844 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1844 - p) ∧ Nat.Prime (2 * 1844 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1845 (ho : Odd 1845) : ∃ p : ℕ, p ≤ 1845 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1845 - p) ∧ Nat.Prime (2 * 1845 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 (ho : Odd 1846) : ∃ p : ℕ, p ≤ 1846 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1846 - p) ∧ Nat.Prime (2 * 1846 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1847 (ho : Odd 1847) : ∃ p : ℕ, p ≤ 1847 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1847 - p) ∧ Nat.Prime (2 * 1847 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 (ho : Odd 1848) : ∃ p : ℕ, p ≤ 1848 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1848 - p) ∧ Nat.Prime (2 * 1848 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1849 (ho : Odd 1849) : ∃ p : ℕ, p ≤ 1849 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1849 - p) ∧ Nat.Prime (2 * 1849 + p - 2) :=
  ⟨127, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 (ho : Odd 1850) : ∃ p : ℕ, p ≤ 1850 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1850 - p) ∧ Nat.Prime (2 * 1850 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1851 (ho : Odd 1851) : ∃ p : ℕ, p ≤ 1851 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1851 - p) ∧ Nat.Prime (2 * 1851 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 (ho : Odd 1852) : ∃ p : ℕ, p ≤ 1852 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1852 - p) ∧ Nat.Prime (2 * 1852 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1853 (ho : Odd 1853) : ∃ p : ℕ, p ≤ 1853 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1853 - p) ∧ Nat.Prime (2 * 1853 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1854 (ho : Odd 1854) : ∃ p : ℕ, p ≤ 1854 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1854 - p) ∧ Nat.Prime (2 * 1854 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1855 (ho : Odd 1855) : ∃ p : ℕ, p ≤ 1855 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1855 - p) ∧ Nat.Prime (2 * 1855 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 (ho : Odd 1856) : ∃ p : ℕ, p ≤ 1856 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1856 - p) ∧ Nat.Prime (2 * 1856 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1857 (ho : Odd 1857) : ∃ p : ℕ, p ≤ 1857 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1857 - p) ∧ Nat.Prime (2 * 1857 + p - 2) :=
  ⟨307, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 (ho : Odd 1858) : ∃ p : ℕ, p ≤ 1858 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1858 - p) ∧ Nat.Prime (2 * 1858 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1859 (ho : Odd 1859) : ∃ p : ℕ, p ≤ 1859 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1859 - p) ∧ Nat.Prime (2 * 1859 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 (ho : Odd 1860) : ∃ p : ℕ, p ≤ 1860 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1860 - p) ∧ Nat.Prime (2 * 1860 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1861 (ho : Odd 1861) : ∃ p : ℕ, p ≤ 1861 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1861 - p) ∧ Nat.Prime (2 * 1861 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 (ho : Odd 1862) : ∃ p : ℕ, p ≤ 1862 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1862 - p) ∧ Nat.Prime (2 * 1862 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1863 (ho : Odd 1863) : ∃ p : ℕ, p ≤ 1863 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1863 - p) ∧ Nat.Prime (2 * 1863 + p - 2) :=
  ⟨109, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1864 (ho : Odd 1864) : ∃ p : ℕ, p ≤ 1864 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1864 - p) ∧ Nat.Prime (2 * 1864 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1865 (ho : Odd 1865) : ∃ p : ℕ, p ≤ 1865 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1865 - p) ∧ Nat.Prime (2 * 1865 + p - 2) :=
  ⟨11, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 (ho : Odd 1866) : ∃ p : ℕ, p ≤ 1866 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1866 - p) ∧ Nat.Prime (2 * 1866 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1867 (ho : Odd 1867) : ∃ p : ℕ, p ≤ 1867 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1867 - p) ∧ Nat.Prime (2 * 1867 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1868 (ho : Odd 1868) : ∃ p : ℕ, p ≤ 1868 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1868 - p) ∧ Nat.Prime (2 * 1868 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1869 (ho : Odd 1869) : ∃ p : ℕ, p ≤ 1869 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1869 - p) ∧ Nat.Prime (2 * 1869 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1870 (ho : Odd 1870) : ∃ p : ℕ, p ≤ 1870 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1870 - p) ∧ Nat.Prime (2 * 1870 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1871 (ho : Odd 1871) : ∃ p : ℕ, p ≤ 1871 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1871 - p) ∧ Nat.Prime (2 * 1871 + p - 2) :=
  ⟨83, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1872 (ho : Odd 1872) : ∃ p : ℕ, p ≤ 1872 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1872 - p) ∧ Nat.Prime (2 * 1872 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1873 (ho : Odd 1873) : ∃ p : ℕ, p ≤ 1873 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1873 - p) ∧ Nat.Prime (2 * 1873 + p - 2) :=
  ⟨103, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1874 (ho : Odd 1874) : ∃ p : ℕ, p ≤ 1874 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1874 - p) ∧ Nat.Prime (2 * 1874 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1875 (ho : Odd 1875) : ∃ p : ℕ, p ≤ 1875 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1875 - p) ∧ Nat.Prime (2 * 1875 + p - 2) :=
  ⟨31, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1876 (ho : Odd 1876) : ∃ p : ℕ, p ≤ 1876 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1876 - p) ∧ Nat.Prime (2 * 1876 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1877 (ho : Odd 1877) : ∃ p : ℕ, p ≤ 1877 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1877 - p) ∧ Nat.Prime (2 * 1877 + p - 2) :=
  ⟨137, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1878 (ho : Odd 1878) : ∃ p : ℕ, p ≤ 1878 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1878 - p) ∧ Nat.Prime (2 * 1878 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1879 (ho : Odd 1879) : ∃ p : ℕ, p ≤ 1879 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1879 - p) ∧ Nat.Prime (2 * 1879 + p - 2) :=
  ⟨67, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1880 (ho : Odd 1880) : ∃ p : ℕ, p ≤ 1880 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1880 - p) ∧ Nat.Prime (2 * 1880 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1881 (ho : Odd 1881) : ∃ p : ℕ, p ≤ 1881 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1881 - p) ∧ Nat.Prime (2 * 1881 + p - 2) :=
  ⟨43, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1882 (ho : Odd 1882) : ∃ p : ℕ, p ≤ 1882 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1882 - p) ∧ Nat.Prime (2 * 1882 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1883 (ho : Odd 1883) : ∃ p : ℕ, p ≤ 1883 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1883 - p) ∧ Nat.Prime (2 * 1883 + p - 2) :=
  ⟨5, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1884 (ho : Odd 1884) : ∃ p : ℕ, p ≤ 1884 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1884 - p) ∧ Nat.Prime (2 * 1884 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1885 (ho : Odd 1885) : ∃ p : ℕ, p ≤ 1885 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1885 - p) ∧ Nat.Prime (2 * 1885 + p - 2) :=
  ⟨79, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1886 (ho : Odd 1886) : ∃ p : ℕ, p ≤ 1886 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1886 - p) ∧ Nat.Prime (2 * 1886 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1887 (ho : Odd 1887) : ∃ p : ℕ, p ≤ 1887 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1887 - p) ∧ Nat.Prime (2 * 1887 + p - 2) :=
  ⟨7, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1888 (ho : Odd 1888) : ∃ p : ℕ, p ≤ 1888 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1888 - p) ∧ Nat.Prime (2 * 1888 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1889 (ho : Odd 1889) : ∃ p : ℕ, p ≤ 1889 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1889 - p) ∧ Nat.Prime (2 * 1889 + p - 2) :=
  ⟨17, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1890 (ho : Odd 1890) : ∃ p : ℕ, p ≤ 1890 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1890 - p) ∧ Nat.Prime (2 * 1890 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1891 (ho : Odd 1891) : ∃ p : ℕ, p ≤ 1891 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1891 - p) ∧ Nat.Prime (2 * 1891 + p - 2) :=
  ⟨13, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1892 (ho : Odd 1892) : ∃ p : ℕ, p ≤ 1892 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1892 - p) ∧ Nat.Prime (2 * 1892 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1893 (ho : Odd 1893) : ∃ p : ℕ, p ≤ 1893 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1893 - p) ∧ Nat.Prime (2 * 1893 + p - 2) :=
  ⟨19, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1894 (ho : Odd 1894) : ∃ p : ℕ, p ≤ 1894 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1894 - p) ∧ Nat.Prime (2 * 1894 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1895 (ho : Odd 1895) : ∃ p : ℕ, p ≤ 1895 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1895 - p) ∧ Nat.Prime (2 * 1895 + p - 2) :=
  ⟨89, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1896 (ho : Odd 1896) : ∃ p : ℕ, p ≤ 1896 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1896 - p) ∧ Nat.Prime (2 * 1896 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1897 (ho : Odd 1897) : ∃ p : ℕ, p ≤ 1897 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1897 - p) ∧ Nat.Prime (2 * 1897 + p - 2) :=
  ⟨61, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1898 (ho : Odd 1898) : ∃ p : ℕ, p ≤ 1898 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1898 - p) ∧ Nat.Prime (2 * 1898 + p - 2) :=
  absurd ho (by decide)
private theorem exists_1899 (ho : Odd 1899) : ∃ p : ℕ, p ≤ 1899 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1899 - p) ∧ Nat.Prime (2 * 1899 + p - 2) :=
  ⟨37, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1900 (ho : Odd 1900) : ∃ p : ℕ, p ≤ 1900 ∧ Nat.Prime p ∧ Nat.Prime (2 * 1900 - p) ∧ Nat.Prime (2 * 1900 + p - 2) :=
  absurd ho (by decide)

private theorem block_1751_1775 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1775) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1751 h1
  · exact exists_1752 h1
  · exact exists_1753 h1
  · exact exists_1754 h1
  · exact exists_1755 h1
  · exact exists_1756 h1
  · exact exists_1757 h1
  · exact exists_1758 h1
  · exact exists_1759 h1
  · exact exists_1760 h1
  · exact exists_1761 h1
  · exact exists_1762 h1
  · exact exists_1763 h1
  · exact exists_1764 h1
  · exact exists_1765 h1
  · exact exists_1766 h1
  · exact exists_1767 h1
  · exact exists_1768 h1
  · exact exists_1769 h1
  · exact exists_1770 h1
  · exact exists_1771 h1
  · exact exists_1772 h1
  · exact exists_1773 h1
  · exact exists_1774 h1
  · exact exists_1775 h1
private theorem block_1776_1800 (n : ℕ) (hlo : 1776 ≤ n) (hhi : n ≤ 1800) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1776 h1
  · exact exists_1777 h1
  · exact exists_1778 h1
  · exact exists_1779 h1
  · exact exists_1780 h1
  · exact exists_1781 h1
  · exact exists_1782 h1
  · exact exists_1783 h1
  · exact exists_1784 h1
  · exact exists_1785 h1
  · exact exists_1786 h1
  · exact exists_1787 h1
  · exact exists_1788 h1
  · exact exists_1789 h1
  · exact exists_1790 h1
  · exact exists_1791 h1
  · exact exists_1792 h1
  · exact exists_1793 h1
  · exact exists_1794 h1
  · exact exists_1795 h1
  · exact exists_1796 h1
  · exact exists_1797 h1
  · exact exists_1798 h1
  · exact exists_1799 h1
  · exact exists_1800 h1
private theorem block_1801_1825 (n : ℕ) (hlo : 1801 ≤ n) (hhi : n ≤ 1825) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1801 h1
  · exact exists_1802 h1
  · exact exists_1803 h1
  · exact exists_1804 h1
  · exact exists_1805 h1
  · exact exists_1806 h1
  · exact exists_1807 h1
  · exact exists_1808 h1
  · exact exists_1809 h1
  · exact exists_1810 h1
  · exact exists_1811 h1
  · exact exists_1812 h1
  · exact exists_1813 h1
  · exact exists_1814 h1
  · exact exists_1815 h1
  · exact exists_1816 h1
  · exact exists_1817 h1
  · exact exists_1818 h1
  · exact exists_1819 h1
  · exact exists_1820 h1
  · exact exists_1821 h1
  · exact exists_1822 h1
  · exact exists_1823 h1
  · exact exists_1824 h1
  · exact exists_1825 h1
private theorem block_1826_1850 (n : ℕ) (hlo : 1826 ≤ n) (hhi : n ≤ 1850) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1826 h1
  · exact exists_1827 h1
  · exact exists_1828 h1
  · exact exists_1829 h1
  · exact exists_1830 h1
  · exact exists_1831 h1
  · exact exists_1832 h1
  · exact exists_1833 h1
  · exact exists_1834 h1
  · exact exists_1835 h1
  · exact exists_1836 h1
  · exact exists_1837 h1
  · exact exists_1838 h1
  · exact exists_1839 h1
  · exact exists_1840 h1
  · exact exists_1841 h1
  · exact exists_1842 h1
  · exact exists_1843 h1
  · exact exists_1844 h1
  · exact exists_1845 h1
  · exact exists_1846 h1
  · exact exists_1847 h1
  · exact exists_1848 h1
  · exact exists_1849 h1
  · exact exists_1850 h1
private theorem block_1851_1875 (n : ℕ) (hlo : 1851 ≤ n) (hhi : n ≤ 1875) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1851 h1
  · exact exists_1852 h1
  · exact exists_1853 h1
  · exact exists_1854 h1
  · exact exists_1855 h1
  · exact exists_1856 h1
  · exact exists_1857 h1
  · exact exists_1858 h1
  · exact exists_1859 h1
  · exact exists_1860 h1
  · exact exists_1861 h1
  · exact exists_1862 h1
  · exact exists_1863 h1
  · exact exists_1864 h1
  · exact exists_1865 h1
  · exact exists_1866 h1
  · exact exists_1867 h1
  · exact exists_1868 h1
  · exact exists_1869 h1
  · exact exists_1870 h1
  · exact exists_1871 h1
  · exact exists_1872 h1
  · exact exists_1873 h1
  · exact exists_1874 h1
  · exact exists_1875 h1
private theorem block_1876_1900 (n : ℕ) (hlo : 1876 ≤ n) (hhi : n ≤ 1900) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  interval_cases n
  · exact exists_1876 h1
  · exact exists_1877 h1
  · exact exists_1878 h1
  · exact exists_1879 h1
  · exact exists_1880 h1
  · exact exists_1881 h1
  · exact exists_1882 h1
  · exact exists_1883 h1
  · exact exists_1884 h1
  · exact exists_1885 h1
  · exact exists_1886 h1
  · exact exists_1887 h1
  · exact exists_1888 h1
  · exact exists_1889 h1
  · exact exists_1890 h1
  · exact exists_1891 h1
  · exact exists_1892 h1
  · exact exists_1893 h1
  · exact exists_1894 h1
  · exact exists_1895 h1
  · exact exists_1896 h1
  · exact exists_1897 h1
  · exact exists_1898 h1
  · exact exists_1899 h1
  · exact exists_1900 h1

private theorem of_range (n : ℕ) (hlo : 1751 ≤ n) (hN : n ≤ 1900) (h0 : 150 < n) (h1 : Odd n) :
    ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2) := by
  rcases Nat.lt_or_ge n 1776 with h1776 | h1776
  · exact block_1751_1775 n hlo (Nat.lt_succ_iff.mp h1776) h0 h1
  rcases Nat.lt_or_ge n 1801 with h1801 | h1801
  · exact block_1776_1800 n h1776 (Nat.lt_succ_iff.mp h1801) h0 h1
  rcases Nat.lt_or_ge n 1826 with h1826 | h1826
  · exact block_1801_1825 n h1801 (Nat.lt_succ_iff.mp h1826) h0 h1
  rcases Nat.lt_or_ge n 1851 with h1851 | h1851
  · exact block_1826_1850 n h1826 (Nat.lt_succ_iff.mp h1851) h0 h1
  rcases Nat.lt_or_ge n 1876 with h1876 | h1876
  · exact block_1851_1875 n h1851 (Nat.lt_succ_iff.mp h1876) h0 h1
  exact block_1876_1900 n h1876 hN h0 h1

def H1 : Prop := ∀ n : ℕ, 1750 < n → n ≤ 1900 → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

def H2 : Prop := ∀ n : ℕ, 1900 < n → 150 < n → Odd n → ∃ p : ℕ, p ≤ n ∧ Nat.Prime p ∧ Nat.Prime (2 * n - p) ∧ Nat.Prime (2 * n + p - 2)

theorem H1_holds : H1 := by
  intro n hlo hhi h0 h1
  have hl : 1751 ≤ n := by omega
  exact of_range n hl hhi h0 h1

theorem main : H1 → H2 → OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0 a1
  by_cases hle : n ≤ 1900
  · exact h1 n hlo hle a0 a1
  · exact h2 n (by omega) a0 a1

end OMA.R_oeis_a219026_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
