import OMAReductions.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a230254.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1900 (cases in [1751, 1900]). -/

namespace OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1751 : ∃ p q : ℕ, p + q = 1751 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1744, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 : ∃ p q : ℕ, p + q = 1752 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1749, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 : ∃ p q : ℕ, p + q = 1753 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1742, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 : ∃ p q : ℕ, p + q = 1754 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1743, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 : ∃ p q : ℕ, p + q = 1755 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1738, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 : ∃ p q : ℕ, p + q = 1756 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1749, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 : ∃ p q : ℕ, p + q = 1757 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1750, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 : ∃ p q : ℕ, p + q = 1758 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1755, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 : ∃ p q : ℕ, p + q = 1759 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1742, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 : ∃ p q : ℕ, p + q = 1760 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 : ∃ p q : ℕ, p + q = 1761 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1758, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 : ∃ p q : ℕ, p + q = 1762 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1743, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 : ∃ p q : ℕ, p + q = 1763 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1752, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 : ∃ p q : ℕ, p + q = 1764 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1705, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 : ∃ p q : ℕ, p + q = 1765 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1760, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 : ∃ p q : ℕ, p + q = 1766 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1764, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 : ∃ p q : ℕ, p + q = 1767 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1764, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 : ∃ p q : ℕ, p + q = 1768 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1749, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 : ∃ p q : ℕ, p + q = 1769 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1766, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 : ∃ p q : ℕ, p + q = 1770 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨347, 1423, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1771 : ∃ p q : ℕ, p + q = 1771 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1764, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 : ∃ p q : ℕ, p + q = 1772 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1769, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1773 : ∃ p q : ℕ, p + q = 1773 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1770, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 : ∃ p q : ℕ, p + q = 1774 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1772, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1775 : ∃ p q : ℕ, p + q = 1775 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1758, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 : ∃ p q : ℕ, p + q = 1776 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1773, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1777 : ∃ p q : ℕ, p + q = 1777 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1766, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 : ∃ p q : ℕ, p + q = 1778 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1755, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1779 : ∃ p q : ℕ, p + q = 1779 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1774, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 : ∃ p q : ℕ, p + q = 1780 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1733, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1781 : ∃ p q : ℕ, p + q = 1781 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1778, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 : ∃ p q : ℕ, p + q = 1782 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1780, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1783 : ∃ p q : ℕ, p + q = 1783 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1770, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 : ∃ p q : ℕ, p + q = 1784 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1777, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1785 : ∃ p q : ℕ, p + q = 1785 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1768, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 : ∃ p q : ℕ, p + q = 1786 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1784, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1787 : ∃ p q : ℕ, p + q = 1787 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1782, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 : ∃ p q : ℕ, p + q = 1788 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1785, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1789 : ∃ p q : ℕ, p + q = 1789 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1782, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 : ∃ p q : ℕ, p + q = 1790 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1788, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1791 : ∃ p q : ℕ, p + q = 1791 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1762, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 : ∃ p q : ℕ, p + q = 1792 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1781, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1793 : ∃ p q : ℕ, p + q = 1793 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1790, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 : ∃ p q : ℕ, p + q = 1794 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1792, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1795 : ∃ p q : ℕ, p + q = 1795 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1776, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 : ∃ p q : ℕ, p + q = 1796 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1785, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1797 : ∃ p q : ℕ, p + q = 1797 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨41, 1756, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 : ∃ p q : ℕ, p + q = 1798 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1787, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1799 : ∃ p q : ℕ, p + q = 1799 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1796, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 : ∃ p q : ℕ, p + q = 1800 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1753, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1801 : ∃ p q : ℕ, p + q = 1801 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1794, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 : ∃ p q : ℕ, p + q = 1802 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 1759, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1803 : ∃ p q : ℕ, p + q = 1803 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1792, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 : ∃ p q : ℕ, p + q = 1804 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1785, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1805 : ∃ p q : ℕ, p + q = 1805 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1798, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 : ∃ p q : ℕ, p + q = 1806 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1804, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1807 : ∃ p q : ℕ, p + q = 1807 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1802, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 : ∃ p q : ℕ, p + q = 1808 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1789, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1809 : ∃ p q : ℕ, p + q = 1809 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1806, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 : ∃ p q : ℕ, p + q = 1810 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1808, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1811 : ∃ p q : ℕ, p + q = 1811 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1808, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 : ∃ p q : ℕ, p + q = 1812 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨131, 1681, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1813 : ∃ p q : ℕ, p + q = 1813 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1800, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 : ∃ p q : ℕ, p + q = 1814 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1812, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1815 : ∃ p q : ℕ, p + q = 1815 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 : ∃ p q : ℕ, p + q = 1816 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1809, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1817 : ∃ p q : ℕ, p + q = 1817 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1812, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 : ∃ p q : ℕ, p + q = 1818 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1815, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1819 : ∃ p q : ℕ, p + q = 1819 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1814, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 : ∃ p q : ℕ, p + q = 1820 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1813, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1821 : ∃ p q : ℕ, p + q = 1821 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1818, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 : ∃ p q : ℕ, p + q = 1822 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1820, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1823 : ∃ p q : ℕ, p + q = 1823 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1810, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 : ∃ p q : ℕ, p + q = 1824 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1821, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1825 : ∃ p q : ℕ, p + q = 1825 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1808, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 : ∃ p q : ℕ, p + q = 1826 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1815, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1827 : ∃ p q : ℕ, p + q = 1827 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1804, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 : ∃ p q : ℕ, p + q = 1828 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1817, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1829 : ∃ p q : ℕ, p + q = 1829 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1818, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 : ∃ p q : ℕ, p + q = 1830 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1783, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1831 : ∃ p q : ℕ, p + q = 1831 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1826, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 : ∃ p q : ℕ, p + q = 1832 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1829, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1833 : ∃ p q : ℕ, p + q = 1833 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1804, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 : ∃ p q : ℕ, p + q = 1834 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1832, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1835 : ∃ p q : ℕ, p + q = 1835 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1818, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 : ∃ p q : ℕ, p + q = 1836 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1813, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1837 : ∃ p q : ℕ, p + q = 1837 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1830, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 : ∃ p q : ℕ, p + q = 1838 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1835, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1839 : ∃ p q : ℕ, p + q = 1839 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1836, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 : ∃ p q : ℕ, p + q = 1840 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1833, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1841 : ∃ p q : ℕ, p + q = 1841 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1838, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 : ∃ p q : ℕ, p + q = 1842 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1843 : ∃ p q : ℕ, p + q = 1843 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1832, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 : ∃ p q : ℕ, p + q = 1844 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1837, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1845 : ∃ p q : ℕ, p + q = 1845 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1840, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 : ∃ p q : ℕ, p + q = 1846 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1844, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1847 : ∃ p q : ℕ, p + q = 1847 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1842, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 : ∃ p q : ℕ, p + q = 1848 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1845, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1849 : ∃ p q : ℕ, p + q = 1849 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1842, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 : ∃ p q : ℕ, p + q = 1850 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1851 : ∃ p q : ℕ, p + q = 1851 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1848, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 : ∃ p q : ℕ, p + q = 1852 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1841, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1853 : ∃ p q : ℕ, p + q = 1853 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1850, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1854 : ∃ p q : ℕ, p + q = 1854 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1843, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1855 : ∃ p q : ℕ, p + q = 1855 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1848, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 : ∃ p q : ℕ, p + q = 1856 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1845, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1857 : ∃ p q : ℕ, p + q = 1857 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1854, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 : ∃ p q : ℕ, p + q = 1858 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1847, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1859 : ∃ p q : ℕ, p + q = 1859 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1854, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 : ∃ p q : ℕ, p + q = 1860 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨227, 1633, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1861 : ∃ p q : ℕ, p + q = 1861 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1856, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 : ∃ p q : ℕ, p + q = 1862 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1860, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1863 : ∃ p q : ℕ, p + q = 1863 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1852, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1864 : ∃ p q : ℕ, p + q = 1864 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1853, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1865 : ∃ p q : ℕ, p + q = 1865 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1860, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 : ∃ p q : ℕ, p + q = 1866 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1864, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1867 : ∃ p q : ℕ, p + q = 1867 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨13, 1854, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1868 : ∃ p q : ℕ, p + q = 1868 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 1825, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1869 : ∃ p q : ℕ, p + q = 1869 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1866, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1870 : ∃ p q : ℕ, p + q = 1870 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1868, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1871 : ∃ p q : ℕ, p + q = 1871 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1864, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1872 : ∃ p q : ℕ, p + q = 1872 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1869, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1873 : ∃ p q : ℕ, p + q = 1873 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1862, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1874 : ∃ p q : ℕ, p + q = 1874 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 1831, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1875 : ∃ p q : ℕ, p + q = 1875 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨29, 1846, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1876 : ∃ p q : ℕ, p + q = 1876 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1869, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1877 : ∃ p q : ℕ, p + q = 1877 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1870, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1878 : ∃ p q : ℕ, p + q = 1878 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨71, 1807, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1879 : ∃ p q : ℕ, p + q = 1879 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1874, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1880 : ∃ p q : ℕ, p + q = 1880 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨59, 1821, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1881 : ∃ p q : ℕ, p + q = 1881 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨47, 1834, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1882 : ∃ p q : ℕ, p + q = 1882 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨43, 1839, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1883 : ∃ p q : ℕ, p + q = 1883 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1880, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1884 : ∃ p q : ℕ, p + q = 1884 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1873, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1885 : ∃ p q : ℕ, p + q = 1885 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1880, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1886 : ∃ p q : ℕ, p + q = 1886 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1883, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1887 : ∃ p q : ℕ, p + q = 1887 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1884, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1888 : ∃ p q : ℕ, p + q = 1888 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨19, 1869, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1889 : ∃ p q : ℕ, p + q = 1889 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1884, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1890 : ∃ p q : ℕ, p + q = 1890 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨2, 1888, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1891 : ∃ p q : ℕ, p + q = 1891 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨5, 1886, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1892 : ∃ p q : ℕ, p + q = 1892 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1889, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1893 : ∃ p q : ℕ, p + q = 1893 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1870, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1894 : ∃ p q : ℕ, p + q = 1894 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1887, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1895 : ∃ p q : ℕ, p + q = 1895 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨17, 1878, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1896 : ∃ p q : ℕ, p + q = 1896 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨11, 1885, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1897 : ∃ p q : ℕ, p + q = 1897 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1890, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1898 : ∃ p q : ℕ, p + q = 1898 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨23, 1875, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1899 : ∃ p q : ℕ, p + q = 1899 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨3, 1896, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1900 : ∃ p q : ℕ, p + q = 1900 ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) :=
  ⟨7, 1893, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1751_1775 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1775) :
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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
    ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1) := by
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

def H1 : Prop := ∀ n : ℕ, 1750 < n → n ≤ 1900 → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

def H2 : Prop := ∀ n : ℕ, 1900 < n → ∃ p q : ℕ, p + q = n ∧ Nat.Prime p ∧ 2 ∣ (p + 1) * q ∧ Nat.Prime ((p + 1) * q / 2 + 1)

theorem H1_holds : H1 := by
  intro n hlo hhi
  have hl : 1751 ≤ n := by omega
  exact of_range n hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1900
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a230254_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
