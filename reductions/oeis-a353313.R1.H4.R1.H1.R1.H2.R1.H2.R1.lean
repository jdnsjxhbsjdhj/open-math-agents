import OMAReductions.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H4.R1.H1.R1.H2.R1 at n = 1900 (cases in [1751, 1900]). -/

namespace OMA.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1751 (hr : 1751 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1751 ∧ step^[p] (step^[t] 1751) = step^[t] 1751 :=
  absurd hr (by decide)
private theorem exists_1752 (hr : 1752 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1752 ∧ step^[p] (step^[t] 1752) = step^[t] 1752 :=
  absurd hr (by decide)
private theorem exists_1753 (hr : 1753 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1753 ∧ step^[p] (step^[t] 1753) = step^[t] 1753 :=
  absurd hr (by decide)
private theorem exists_1754 (hr : 1754 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1754 ∧ step^[p] (step^[t] 1754) = step^[t] 1754 :=
  absurd hr (by decide)
private theorem exists_1755 (hr : 1755 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1755 ∧ step^[p] (step^[t] 1755) = step^[t] 1755 :=
  absurd hr (by decide)
private theorem exists_1756 (hr : 1756 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1756 ∧ step^[p] (step^[t] 1756) = step^[t] 1756 :=
  absurd hr (by decide)
private theorem exists_1757 (hr : 1757 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1757 ∧ step^[p] (step^[t] 1757) = step^[t] 1757 :=
  absurd hr (by decide)
private theorem exists_1758 (hr : 1758 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1758 ∧ step^[p] (step^[t] 1758) = step^[t] 1758 :=
  absurd hr (by decide)
private theorem exists_1759 (hr : 1759 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1759 ∧ step^[p] (step^[t] 1759) = step^[t] 1759 :=
  absurd hr (by decide)
private theorem exists_1760 (hr : 1760 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1760 ∧ step^[p] (step^[t] 1760) = step^[t] 1760 :=
  absurd hr (by decide)
private theorem exists_1761 (hr : 1761 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1761 ∧ step^[p] (step^[t] 1761) = step^[t] 1761 :=
  absurd hr (by decide)
private theorem exists_1762 (hr : 1762 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1762 ∧ step^[p] (step^[t] 1762) = step^[t] 1762 :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1762 = 50) (by decide : step^[2] 50 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_1763 (hr : 1763 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1763 ∧ step^[p] (step^[t] 1763) = step^[t] 1763 :=
  absurd hr (by decide)
private theorem exists_1764 (hr : 1764 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1764 ∧ step^[p] (step^[t] 1764) = step^[t] 1764 :=
  absurd hr (by decide)
private theorem exists_1765 (hr : 1765 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1765 ∧ step^[p] (step^[t] 1765) = step^[t] 1765 :=
  absurd hr (by decide)
private theorem exists_1766 (hr : 1766 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1766 ∧ step^[p] (step^[t] 1766) = step^[t] 1766 :=
  absurd hr (by decide)
private theorem exists_1767 (hr : 1767 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1767 ∧ step^[p] (step^[t] 1767) = step^[t] 1767 :=
  absurd hr (by decide)
private theorem exists_1768 (hr : 1768 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1768 ∧ step^[p] (step^[t] 1768) = step^[t] 1768 :=
  absurd hr (by decide)
private theorem exists_1769 (hr : 1769 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1769 ∧ step^[p] (step^[t] 1769) = step^[t] 1769 :=
  absurd hr (by decide)
private theorem exists_1770 (hr : 1770 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1770 ∧ step^[p] (step^[t] 1770) = step^[t] 1770 :=
  absurd hr (by decide)
private theorem exists_1771 (hr : 1771 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1771 ∧ step^[p] (step^[t] 1771) = step^[t] 1771 :=
  absurd hr (by decide)
private theorem exists_1772 (hr : 1772 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1772 ∧ step^[p] (step^[t] 1772) = step^[t] 1772 :=
  absurd hr (by decide)
private theorem exists_1773 (hr : 1773 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1773 ∧ step^[p] (step^[t] 1773) = step^[t] 1773 :=
  absurd hr (by decide)
private theorem exists_1774 (hr : 1774 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1774 ∧ step^[p] (step^[t] 1774) = step^[t] 1774 :=
  absurd hr (by decide)
private theorem exists_1775 (hr : 1775 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1775 ∧ step^[p] (step^[t] 1775) = step^[t] 1775 :=
  absurd hr (by decide)
private theorem exists_1776 (hr : 1776 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1776 ∧ step^[p] (step^[t] 1776) = step^[t] 1776 :=
  absurd hr (by decide)
private theorem exists_1777 (hr : 1777 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1777 ∧ step^[p] (step^[t] 1777) = step^[t] 1777 :=
  absurd hr (by decide)
private theorem exists_1778 (hr : 1778 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1778 ∧ step^[p] (step^[t] 1778) = step^[t] 1778 :=
  absurd hr (by decide)
private theorem exists_1779 (hr : 1779 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1779 ∧ step^[p] (step^[t] 1779) = step^[t] 1779 :=
  absurd hr (by decide)
private theorem exists_1780 (hr : 1780 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1780 ∧ step^[p] (step^[t] 1780) = step^[t] 1780 :=
  absurd hr (by decide)
private theorem exists_1781 (hr : 1781 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1781 ∧ step^[p] (step^[t] 1781) = step^[t] 1781 :=
  absurd hr (by decide)
private theorem exists_1782 (hr : 1782 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1782 ∧ step^[p] (step^[t] 1782) = step^[t] 1782 :=
  absurd hr (by decide)
private theorem exists_1783 (hr : 1783 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1783 ∧ step^[p] (step^[t] 1783) = step^[t] 1783 :=
  absurd hr (by decide)
private theorem exists_1784 (hr : 1784 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1784 ∧ step^[p] (step^[t] 1784) = step^[t] 1784 :=
  absurd hr (by decide)
private theorem exists_1785 (hr : 1785 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1785 ∧ step^[p] (step^[t] 1785) = step^[t] 1785 :=
  absurd hr (by decide)
private theorem exists_1786 (hr : 1786 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1786 ∧ step^[p] (step^[t] 1786) = step^[t] 1786 :=
  absurd hr (by decide)
private theorem exists_1787 (hr : 1787 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1787 ∧ step^[p] (step^[t] 1787) = step^[t] 1787 :=
  absurd hr (by decide)
private theorem exists_1788 (hr : 1788 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1788 ∧ step^[p] (step^[t] 1788) = step^[t] 1788 :=
  absurd hr (by decide)
private theorem exists_1789 (hr : 1789 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1789 ∧ step^[p] (step^[t] 1789) = step^[t] 1789 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1789 = 762435) (by decide : step^[15] 762435 = 12973085)) (step_trans (by decide : step^[15] 12973085 = 353173) (by decide : step^[15] 353173 = 48090))) (step_trans (step_trans (by decide : step^[15] 48090 = 163685) (by decide : step^[15] 163685 = 2785085)) (step_trans (by decide : step^[15] 2785085 = 15164) (by decide : step^[15] 15164 = 85)))) (by decide : step^[1] 85 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_1790 (hr : 1790 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1790 ∧ step^[p] (step^[t] 1790) = step^[t] 1790 :=
  absurd hr (by decide)
private theorem exists_1791 (hr : 1791 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1791 ∧ step^[p] (step^[t] 1791) = step^[t] 1791 :=
  absurd hr (by decide)
private theorem exists_1792 (hr : 1792 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1792 ∧ step^[p] (step^[t] 1792) = step^[t] 1792 :=
  absurd hr (by decide)
private theorem exists_1793 (hr : 1793 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1793 ∧ step^[p] (step^[t] 1793) = step^[t] 1793 :=
  absurd hr (by decide)
private theorem exists_1794 (hr : 1794 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1794 ∧ step^[p] (step^[t] 1794) = step^[t] 1794 :=
  absurd hr (by decide)
private theorem exists_1795 (hr : 1795 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1795 ∧ step^[p] (step^[t] 1795) = step^[t] 1795 :=
  absurd hr (by decide)
private theorem exists_1796 (hr : 1796 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1796 ∧ step^[p] (step^[t] 1796) = step^[t] 1796 :=
  absurd hr (by decide)
private theorem exists_1797 (hr : 1797 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1797 ∧ step^[p] (step^[t] 1797) = step^[t] 1797 :=
  absurd hr (by decide)
private theorem exists_1798 (hr : 1798 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1798 ∧ step^[p] (step^[t] 1798) = step^[t] 1798 :=
  absurd hr (by decide)
private theorem exists_1799 (hr : 1799 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1799 ∧ step^[p] (step^[t] 1799) = step^[t] 1799 :=
  absurd hr (by decide)
private theorem exists_1800 (hr : 1800 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1800 ∧ step^[p] (step^[t] 1800) = step^[t] 1800 :=
  absurd hr (by decide)
private theorem exists_1801 (hr : 1801 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1801 ∧ step^[p] (step^[t] 1801) = step^[t] 1801 :=
  absurd hr (by decide)
private theorem exists_1802 (hr : 1802 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1802 ∧ step^[p] (step^[t] 1802) = step^[t] 1802 :=
  absurd hr (by decide)
private theorem exists_1803 (hr : 1803 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1803 ∧ step^[p] (step^[t] 1803) = step^[t] 1803 :=
  absurd hr (by decide)
private theorem exists_1804 (hr : 1804 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1804 ∧ step^[p] (step^[t] 1804) = step^[t] 1804 :=
  absurd hr (by decide)
private theorem exists_1805 (hr : 1805 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1805 ∧ step^[p] (step^[t] 1805) = step^[t] 1805 :=
  absurd hr (by decide)
private theorem exists_1806 (hr : 1806 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1806 ∧ step^[p] (step^[t] 1806) = step^[t] 1806 :=
  absurd hr (by decide)
private theorem exists_1807 (hr : 1807 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1807 ∧ step^[p] (step^[t] 1807) = step^[t] 1807 :=
  absurd hr (by decide)
private theorem exists_1808 (hr : 1808 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1808 ∧ step^[p] (step^[t] 1808) = step^[t] 1808 :=
  absurd hr (by decide)
private theorem exists_1809 (hr : 1809 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1809 ∧ step^[p] (step^[t] 1809) = step^[t] 1809 :=
  absurd hr (by decide)
private theorem exists_1810 (hr : 1810 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1810 ∧ step^[p] (step^[t] 1810) = step^[t] 1810 :=
  absurd hr (by decide)
private theorem exists_1811 (hr : 1811 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1811 ∧ step^[p] (step^[t] 1811) = step^[t] 1811 :=
  absurd hr (by decide)
private theorem exists_1812 (hr : 1812 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1812 ∧ step^[p] (step^[t] 1812) = step^[t] 1812 :=
  absurd hr (by decide)
private theorem exists_1813 (hr : 1813 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1813 ∧ step^[p] (step^[t] 1813) = step^[t] 1813 :=
  absurd hr (by decide)
private theorem exists_1814 (hr : 1814 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1814 ∧ step^[p] (step^[t] 1814) = step^[t] 1814 :=
  absurd hr (by decide)
private theorem exists_1815 (hr : 1815 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1815 ∧ step^[p] (step^[t] 1815) = step^[t] 1815 :=
  absurd hr (by decide)
private theorem exists_1816 (hr : 1816 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1816 ∧ step^[p] (step^[t] 1816) = step^[t] 1816 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1816 = 6195) (by decide : step^[15] 6195 = 848)) (by decide : step^[9] 848 = 135)) (step_trans (step_trans (step_trans (by decide : step^[15] 135 = 3685) (by decide : step^[15] 3685 = 62975)) (step_trans (by decide : step^[15] 62975 = 1071539) (by decide : step^[15] 1071539 = 29225))) (step_trans (step_trans (by decide : step^[15] 29225 = 497325) (by decide : step^[15] 497325 = 2710)) (by decide : step^[13] 2710 = 135)))
private theorem exists_1817 (hr : 1817 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1817 ∧ step^[p] (step^[t] 1817) = step^[t] 1817 :=
  absurd hr (by decide)
private theorem exists_1818 (hr : 1818 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1818 ∧ step^[p] (step^[t] 1818) = step^[t] 1818 :=
  absurd hr (by decide)
private theorem exists_1819 (hr : 1819 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1819 ∧ step^[p] (step^[t] 1819) = step^[t] 1819 :=
  absurd hr (by decide)
private theorem exists_1820 (hr : 1820 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1820 ∧ step^[p] (step^[t] 1820) = step^[t] 1820 :=
  absurd hr (by decide)
private theorem exists_1821 (hr : 1821 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1821 ∧ step^[p] (step^[t] 1821) = step^[t] 1821 :=
  absurd hr (by decide)
private theorem exists_1822 (hr : 1822 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1822 ∧ step^[p] (step^[t] 1822) = step^[t] 1822 :=
  absurd hr (by decide)
private theorem exists_1823 (hr : 1823 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1823 ∧ step^[p] (step^[t] 1823) = step^[t] 1823 :=
  absurd hr (by decide)
private theorem exists_1824 (hr : 1824 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1824 ∧ step^[p] (step^[t] 1824) = step^[t] 1824 :=
  absurd hr (by decide)
private theorem exists_1825 (hr : 1825 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1825 ∧ step^[p] (step^[t] 1825) = step^[t] 1825 :=
  absurd hr (by decide)
private theorem exists_1826 (hr : 1826 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1826 ∧ step^[p] (step^[t] 1826) = step^[t] 1826 :=
  absurd hr (by decide)
private theorem exists_1827 (hr : 1827 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1827 ∧ step^[p] (step^[t] 1827) = step^[t] 1827 :=
  absurd hr (by decide)
private theorem exists_1828 (hr : 1828 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1828 ∧ step^[p] (step^[t] 1828) = step^[t] 1828 :=
  absurd hr (by decide)
private theorem exists_1829 (hr : 1829 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1829 ∧ step^[p] (step^[t] 1829) = step^[t] 1829 :=
  absurd hr (by decide)
private theorem exists_1830 (hr : 1830 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1830 ∧ step^[p] (step^[t] 1830) = step^[t] 1830 :=
  absurd hr (by decide)
private theorem exists_1831 (hr : 1831 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1831 ∧ step^[p] (step^[t] 1831) = step^[t] 1831 :=
  absurd hr (by decide)
private theorem exists_1832 (hr : 1832 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1832 ∧ step^[p] (step^[t] 1832) = step^[t] 1832 :=
  absurd hr (by decide)
private theorem exists_1833 (hr : 1833 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1833 ∧ step^[p] (step^[t] 1833) = step^[t] 1833 :=
  absurd hr (by decide)
private theorem exists_1834 (hr : 1834 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1834 ∧ step^[p] (step^[t] 1834) = step^[t] 1834 :=
  absurd hr (by decide)
private theorem exists_1835 (hr : 1835 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1835 ∧ step^[p] (step^[t] 1835) = step^[t] 1835 :=
  absurd hr (by decide)
private theorem exists_1836 (hr : 1836 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1836 ∧ step^[p] (step^[t] 1836) = step^[t] 1836 :=
  absurd hr (by decide)
private theorem exists_1837 (hr : 1837 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1837 ∧ step^[p] (step^[t] 1837) = step^[t] 1837 :=
  absurd hr (by decide)
private theorem exists_1838 (hr : 1838 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1838 ∧ step^[p] (step^[t] 1838) = step^[t] 1838 :=
  absurd hr (by decide)
private theorem exists_1839 (hr : 1839 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1839 ∧ step^[p] (step^[t] 1839) = step^[t] 1839 :=
  absurd hr (by decide)
private theorem exists_1840 (hr : 1840 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1840 ∧ step^[p] (step^[t] 1840) = step^[t] 1840 :=
  absurd hr (by decide)
private theorem exists_1841 (hr : 1841 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1841 ∧ step^[p] (step^[t] 1841) = step^[t] 1841 :=
  absurd hr (by decide)
private theorem exists_1842 (hr : 1842 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1842 ∧ step^[p] (step^[t] 1842) = step^[t] 1842 :=
  absurd hr (by decide)
private theorem exists_1843 (hr : 1843 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1843 ∧ step^[p] (step^[t] 1843) = step^[t] 1843 :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1843 = 6310) (by decide : step^[7] 6310 = 225519)) (step_trans (step_trans (step_trans (by decide : step^[15] 225519 = 153499) (by decide : step^[15] 153499 = 20934)) (step_trans (by decide : step^[15] 20934 = 34) (by decide : step^[15] 34 = 3165))) (step_trans (step_trans (by decide : step^[15] 3165 = 1349825) (by decide : step^[15] 1349825 = 36747)) (by decide : step^[13] 36747 = 225519)))
private theorem exists_1844 (hr : 1844 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1844 ∧ step^[p] (step^[t] 1844) = step^[t] 1844 :=
  absurd hr (by decide)
private theorem exists_1845 (hr : 1845 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1845 ∧ step^[p] (step^[t] 1845) = step^[t] 1845 :=
  absurd hr (by decide)
private theorem exists_1846 (hr : 1846 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1846 ∧ step^[p] (step^[t] 1846) = step^[t] 1846 :=
  absurd hr (by decide)
private theorem exists_1847 (hr : 1847 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1847 ∧ step^[p] (step^[t] 1847) = step^[t] 1847 :=
  absurd hr (by decide)
private theorem exists_1848 (hr : 1848 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1848 ∧ step^[p] (step^[t] 1848) = step^[t] 1848 :=
  absurd hr (by decide)
private theorem exists_1849 (hr : 1849 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1849 ∧ step^[p] (step^[t] 1849) = step^[t] 1849 :=
  absurd hr (by decide)
private theorem exists_1850 (hr : 1850 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1850 ∧ step^[p] (step^[t] 1850) = step^[t] 1850 :=
  absurd hr (by decide)
private theorem exists_1851 (hr : 1851 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1851 ∧ step^[p] (step^[t] 1851) = step^[t] 1851 :=
  absurd hr (by decide)
private theorem exists_1852 (hr : 1852 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1852 ∧ step^[p] (step^[t] 1852) = step^[t] 1852 :=
  absurd hr (by decide)
private theorem exists_1853 (hr : 1853 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1853 ∧ step^[p] (step^[t] 1853) = step^[t] 1853 :=
  absurd hr (by decide)
private theorem exists_1854 (hr : 1854 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1854 ∧ step^[p] (step^[t] 1854) = step^[t] 1854 :=
  absurd hr (by decide)
private theorem exists_1855 (hr : 1855 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1855 ∧ step^[p] (step^[t] 1855) = step^[t] 1855 :=
  absurd hr (by decide)
private theorem exists_1856 (hr : 1856 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1856 ∧ step^[p] (step^[t] 1856) = step^[t] 1856 :=
  absurd hr (by decide)
private theorem exists_1857 (hr : 1857 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1857 ∧ step^[p] (step^[t] 1857) = step^[t] 1857 :=
  absurd hr (by decide)
private theorem exists_1858 (hr : 1858 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1858 ∧ step^[p] (step^[t] 1858) = step^[t] 1858 :=
  absurd hr (by decide)
private theorem exists_1859 (hr : 1859 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1859 ∧ step^[p] (step^[t] 1859) = step^[t] 1859 :=
  absurd hr (by decide)
private theorem exists_1860 (hr : 1860 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1860 ∧ step^[p] (step^[t] 1860) = step^[t] 1860 :=
  absurd hr (by decide)
private theorem exists_1861 (hr : 1861 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1861 ∧ step^[p] (step^[t] 1861) = step^[t] 1861 :=
  absurd hr (by decide)
private theorem exists_1862 (hr : 1862 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1862 ∧ step^[p] (step^[t] 1862) = step^[t] 1862 :=
  absurd hr (by decide)
private theorem exists_1863 (hr : 1863 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1863 ∧ step^[p] (step^[t] 1863) = step^[t] 1863 :=
  absurd hr (by decide)
private theorem exists_1864 (hr : 1864 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1864 ∧ step^[p] (step^[t] 1864) = step^[t] 1864 :=
  absurd hr (by decide)
private theorem exists_1865 (hr : 1865 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1865 ∧ step^[p] (step^[t] 1865) = step^[t] 1865 :=
  absurd hr (by decide)
private theorem exists_1866 (hr : 1866 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1866 ∧ step^[p] (step^[t] 1866) = step^[t] 1866 :=
  absurd hr (by decide)
private theorem exists_1867 (hr : 1867 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1867 ∧ step^[p] (step^[t] 1867) = step^[t] 1867 :=
  absurd hr (by decide)
private theorem exists_1868 (hr : 1868 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1868 ∧ step^[p] (step^[t] 1868) = step^[t] 1868 :=
  absurd hr (by decide)
private theorem exists_1869 (hr : 1869 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1869 ∧ step^[p] (step^[t] 1869) = step^[t] 1869 :=
  absurd hr (by decide)
private theorem exists_1870 (hr : 1870 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1870 ∧ step^[p] (step^[t] 1870) = step^[t] 1870 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1870 = 6375) (by decide : step^[15] 6375 = 870)) (step_trans (by decide : step^[15] 870 = 794) (by decide : step^[4] 794 = 6144))) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1871 (hr : 1871 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1871 ∧ step^[p] (step^[t] 1871) = step^[t] 1871 :=
  absurd hr (by decide)
private theorem exists_1872 (hr : 1872 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1872 ∧ step^[p] (step^[t] 1872) = step^[t] 1872 :=
  absurd hr (by decide)
private theorem exists_1873 (hr : 1873 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1873 ∧ step^[p] (step^[t] 1873) = step^[t] 1873 :=
  absurd hr (by decide)
private theorem exists_1874 (hr : 1874 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1874 ∧ step^[p] (step^[t] 1874) = step^[t] 1874 :=
  absurd hr (by decide)
private theorem exists_1875 (hr : 1875 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1875 ∧ step^[p] (step^[t] 1875) = step^[t] 1875 :=
  absurd hr (by decide)
private theorem exists_1876 (hr : 1876 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1876 ∧ step^[p] (step^[t] 1876) = step^[t] 1876 :=
  absurd hr (by decide)
private theorem exists_1877 (hr : 1877 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1877 ∧ step^[p] (step^[t] 1877) = step^[t] 1877 :=
  absurd hr (by decide)
private theorem exists_1878 (hr : 1878 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1878 ∧ step^[p] (step^[t] 1878) = step^[t] 1878 :=
  absurd hr (by decide)
private theorem exists_1879 (hr : 1879 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1879 ∧ step^[p] (step^[t] 1879) = step^[t] 1879 :=
  absurd hr (by decide)
private theorem exists_1880 (hr : 1880 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1880 ∧ step^[p] (step^[t] 1880) = step^[t] 1880 :=
  absurd hr (by decide)
private theorem exists_1881 (hr : 1881 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1881 ∧ step^[p] (step^[t] 1881) = step^[t] 1881 :=
  absurd hr (by decide)
private theorem exists_1882 (hr : 1882 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1882 ∧ step^[p] (step^[t] 1882) = step^[t] 1882 :=
  absurd hr (by decide)
private theorem exists_1883 (hr : 1883 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1883 ∧ step^[p] (step^[t] 1883) = step^[t] 1883 :=
  absurd hr (by decide)
private theorem exists_1884 (hr : 1884 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1884 ∧ step^[p] (step^[t] 1884) = step^[t] 1884 :=
  absurd hr (by decide)
private theorem exists_1885 (hr : 1885 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1885 ∧ step^[p] (step^[t] 1885) = step^[t] 1885 :=
  absurd hr (by decide)
private theorem exists_1886 (hr : 1886 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1886 ∧ step^[p] (step^[t] 1886) = step^[t] 1886 :=
  absurd hr (by decide)
private theorem exists_1887 (hr : 1887 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1887 ∧ step^[p] (step^[t] 1887) = step^[t] 1887 :=
  absurd hr (by decide)
private theorem exists_1888 (hr : 1888 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1888 ∧ step^[p] (step^[t] 1888) = step^[t] 1888 :=
  absurd hr (by decide)
private theorem exists_1889 (hr : 1889 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1889 ∧ step^[p] (step^[t] 1889) = step^[t] 1889 :=
  absurd hr (by decide)
private theorem exists_1890 (hr : 1890 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1890 ∧ step^[p] (step^[t] 1890) = step^[t] 1890 :=
  absurd hr (by decide)
private theorem exists_1891 (hr : 1891 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1891 ∧ step^[p] (step^[t] 1891) = step^[t] 1891 :=
  absurd hr (by decide)
private theorem exists_1892 (hr : 1892 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1892 ∧ step^[p] (step^[t] 1892) = step^[t] 1892 :=
  absurd hr (by decide)
private theorem exists_1893 (hr : 1893 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1893 ∧ step^[p] (step^[t] 1893) = step^[t] 1893 :=
  absurd hr (by decide)
private theorem exists_1894 (hr : 1894 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1894 ∧ step^[p] (step^[t] 1894) = step^[t] 1894 :=
  absurd hr (by decide)
private theorem exists_1895 (hr : 1895 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1895 ∧ step^[p] (step^[t] 1895) = step^[t] 1895 :=
  absurd hr (by decide)
private theorem exists_1896 (hr : 1896 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1896 ∧ step^[p] (step^[t] 1896) = step^[t] 1896 :=
  absurd hr (by decide)
private theorem exists_1897 (hr : 1897 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1897 ∧ step^[p] (step^[t] 1897) = step^[t] 1897 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1897 = 6470) (by decide : step^[15] 6470 = 935)) (step_trans (by decide : step^[15] 935 = 16023) (by decide : step^[15] 16023 = 54684))) (by decide : step^[15] 54684 = 60)) (by decide : step^[3] 60 = 60)
private theorem exists_1898 (hr : 1898 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1898 ∧ step^[p] (step^[t] 1898) = step^[t] 1898 :=
  absurd hr (by decide)
private theorem exists_1899 (hr : 1899 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1899 ∧ step^[p] (step^[t] 1899) = step^[t] 1899 :=
  absurd hr (by decide)
private theorem exists_1900 (hr : 1900 % 27 = 7) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1900 ∧ step^[p] (step^[t] 1900) = step^[t] 1900 :=
  absurd hr (by decide)

private theorem block_1751_1775 (n : ℕ) (hlo : 1751 ≤ n) (hhi : n ≤ 1775) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1776_1800 (n : ℕ) (hlo : 1776 ≤ n) (hhi : n ≤ 1800) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1801_1825 (n : ℕ) (hlo : 1801 ≤ n) (hhi : n ≤ 1825) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1826_1850 (n : ℕ) (hlo : 1826 ≤ n) (hhi : n ≤ 1850) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1851_1875 (n : ℕ) (hlo : 1851 ≤ n) (hhi : n ≤ 1875) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
private theorem block_1876_1900 (n : ℕ) (hlo : 1876 ≤ n) (hhi : n ≤ 1900) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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

private theorem of_range (n : ℕ) (hlo : 1751 ≤ n) (hN : n ≤ 1900) (h0 : n % 27 = 7) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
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

def H1 : Prop := ∀ n : ℕ, 1750 < n → n ≤ 1900 → n % 27 = 7 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1900 < n → n % 27 = 7 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1751 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1900
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H4_R1_H1_R1_H2_R1_H2_R1
