import OMAReductions.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a353313.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1 at n = 1856 (cases in [1707, 1856]). -/

namespace OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a353313

private lemma step_trans {k1 k2 x y z : ℕ} (h1 : step^[k1] x = y) (h2 : step^[k2] y = z) :
    step^[k1 + k2] x = z := by
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma mk_cycle {n t p y : ℕ} (hp : 0 < p) (h3 : 3 ∣ y)
    (ht : step^[t] n = y) (hper : step^[p] y = y) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n :=
  ⟨t, p, hp, ht ▸ h3, by rw [ht, hper]⟩

private theorem exists_1707 (hr : 1707 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1707 ∧ step^[p] (step^[t] 1707) = step^[t] 1707 :=
  absurd hr (by decide)
private theorem exists_1708 (hr : 1708 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1708 ∧ step^[p] (step^[t] 1708) = step^[t] 1708 :=
  absurd hr (by decide)
private theorem exists_1709 (hr : 1709 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1709 ∧ step^[p] (step^[t] 1709) = step^[t] 1709 :=
  absurd hr (by decide)
private theorem exists_1710 (hr : 1710 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1710 ∧ step^[p] (step^[t] 1710) = step^[t] 1710 :=
  absurd hr (by decide)
private theorem exists_1711 (hr : 1711 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1711 ∧ step^[p] (step^[t] 1711) = step^[t] 1711 :=
  absurd hr (by decide)
private theorem exists_1712 (hr : 1712 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1712 ∧ step^[p] (step^[t] 1712) = step^[t] 1712 :=
  absurd hr (by decide)
private theorem exists_1713 (hr : 1713 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1713 ∧ step^[p] (step^[t] 1713) = step^[t] 1713 :=
  absurd hr (by decide)
private theorem exists_1714 (hr : 1714 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1714 ∧ step^[p] (step^[t] 1714) = step^[t] 1714 :=
  absurd hr (by decide)
private theorem exists_1715 (hr : 1715 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1715 ∧ step^[p] (step^[t] 1715) = step^[t] 1715 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1715 = 29409) (by decide : step^[15] 29409 = 2502644)) (step_trans (by decide : step^[15] 2502644 = 42581540) (by decide : step^[15] 42581540 = 28980290))) (step_trans (step_trans (by decide : step^[15] 28980290 = 3944709) (by decide : step^[15] 3944709 = 13423710)) (step_trans (by decide : step^[15] 13423710 = 9135974) (by decide : step^[15] 9135974 = 777224059)))) (step_trans (step_trans (step_trans (by decide : step^[15] 777224059 = 4231726) (by decide : step^[15] 4231726 = 2880060)) (step_trans (by decide : step^[15] 2880060 = 9800673) (by decide : step^[15] 9800673 = 427))) (step_trans (step_trans (by decide : step^[15] 427 = 1560) (by decide : step^[15] 1560 = 5341)) (step_trans (by decide : step^[15] 5341 = 18228) (by decide : step^[14] 18228 = 60))))) (by decide : step^[3] 60 = 60)
private theorem exists_1716 (hr : 1716 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1716 ∧ step^[p] (step^[t] 1716) = step^[t] 1716 :=
  absurd hr (by decide)
private theorem exists_1717 (hr : 1717 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1717 ∧ step^[p] (step^[t] 1717) = step^[t] 1717 :=
  absurd hr (by decide)
private theorem exists_1718 (hr : 1718 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1718 ∧ step^[p] (step^[t] 1718) = step^[t] 1718 :=
  absurd hr (by decide)
private theorem exists_1719 (hr : 1719 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1719 ∧ step^[p] (step^[t] 1719) = step^[t] 1719 :=
  absurd hr (by decide)
private theorem exists_1720 (hr : 1720 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1720 ∧ step^[p] (step^[t] 1720) = step^[t] 1720 :=
  absurd hr (by decide)
private theorem exists_1721 (hr : 1721 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1721 ∧ step^[p] (step^[t] 1721) = step^[t] 1721 :=
  absurd hr (by decide)
private theorem exists_1722 (hr : 1722 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1722 ∧ step^[p] (step^[t] 1722) = step^[t] 1722 :=
  absurd hr (by decide)
private theorem exists_1723 (hr : 1723 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1723 ∧ step^[p] (step^[t] 1723) = step^[t] 1723 :=
  absurd hr (by decide)
private theorem exists_1724 (hr : 1724 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1724 ∧ step^[p] (step^[t] 1724) = step^[t] 1724 :=
  absurd hr (by decide)
private theorem exists_1725 (hr : 1725 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1725 ∧ step^[p] (step^[t] 1725) = step^[t] 1725 :=
  absurd hr (by decide)
private theorem exists_1726 (hr : 1726 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1726 ∧ step^[p] (step^[t] 1726) = step^[t] 1726 :=
  absurd hr (by decide)
private theorem exists_1727 (hr : 1727 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1727 ∧ step^[p] (step^[t] 1727) = step^[t] 1727 :=
  absurd hr (by decide)
private theorem exists_1728 (hr : 1728 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1728 ∧ step^[p] (step^[t] 1728) = step^[t] 1728 :=
  absurd hr (by decide)
private theorem exists_1729 (hr : 1729 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1729 ∧ step^[p] (step^[t] 1729) = step^[t] 1729 :=
  absurd hr (by decide)
private theorem exists_1730 (hr : 1730 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1730 ∧ step^[p] (step^[t] 1730) = step^[t] 1730 :=
  absurd hr (by decide)
private theorem exists_1731 (hr : 1731 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1731 ∧ step^[p] (step^[t] 1731) = step^[t] 1731 :=
  absurd hr (by decide)
private theorem exists_1732 (hr : 1732 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1732 ∧ step^[p] (step^[t] 1732) = step^[t] 1732 :=
  absurd hr (by decide)
private theorem exists_1733 (hr : 1733 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1733 ∧ step^[p] (step^[t] 1733) = step^[t] 1733 :=
  absurd hr (by decide)
private theorem exists_1734 (hr : 1734 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1734 ∧ step^[p] (step^[t] 1734) = step^[t] 1734 :=
  absurd hr (by decide)
private theorem exists_1735 (hr : 1735 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1735 ∧ step^[p] (step^[t] 1735) = step^[t] 1735 :=
  absurd hr (by decide)
private theorem exists_1736 (hr : 1736 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1736 ∧ step^[p] (step^[t] 1736) = step^[t] 1736 :=
  absurd hr (by decide)
private theorem exists_1737 (hr : 1737 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1737 ∧ step^[p] (step^[t] 1737) = step^[t] 1737 :=
  absurd hr (by decide)
private theorem exists_1738 (hr : 1738 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1738 ∧ step^[p] (step^[t] 1738) = step^[t] 1738 :=
  absurd hr (by decide)
private theorem exists_1739 (hr : 1739 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1739 ∧ step^[p] (step^[t] 1739) = step^[t] 1739 :=
  absurd hr (by decide)
private theorem exists_1740 (hr : 1740 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1740 ∧ step^[p] (step^[t] 1740) = step^[t] 1740 :=
  absurd hr (by decide)
private theorem exists_1741 (hr : 1741 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1741 ∧ step^[p] (step^[t] 1741) = step^[t] 1741 :=
  absurd hr (by decide)
private theorem exists_1742 (hr : 1742 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1742 ∧ step^[p] (step^[t] 1742) = step^[t] 1742 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (by decide : step^[15] 1742 = 29710) (by decide : step^[15] 29710 = 505590)) (step_trans (by decide : step^[15] 505590 = 68835) (by decide : step^[15] 68835 = 1909))) (step_trans (step_trans (by decide : step^[15] 1909 = 162810) (by decide : step^[15] 162810 = 909)) (by decide : step^[12] 909 = 144))) (by decide : step^[6] 144 = 144)
private theorem exists_1743 (hr : 1743 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1743 ∧ step^[p] (step^[t] 1743) = step^[t] 1743 :=
  absurd hr (by decide)
private theorem exists_1744 (hr : 1744 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1744 ∧ step^[p] (step^[t] 1744) = step^[t] 1744 :=
  absurd hr (by decide)
private theorem exists_1745 (hr : 1745 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1745 ∧ step^[p] (step^[t] 1745) = step^[t] 1745 :=
  absurd hr (by decide)
private theorem exists_1746 (hr : 1746 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1746 ∧ step^[p] (step^[t] 1746) = step^[t] 1746 :=
  absurd hr (by decide)
private theorem exists_1747 (hr : 1747 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1747 ∧ step^[p] (step^[t] 1747) = step^[t] 1747 :=
  absurd hr (by decide)
private theorem exists_1748 (hr : 1748 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1748 ∧ step^[p] (step^[t] 1748) = step^[t] 1748 :=
  absurd hr (by decide)
private theorem exists_1749 (hr : 1749 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1749 ∧ step^[p] (step^[t] 1749) = step^[t] 1749 :=
  absurd hr (by decide)
private theorem exists_1750 (hr : 1750 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1750 ∧ step^[p] (step^[t] 1750) = step^[t] 1750 :=
  absurd hr (by decide)
private theorem exists_1751 (hr : 1751 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1751 ∧ step^[p] (step^[t] 1751) = step^[t] 1751 :=
  absurd hr (by decide)
private theorem exists_1752 (hr : 1752 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1752 ∧ step^[p] (step^[t] 1752) = step^[t] 1752 :=
  absurd hr (by decide)
private theorem exists_1753 (hr : 1753 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1753 ∧ step^[p] (step^[t] 1753) = step^[t] 1753 :=
  absurd hr (by decide)
private theorem exists_1754 (hr : 1754 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1754 ∧ step^[p] (step^[t] 1754) = step^[t] 1754 :=
  absurd hr (by decide)
private theorem exists_1755 (hr : 1755 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1755 ∧ step^[p] (step^[t] 1755) = step^[t] 1755 :=
  absurd hr (by decide)
private theorem exists_1756 (hr : 1756 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1756 ∧ step^[p] (step^[t] 1756) = step^[t] 1756 :=
  absurd hr (by decide)
private theorem exists_1757 (hr : 1757 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1757 ∧ step^[p] (step^[t] 1757) = step^[t] 1757 :=
  absurd hr (by decide)
private theorem exists_1758 (hr : 1758 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1758 ∧ step^[p] (step^[t] 1758) = step^[t] 1758 :=
  absurd hr (by decide)
private theorem exists_1759 (hr : 1759 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1759 ∧ step^[p] (step^[t] 1759) = step^[t] 1759 :=
  absurd hr (by decide)
private theorem exists_1760 (hr : 1760 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1760 ∧ step^[p] (step^[t] 1760) = step^[t] 1760 :=
  absurd hr (by decide)
private theorem exists_1761 (hr : 1761 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1761 ∧ step^[p] (step^[t] 1761) = step^[t] 1761 :=
  absurd hr (by decide)
private theorem exists_1762 (hr : 1762 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1762 ∧ step^[p] (step^[t] 1762) = step^[t] 1762 :=
  absurd hr (by decide)
private theorem exists_1763 (hr : 1763 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1763 ∧ step^[p] (step^[t] 1763) = step^[t] 1763 :=
  absurd hr (by decide)
private theorem exists_1764 (hr : 1764 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1764 ∧ step^[p] (step^[t] 1764) = step^[t] 1764 :=
  absurd hr (by decide)
private theorem exists_1765 (hr : 1765 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1765 ∧ step^[p] (step^[t] 1765) = step^[t] 1765 :=
  absurd hr (by decide)
private theorem exists_1766 (hr : 1766 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1766 ∧ step^[p] (step^[t] 1766) = step^[t] 1766 :=
  absurd hr (by decide)
private theorem exists_1767 (hr : 1767 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1767 ∧ step^[p] (step^[t] 1767) = step^[t] 1767 :=
  absurd hr (by decide)
private theorem exists_1768 (hr : 1768 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1768 ∧ step^[p] (step^[t] 1768) = step^[t] 1768 :=
  absurd hr (by decide)
private theorem exists_1769 (hr : 1769 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1769 ∧ step^[p] (step^[t] 1769) = step^[t] 1769 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (by decide : step^[15] 1769 = 6030) (by decide : step^[15] 6030 = 170)) (by decide : step^[9] 170 = 144)) (by decide : step^[6] 144 = 144)
private theorem exists_1770 (hr : 1770 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1770 ∧ step^[p] (step^[t] 1770) = step^[t] 1770 :=
  absurd hr (by decide)
private theorem exists_1771 (hr : 1771 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1771 ∧ step^[p] (step^[t] 1771) = step^[t] 1771 :=
  absurd hr (by decide)
private theorem exists_1772 (hr : 1772 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1772 ∧ step^[p] (step^[t] 1772) = step^[t] 1772 :=
  absurd hr (by decide)
private theorem exists_1773 (hr : 1773 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1773 ∧ step^[p] (step^[t] 1773) = step^[t] 1773 :=
  absurd hr (by decide)
private theorem exists_1774 (hr : 1774 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1774 ∧ step^[p] (step^[t] 1774) = step^[t] 1774 :=
  absurd hr (by decide)
private theorem exists_1775 (hr : 1775 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1775 ∧ step^[p] (step^[t] 1775) = step^[t] 1775 :=
  absurd hr (by decide)
private theorem exists_1776 (hr : 1776 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1776 ∧ step^[p] (step^[t] 1776) = step^[t] 1776 :=
  absurd hr (by decide)
private theorem exists_1777 (hr : 1777 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1777 ∧ step^[p] (step^[t] 1777) = step^[t] 1777 :=
  absurd hr (by decide)
private theorem exists_1778 (hr : 1778 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1778 ∧ step^[p] (step^[t] 1778) = step^[t] 1778 :=
  absurd hr (by decide)
private theorem exists_1779 (hr : 1779 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1779 ∧ step^[p] (step^[t] 1779) = step^[t] 1779 :=
  absurd hr (by decide)
private theorem exists_1780 (hr : 1780 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1780 ∧ step^[p] (step^[t] 1780) = step^[t] 1780 :=
  absurd hr (by decide)
private theorem exists_1781 (hr : 1781 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1781 ∧ step^[p] (step^[t] 1781) = step^[t] 1781 :=
  absurd hr (by decide)
private theorem exists_1782 (hr : 1782 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1782 ∧ step^[p] (step^[t] 1782) = step^[t] 1782 :=
  absurd hr (by decide)
private theorem exists_1783 (hr : 1783 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1783 ∧ step^[p] (step^[t] 1783) = step^[t] 1783 :=
  absurd hr (by decide)
private theorem exists_1784 (hr : 1784 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1784 ∧ step^[p] (step^[t] 1784) = step^[t] 1784 :=
  absurd hr (by decide)
private theorem exists_1785 (hr : 1785 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1785 ∧ step^[p] (step^[t] 1785) = step^[t] 1785 :=
  absurd hr (by decide)
private theorem exists_1786 (hr : 1786 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1786 ∧ step^[p] (step^[t] 1786) = step^[t] 1786 :=
  absurd hr (by decide)
private theorem exists_1787 (hr : 1787 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1787 ∧ step^[p] (step^[t] 1787) = step^[t] 1787 :=
  absurd hr (by decide)
private theorem exists_1788 (hr : 1788 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1788 ∧ step^[p] (step^[t] 1788) = step^[t] 1788 :=
  absurd hr (by decide)
private theorem exists_1789 (hr : 1789 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1789 ∧ step^[p] (step^[t] 1789) = step^[t] 1789 :=
  absurd hr (by decide)
private theorem exists_1790 (hr : 1790 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1790 ∧ step^[p] (step^[t] 1790) = step^[t] 1790 :=
  absurd hr (by decide)
private theorem exists_1791 (hr : 1791 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1791 ∧ step^[p] (step^[t] 1791) = step^[t] 1791 :=
  absurd hr (by decide)
private theorem exists_1792 (hr : 1792 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1792 ∧ step^[p] (step^[t] 1792) = step^[t] 1792 :=
  absurd hr (by decide)
private theorem exists_1793 (hr : 1793 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1793 ∧ step^[p] (step^[t] 1793) = step^[t] 1793 :=
  absurd hr (by decide)
private theorem exists_1794 (hr : 1794 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1794 ∧ step^[p] (step^[t] 1794) = step^[t] 1794 :=
  absurd hr (by decide)
private theorem exists_1795 (hr : 1795 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1795 ∧ step^[p] (step^[t] 1795) = step^[t] 1795 :=
  absurd hr (by decide)
private theorem exists_1796 (hr : 1796 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1796 ∧ step^[p] (step^[t] 1796) = step^[t] 1796 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1796 = 1234) (by decide : step^[15] 1234 = 105309)) (step_trans (by decide : step^[15] 105309 = 14340) (by decide : step^[15] 14340 = 398))) (step_trans (step_trans (by decide : step^[15] 398 = 278) (by decide : step^[15] 278 = 210)) (step_trans (by decide : step^[15] 210 = 18685) (by decide : step^[15] 18685 = 2548)))) (step_trans (by decide : step^[15] 2548 = 1740) (by decide : step^[6] 1740 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1797 (hr : 1797 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1797 ∧ step^[p] (step^[t] 1797) = step^[t] 1797 :=
  absurd hr (by decide)
private theorem exists_1798 (hr : 1798 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1798 ∧ step^[p] (step^[t] 1798) = step^[t] 1798 :=
  absurd hr (by decide)
private theorem exists_1799 (hr : 1799 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1799 ∧ step^[p] (step^[t] 1799) = step^[t] 1799 :=
  absurd hr (by decide)
private theorem exists_1800 (hr : 1800 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1800 ∧ step^[p] (step^[t] 1800) = step^[t] 1800 :=
  absurd hr (by decide)
private theorem exists_1801 (hr : 1801 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1801 ∧ step^[p] (step^[t] 1801) = step^[t] 1801 :=
  absurd hr (by decide)
private theorem exists_1802 (hr : 1802 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1802 ∧ step^[p] (step^[t] 1802) = step^[t] 1802 :=
  absurd hr (by decide)
private theorem exists_1803 (hr : 1803 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1803 ∧ step^[p] (step^[t] 1803) = step^[t] 1803 :=
  absurd hr (by decide)
private theorem exists_1804 (hr : 1804 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1804 ∧ step^[p] (step^[t] 1804) = step^[t] 1804 :=
  absurd hr (by decide)
private theorem exists_1805 (hr : 1805 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1805 ∧ step^[p] (step^[t] 1805) = step^[t] 1805 :=
  absurd hr (by decide)
private theorem exists_1806 (hr : 1806 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1806 ∧ step^[p] (step^[t] 1806) = step^[t] 1806 :=
  absurd hr (by decide)
private theorem exists_1807 (hr : 1807 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1807 ∧ step^[p] (step^[t] 1807) = step^[t] 1807 :=
  absurd hr (by decide)
private theorem exists_1808 (hr : 1808 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1808 ∧ step^[p] (step^[t] 1808) = step^[t] 1808 :=
  absurd hr (by decide)
private theorem exists_1809 (hr : 1809 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1809 ∧ step^[p] (step^[t] 1809) = step^[t] 1809 :=
  absurd hr (by decide)
private theorem exists_1810 (hr : 1810 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1810 ∧ step^[p] (step^[t] 1810) = step^[t] 1810 :=
  absurd hr (by decide)
private theorem exists_1811 (hr : 1811 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1811 ∧ step^[p] (step^[t] 1811) = step^[t] 1811 :=
  absurd hr (by decide)
private theorem exists_1812 (hr : 1812 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1812 ∧ step^[p] (step^[t] 1812) = step^[t] 1812 :=
  absurd hr (by decide)
private theorem exists_1813 (hr : 1813 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1813 ∧ step^[p] (step^[t] 1813) = step^[t] 1813 :=
  absurd hr (by decide)
private theorem exists_1814 (hr : 1814 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1814 ∧ step^[p] (step^[t] 1814) = step^[t] 1814 :=
  absurd hr (by decide)
private theorem exists_1815 (hr : 1815 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1815 ∧ step^[p] (step^[t] 1815) = step^[t] 1815 :=
  absurd hr (by decide)
private theorem exists_1816 (hr : 1816 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1816 ∧ step^[p] (step^[t] 1816) = step^[t] 1816 :=
  absurd hr (by decide)
private theorem exists_1817 (hr : 1817 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1817 ∧ step^[p] (step^[t] 1817) = step^[t] 1817 :=
  absurd hr (by decide)
private theorem exists_1818 (hr : 1818 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1818 ∧ step^[p] (step^[t] 1818) = step^[t] 1818 :=
  absurd hr (by decide)
private theorem exists_1819 (hr : 1819 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1819 ∧ step^[p] (step^[t] 1819) = step^[t] 1819 :=
  absurd hr (by decide)
private theorem exists_1820 (hr : 1820 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1820 ∧ step^[p] (step^[t] 1820) = step^[t] 1820 :=
  absurd hr (by decide)
private theorem exists_1821 (hr : 1821 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1821 ∧ step^[p] (step^[t] 1821) = step^[t] 1821 :=
  absurd hr (by decide)
private theorem exists_1822 (hr : 1822 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1822 ∧ step^[p] (step^[t] 1822) = step^[t] 1822 :=
  absurd hr (by decide)
private theorem exists_1823 (hr : 1823 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1823 ∧ step^[p] (step^[t] 1823) = step^[t] 1823 :=
  mk_cycle (by omega) (by decide) (step_trans (by decide : step^[15] 1823 = 10) (by decide : step^[12] 10 = 6144)) (step_trans (step_trans (step_trans (by decide : step^[15] 6144 = 104960) (by decide : step^[15] 104960 = 1785900)) (step_trans (by decide : step^[15] 1785900 = 48710) (by decide : step^[15] 48710 = 165775))) (step_trans (step_trans (by decide : step^[15] 165775 = 4519) (by decide : step^[15] 4519 = 5)) (by decide : step^[13] 5 = 6144)))
private theorem exists_1824 (hr : 1824 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1824 ∧ step^[p] (step^[t] 1824) = step^[t] 1824 :=
  absurd hr (by decide)
private theorem exists_1825 (hr : 1825 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1825 ∧ step^[p] (step^[t] 1825) = step^[t] 1825 :=
  absurd hr (by decide)
private theorem exists_1826 (hr : 1826 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1826 ∧ step^[p] (step^[t] 1826) = step^[t] 1826 :=
  absurd hr (by decide)
private theorem exists_1827 (hr : 1827 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1827 ∧ step^[p] (step^[t] 1827) = step^[t] 1827 :=
  absurd hr (by decide)
private theorem exists_1828 (hr : 1828 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1828 ∧ step^[p] (step^[t] 1828) = step^[t] 1828 :=
  absurd hr (by decide)
private theorem exists_1829 (hr : 1829 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1829 ∧ step^[p] (step^[t] 1829) = step^[t] 1829 :=
  absurd hr (by decide)
private theorem exists_1830 (hr : 1830 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1830 ∧ step^[p] (step^[t] 1830) = step^[t] 1830 :=
  absurd hr (by decide)
private theorem exists_1831 (hr : 1831 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1831 ∧ step^[p] (step^[t] 1831) = step^[t] 1831 :=
  absurd hr (by decide)
private theorem exists_1832 (hr : 1832 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1832 ∧ step^[p] (step^[t] 1832) = step^[t] 1832 :=
  absurd hr (by decide)
private theorem exists_1833 (hr : 1833 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1833 ∧ step^[p] (step^[t] 1833) = step^[t] 1833 :=
  absurd hr (by decide)
private theorem exists_1834 (hr : 1834 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1834 ∧ step^[p] (step^[t] 1834) = step^[t] 1834 :=
  absurd hr (by decide)
private theorem exists_1835 (hr : 1835 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1835 ∧ step^[p] (step^[t] 1835) = step^[t] 1835 :=
  absurd hr (by decide)
private theorem exists_1836 (hr : 1836 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1836 ∧ step^[p] (step^[t] 1836) = step^[t] 1836 :=
  absurd hr (by decide)
private theorem exists_1837 (hr : 1837 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1837 ∧ step^[p] (step^[t] 1837) = step^[t] 1837 :=
  absurd hr (by decide)
private theorem exists_1838 (hr : 1838 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1838 ∧ step^[p] (step^[t] 1838) = step^[t] 1838 :=
  absurd hr (by decide)
private theorem exists_1839 (hr : 1839 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1839 ∧ step^[p] (step^[t] 1839) = step^[t] 1839 :=
  absurd hr (by decide)
private theorem exists_1840 (hr : 1840 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1840 ∧ step^[p] (step^[t] 1840) = step^[t] 1840 :=
  absurd hr (by decide)
private theorem exists_1841 (hr : 1841 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1841 ∧ step^[p] (step^[t] 1841) = step^[t] 1841 :=
  absurd hr (by decide)
private theorem exists_1842 (hr : 1842 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1842 ∧ step^[p] (step^[t] 1842) = step^[t] 1842 :=
  absurd hr (by decide)
private theorem exists_1843 (hr : 1843 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1843 ∧ step^[p] (step^[t] 1843) = step^[t] 1843 :=
  absurd hr (by decide)
private theorem exists_1844 (hr : 1844 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1844 ∧ step^[p] (step^[t] 1844) = step^[t] 1844 :=
  absurd hr (by decide)
private theorem exists_1845 (hr : 1845 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1845 ∧ step^[p] (step^[t] 1845) = step^[t] 1845 :=
  absurd hr (by decide)
private theorem exists_1846 (hr : 1846 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1846 ∧ step^[p] (step^[t] 1846) = step^[t] 1846 :=
  absurd hr (by decide)
private theorem exists_1847 (hr : 1847 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1847 ∧ step^[p] (step^[t] 1847) = step^[t] 1847 :=
  absurd hr (by decide)
private theorem exists_1848 (hr : 1848 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1848 ∧ step^[p] (step^[t] 1848) = step^[t] 1848 :=
  absurd hr (by decide)
private theorem exists_1849 (hr : 1849 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1849 ∧ step^[p] (step^[t] 1849) = step^[t] 1849 :=
  absurd hr (by decide)
private theorem exists_1850 (hr : 1850 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1850 ∧ step^[p] (step^[t] 1850) = step^[t] 1850 :=
  mk_cycle (by omega) (by decide) (step_trans (step_trans (step_trans (step_trans (step_trans (by decide : step^[15] 1850 = 31528) (by decide : step^[15] 31528 = 536534)) (step_trans (by decide : step^[15] 536534 = 365174) (by decide : step^[15] 365174 = 49715))) (step_trans (step_trans (by decide : step^[15] 49715 = 1369) (by decide : step^[15] 1369 = 583809)) (step_trans (by decide : step^[15] 583809 = 9933419) (by decide : step^[15] 9933419 = 33802604)))) (step_trans (step_trans (step_trans (by decide : step^[15] 33802604 = 23005494) (by decide : step^[15] 23005494 = 626294)) (step_trans (by decide : step^[15] 626294 = 10656194) (by decide : step^[15] 10656194 = 181310820))) (step_trans (step_trans (by decide : step^[15] 181310820 = 24679421) (by decide : step^[15] 24679421 = 3359294)) (step_trans (by decide : step^[15] 3359294 = 2286298) (by decide : step^[15] 2286298 = 62244))))) (step_trans (step_trans (step_trans (by decide : step^[15] 62244 = 70) (by decide : step^[15] 70 = 31144)) (step_trans (by decide : step^[15] 31144 = 4249) (by decide : step^[15] 4249 = 580))) (by decide : step^[5] 580 = 60))) (by decide : step^[3] 60 = 60)
private theorem exists_1851 (hr : 1851 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1851 ∧ step^[p] (step^[t] 1851) = step^[t] 1851 :=
  absurd hr (by decide)
private theorem exists_1852 (hr : 1852 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1852 ∧ step^[p] (step^[t] 1852) = step^[t] 1852 :=
  absurd hr (by decide)
private theorem exists_1853 (hr : 1853 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1853 ∧ step^[p] (step^[t] 1853) = step^[t] 1853 :=
  absurd hr (by decide)
private theorem exists_1854 (hr : 1854 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1854 ∧ step^[p] (step^[t] 1854) = step^[t] 1854 :=
  absurd hr (by decide)
private theorem exists_1855 (hr : 1855 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1855 ∧ step^[p] (step^[t] 1855) = step^[t] 1855 :=
  absurd hr (by decide)
private theorem exists_1856 (hr : 1856 % 27 = 14) : ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] 1856 ∧ step^[p] (step^[t] 1856) = step^[t] 1856 :=
  absurd hr (by decide)

private theorem block_1707_1731 (n : ℕ) (hlo : 1707 ≤ n) (hhi : n ≤ 1731) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1707 h0
  · exact exists_1708 h0
  · exact exists_1709 h0
  · exact exists_1710 h0
  · exact exists_1711 h0
  · exact exists_1712 h0
  · exact exists_1713 h0
  · exact exists_1714 h0
  · exact exists_1715 h0
  · exact exists_1716 h0
  · exact exists_1717 h0
  · exact exists_1718 h0
  · exact exists_1719 h0
  · exact exists_1720 h0
  · exact exists_1721 h0
  · exact exists_1722 h0
  · exact exists_1723 h0
  · exact exists_1724 h0
  · exact exists_1725 h0
  · exact exists_1726 h0
  · exact exists_1727 h0
  · exact exists_1728 h0
  · exact exists_1729 h0
  · exact exists_1730 h0
  · exact exists_1731 h0
private theorem block_1732_1756 (n : ℕ) (hlo : 1732 ≤ n) (hhi : n ≤ 1756) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
  · exact exists_1732 h0
  · exact exists_1733 h0
  · exact exists_1734 h0
  · exact exists_1735 h0
  · exact exists_1736 h0
  · exact exists_1737 h0
  · exact exists_1738 h0
  · exact exists_1739 h0
  · exact exists_1740 h0
  · exact exists_1741 h0
  · exact exists_1742 h0
  · exact exists_1743 h0
  · exact exists_1744 h0
  · exact exists_1745 h0
  · exact exists_1746 h0
  · exact exists_1747 h0
  · exact exists_1748 h0
  · exact exists_1749 h0
  · exact exists_1750 h0
  · exact exists_1751 h0
  · exact exists_1752 h0
  · exact exists_1753 h0
  · exact exists_1754 h0
  · exact exists_1755 h0
  · exact exists_1756 h0
private theorem block_1757_1781 (n : ℕ) (hlo : 1757 ≤ n) (hhi : n ≤ 1781) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1776 h0
  · exact exists_1777 h0
  · exact exists_1778 h0
  · exact exists_1779 h0
  · exact exists_1780 h0
  · exact exists_1781 h0
private theorem block_1782_1806 (n : ℕ) (hlo : 1782 ≤ n) (hhi : n ≤ 1806) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1801 h0
  · exact exists_1802 h0
  · exact exists_1803 h0
  · exact exists_1804 h0
  · exact exists_1805 h0
  · exact exists_1806 h0
private theorem block_1807_1831 (n : ℕ) (hlo : 1807 ≤ n) (hhi : n ≤ 1831) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1826 h0
  · exact exists_1827 h0
  · exact exists_1828 h0
  · exact exists_1829 h0
  · exact exists_1830 h0
  · exact exists_1831 h0
private theorem block_1832_1856 (n : ℕ) (hlo : 1832 ≤ n) (hhi : n ≤ 1856) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  interval_cases n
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
  · exact exists_1851 h0
  · exact exists_1852 h0
  · exact exists_1853 h0
  · exact exists_1854 h0
  · exact exists_1855 h0
  · exact exists_1856 h0

private theorem of_range (n : ℕ) (hlo : 1707 ≤ n) (hN : n ≤ 1856) (h0 : n % 27 = 14) :
    ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n := by
  rcases Nat.lt_or_ge n 1732 with h1732 | h1732
  · exact block_1707_1731 n hlo (Nat.lt_succ_iff.mp h1732) h0
  rcases Nat.lt_or_ge n 1757 with h1757 | h1757
  · exact block_1732_1756 n h1732 (Nat.lt_succ_iff.mp h1757) h0
  rcases Nat.lt_or_ge n 1782 with h1782 | h1782
  · exact block_1757_1781 n h1757 (Nat.lt_succ_iff.mp h1782) h0
  rcases Nat.lt_or_ge n 1807 with h1807 | h1807
  · exact block_1782_1806 n h1782 (Nat.lt_succ_iff.mp h1807) h0
  rcases Nat.lt_or_ge n 1832 with h1832 | h1832
  · exact block_1807_1831 n h1807 (Nat.lt_succ_iff.mp h1832) h0
  exact block_1832_1856 n h1832 hN h0

def H1 : Prop := ∀ n : ℕ, 1706 < n → n ≤ 1856 → n % 27 = 14 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

def H2 : Prop := ∀ n : ℕ, 1856 < n → n % 27 = 14 → ∃ t p : ℕ, 0 < p ∧ 3 ∣ step^[t] n ∧ step^[p] (step^[t] n) = step^[t] n

theorem H1_holds : H1 := by
  intro n hlo hhi h0
  have hl : 1707 ≤ n := by omega
  exact of_range n hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo a0
  by_cases hle : n ≤ 1856
  · exact h1 n hlo hle a0
  · exact h2 n (by omega) a0

end OMA.R_oeis_a353313_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
