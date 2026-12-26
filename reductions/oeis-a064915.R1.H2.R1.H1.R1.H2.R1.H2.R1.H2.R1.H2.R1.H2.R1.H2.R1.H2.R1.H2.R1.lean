import OMAReductions.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a064915.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at m = 1850 (cases in [1701, 1850]). -/

namespace OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1701 (hd : (¬ 3 ∣ 1701)) : ∃ q : ℕ, q.Prime ∧ (2 * 1701 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1702 (hd : (¬ 3 ∣ 1702)) : ∃ q : ℕ, q.Prime ∧ (2 * 1702 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1703 (hd : (¬ 3 ∣ 1703)) : ∃ q : ℕ, q.Prime ∧ (2 * 1703 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1704 (hd : (¬ 3 ∣ 1704)) : ∃ q : ℕ, q.Prime ∧ (2 * 1704 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1705 (hd : (¬ 3 ∣ 1705)) : ∃ q : ℕ, q.Prime ∧ (2 * 1705 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1706 (hd : (¬ 3 ∣ 1706)) : ∃ q : ℕ, q.Prime ∧ (2 * 1706 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1707 (hd : (¬ 3 ∣ 1707)) : ∃ q : ℕ, q.Prime ∧ (2 * 1707 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1708 (hd : (¬ 3 ∣ 1708)) : ∃ q : ℕ, q.Prime ∧ (2 * 1708 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1709 (hd : (¬ 3 ∣ 1709)) : ∃ q : ℕ, q.Prime ∧ (2 * 1709 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1710 (hd : (¬ 3 ∣ 1710)) : ∃ q : ℕ, q.Prime ∧ (2 * 1710 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1711 (hd : (¬ 3 ∣ 1711)) : ∃ q : ℕ, q.Prime ∧ (2 * 1711 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1712 (hd : (¬ 3 ∣ 1712)) : ∃ q : ℕ, q.Prime ∧ (2 * 1712 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1713 (hd : (¬ 3 ∣ 1713)) : ∃ q : ℕ, q.Prime ∧ (2 * 1713 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1714 (hd : (¬ 3 ∣ 1714)) : ∃ q : ℕ, q.Prime ∧ (2 * 1714 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1715 (hd : (¬ 3 ∣ 1715)) : ∃ q : ℕ, q.Prime ∧ (2 * 1715 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1716 (hd : (¬ 3 ∣ 1716)) : ∃ q : ℕ, q.Prime ∧ (2 * 1716 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1717 (hd : (¬ 3 ∣ 1717)) : ∃ q : ℕ, q.Prime ∧ (2 * 1717 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1718 (hd : (¬ 3 ∣ 1718)) : ∃ q : ℕ, q.Prime ∧ (2 * 1718 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1719 (hd : (¬ 3 ∣ 1719)) : ∃ q : ℕ, q.Prime ∧ (2 * 1719 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1720 (hd : (¬ 3 ∣ 1720)) : ∃ q : ℕ, q.Prime ∧ (2 * 1720 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1721 (hd : (¬ 3 ∣ 1721)) : ∃ q : ℕ, q.Prime ∧ (2 * 1721 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1722 (hd : (¬ 3 ∣ 1722)) : ∃ q : ℕ, q.Prime ∧ (2 * 1722 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1723 (hd : (¬ 3 ∣ 1723)) : ∃ q : ℕ, q.Prime ∧ (2 * 1723 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1724 (hd : (¬ 3 ∣ 1724)) : ∃ q : ℕ, q.Prime ∧ (2 * 1724 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1725 (hd : (¬ 3 ∣ 1725)) : ∃ q : ℕ, q.Prime ∧ (2 * 1725 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1726 (hd : (¬ 3 ∣ 1726)) : ∃ q : ℕ, q.Prime ∧ (2 * 1726 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1727 (hd : (¬ 3 ∣ 1727)) : ∃ q : ℕ, q.Prime ∧ (2 * 1727 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1728 (hd : (¬ 3 ∣ 1728)) : ∃ q : ℕ, q.Prime ∧ (2 * 1728 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1729 (hd : (¬ 3 ∣ 1729)) : ∃ q : ℕ, q.Prime ∧ (2 * 1729 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1730 (hd : (¬ 3 ∣ 1730)) : ∃ q : ℕ, q.Prime ∧ (2 * 1730 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1731 (hd : (¬ 3 ∣ 1731)) : ∃ q : ℕ, q.Prime ∧ (2 * 1731 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1732 (hd : (¬ 3 ∣ 1732)) : ∃ q : ℕ, q.Prime ∧ (2 * 1732 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1733 (hd : (¬ 3 ∣ 1733)) : ∃ q : ℕ, q.Prime ∧ (2 * 1733 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1734 (hd : (¬ 3 ∣ 1734)) : ∃ q : ℕ, q.Prime ∧ (2 * 1734 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1735 (hd : (¬ 3 ∣ 1735)) : ∃ q : ℕ, q.Prime ∧ (2 * 1735 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1736 (hd : (¬ 3 ∣ 1736)) : ∃ q : ℕ, q.Prime ∧ (2 * 1736 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1737 (hd : (¬ 3 ∣ 1737)) : ∃ q : ℕ, q.Prime ∧ (2 * 1737 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1738 (hd : (¬ 3 ∣ 1738)) : ∃ q : ℕ, q.Prime ∧ (2 * 1738 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1739 (hd : (¬ 3 ∣ 1739)) : ∃ q : ℕ, q.Prime ∧ (2 * 1739 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1740 (hd : (¬ 3 ∣ 1740)) : ∃ q : ℕ, q.Prime ∧ (2 * 1740 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1741 (hd : (¬ 3 ∣ 1741)) : ∃ q : ℕ, q.Prime ∧ (2 * 1741 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1742 (hd : (¬ 3 ∣ 1742)) : ∃ q : ℕ, q.Prime ∧ (2 * 1742 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1743 (hd : (¬ 3 ∣ 1743)) : ∃ q : ℕ, q.Prime ∧ (2 * 1743 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1744 (hd : (¬ 3 ∣ 1744)) : ∃ q : ℕ, q.Prime ∧ (2 * 1744 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1745 (hd : (¬ 3 ∣ 1745)) : ∃ q : ℕ, q.Prime ∧ (2 * 1745 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1746 (hd : (¬ 3 ∣ 1746)) : ∃ q : ℕ, q.Prime ∧ (2 * 1746 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1747 (hd : (¬ 3 ∣ 1747)) : ∃ q : ℕ, q.Prime ∧ (2 * 1747 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1748 (hd : (¬ 3 ∣ 1748)) : ∃ q : ℕ, q.Prime ∧ (2 * 1748 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1749 (hd : (¬ 3 ∣ 1749)) : ∃ q : ℕ, q.Prime ∧ (2 * 1749 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1750 (hd : (¬ 3 ∣ 1750)) : ∃ q : ℕ, q.Prime ∧ (2 * 1750 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1751 (hd : (¬ 3 ∣ 1751)) : ∃ q : ℕ, q.Prime ∧ (2 * 1751 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1752 (hd : (¬ 3 ∣ 1752)) : ∃ q : ℕ, q.Prime ∧ (2 * 1752 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1753 (hd : (¬ 3 ∣ 1753)) : ∃ q : ℕ, q.Prime ∧ (2 * 1753 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1754 (hd : (¬ 3 ∣ 1754)) : ∃ q : ℕ, q.Prime ∧ (2 * 1754 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1755 (hd : (¬ 3 ∣ 1755)) : ∃ q : ℕ, q.Prime ∧ (2 * 1755 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1756 (hd : (¬ 3 ∣ 1756)) : ∃ q : ℕ, q.Prime ∧ (2 * 1756 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1757 (hd : (¬ 3 ∣ 1757)) : ∃ q : ℕ, q.Prime ∧ (2 * 1757 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1758 (hd : (¬ 3 ∣ 1758)) : ∃ q : ℕ, q.Prime ∧ (2 * 1758 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1759 (hd : (¬ 3 ∣ 1759)) : ∃ q : ℕ, q.Prime ∧ (2 * 1759 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1760 (hd : (¬ 3 ∣ 1760)) : ∃ q : ℕ, q.Prime ∧ (2 * 1760 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1761 (hd : (¬ 3 ∣ 1761)) : ∃ q : ℕ, q.Prime ∧ (2 * 1761 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1762 (hd : (¬ 3 ∣ 1762)) : ∃ q : ℕ, q.Prime ∧ (2 * 1762 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1763 (hd : (¬ 3 ∣ 1763)) : ∃ q : ℕ, q.Prime ∧ (2 * 1763 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1764 (hd : (¬ 3 ∣ 1764)) : ∃ q : ℕ, q.Prime ∧ (2 * 1764 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1765 (hd : (¬ 3 ∣ 1765)) : ∃ q : ℕ, q.Prime ∧ (2 * 1765 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1766 (hd : (¬ 3 ∣ 1766)) : ∃ q : ℕ, q.Prime ∧ (2 * 1766 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1767 (hd : (¬ 3 ∣ 1767)) : ∃ q : ℕ, q.Prime ∧ (2 * 1767 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1768 (hd : (¬ 3 ∣ 1768)) : ∃ q : ℕ, q.Prime ∧ (2 * 1768 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1769 (hd : (¬ 3 ∣ 1769)) : ∃ q : ℕ, q.Prime ∧ (2 * 1769 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1770 (hd : (¬ 3 ∣ 1770)) : ∃ q : ℕ, q.Prime ∧ (2 * 1770 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1771 (hd : (¬ 3 ∣ 1771)) : ∃ q : ℕ, q.Prime ∧ (2 * 1771 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1772 (hd : (¬ 3 ∣ 1772)) : ∃ q : ℕ, q.Prime ∧ (2 * 1772 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1773 (hd : (¬ 3 ∣ 1773)) : ∃ q : ℕ, q.Prime ∧ (2 * 1773 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1774 (hd : (¬ 3 ∣ 1774)) : ∃ q : ℕ, q.Prime ∧ (2 * 1774 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1775 (hd : (¬ 3 ∣ 1775)) : ∃ q : ℕ, q.Prime ∧ (2 * 1775 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1776 (hd : (¬ 3 ∣ 1776)) : ∃ q : ℕ, q.Prime ∧ (2 * 1776 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1777 (hd : (¬ 3 ∣ 1777)) : ∃ q : ℕ, q.Prime ∧ (2 * 1777 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1778 (hd : (¬ 3 ∣ 1778)) : ∃ q : ℕ, q.Prime ∧ (2 * 1778 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1779 (hd : (¬ 3 ∣ 1779)) : ∃ q : ℕ, q.Prime ∧ (2 * 1779 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1780 (hd : (¬ 3 ∣ 1780)) : ∃ q : ℕ, q.Prime ∧ (2 * 1780 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1781 (hd : (¬ 3 ∣ 1781)) : ∃ q : ℕ, q.Prime ∧ (2 * 1781 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1782 (hd : (¬ 3 ∣ 1782)) : ∃ q : ℕ, q.Prime ∧ (2 * 1782 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1783 (hd : (¬ 3 ∣ 1783)) : ∃ q : ℕ, q.Prime ∧ (2 * 1783 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1784 (hd : (¬ 3 ∣ 1784)) : ∃ q : ℕ, q.Prime ∧ (2 * 1784 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1785 (hd : (¬ 3 ∣ 1785)) : ∃ q : ℕ, q.Prime ∧ (2 * 1785 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1786 (hd : (¬ 3 ∣ 1786)) : ∃ q : ℕ, q.Prime ∧ (2 * 1786 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1787 (hd : (¬ 3 ∣ 1787)) : ∃ q : ℕ, q.Prime ∧ (2 * 1787 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1788 (hd : (¬ 3 ∣ 1788)) : ∃ q : ℕ, q.Prime ∧ (2 * 1788 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1789 (hd : (¬ 3 ∣ 1789)) : ∃ q : ℕ, q.Prime ∧ (2 * 1789 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1790 (hd : (¬ 3 ∣ 1790)) : ∃ q : ℕ, q.Prime ∧ (2 * 1790 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1791 (hd : (¬ 3 ∣ 1791)) : ∃ q : ℕ, q.Prime ∧ (2 * 1791 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1792 (hd : (¬ 3 ∣ 1792)) : ∃ q : ℕ, q.Prime ∧ (2 * 1792 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1793 (hd : (¬ 3 ∣ 1793)) : ∃ q : ℕ, q.Prime ∧ (2 * 1793 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1794 (hd : (¬ 3 ∣ 1794)) : ∃ q : ℕ, q.Prime ∧ (2 * 1794 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1795 (hd : (¬ 3 ∣ 1795)) : ∃ q : ℕ, q.Prime ∧ (2 * 1795 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1796 (hd : (¬ 3 ∣ 1796)) : ∃ q : ℕ, q.Prime ∧ (2 * 1796 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1797 (hd : (¬ 3 ∣ 1797)) : ∃ q : ℕ, q.Prime ∧ (2 * 1797 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1798 (hd : (¬ 3 ∣ 1798)) : ∃ q : ℕ, q.Prime ∧ (2 * 1798 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1799 (hd : (¬ 3 ∣ 1799)) : ∃ q : ℕ, q.Prime ∧ (2 * 1799 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1800 (hd : (¬ 3 ∣ 1800)) : ∃ q : ℕ, q.Prime ∧ (2 * 1800 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1801 (hd : (¬ 3 ∣ 1801)) : ∃ q : ℕ, q.Prime ∧ (2 * 1801 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1802 (hd : (¬ 3 ∣ 1802)) : ∃ q : ℕ, q.Prime ∧ (2 * 1802 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1803 (hd : (¬ 3 ∣ 1803)) : ∃ q : ℕ, q.Prime ∧ (2 * 1803 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1804 (hd : (¬ 3 ∣ 1804)) : ∃ q : ℕ, q.Prime ∧ (2 * 1804 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1805 (hd : (¬ 3 ∣ 1805)) : ∃ q : ℕ, q.Prime ∧ (2 * 1805 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1806 (hd : (¬ 3 ∣ 1806)) : ∃ q : ℕ, q.Prime ∧ (2 * 1806 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1807 (hd : (¬ 3 ∣ 1807)) : ∃ q : ℕ, q.Prime ∧ (2 * 1807 - q * 9).Prime :=
  ⟨17, by norm_num, by norm_num⟩
private theorem exists_1808 (hd : (¬ 3 ∣ 1808)) : ∃ q : ℕ, q.Prime ∧ (2 * 1808 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1809 (hd : (¬ 3 ∣ 1809)) : ∃ q : ℕ, q.Prime ∧ (2 * 1809 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1810 (hd : (¬ 3 ∣ 1810)) : ∃ q : ℕ, q.Prime ∧ (2 * 1810 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1811 (hd : (¬ 3 ∣ 1811)) : ∃ q : ℕ, q.Prime ∧ (2 * 1811 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1812 (hd : (¬ 3 ∣ 1812)) : ∃ q : ℕ, q.Prime ∧ (2 * 1812 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1813 (hd : (¬ 3 ∣ 1813)) : ∃ q : ℕ, q.Prime ∧ (2 * 1813 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1814 (hd : (¬ 3 ∣ 1814)) : ∃ q : ℕ, q.Prime ∧ (2 * 1814 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1815 (hd : (¬ 3 ∣ 1815)) : ∃ q : ℕ, q.Prime ∧ (2 * 1815 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1816 (hd : (¬ 3 ∣ 1816)) : ∃ q : ℕ, q.Prime ∧ (2 * 1816 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1817 (hd : (¬ 3 ∣ 1817)) : ∃ q : ℕ, q.Prime ∧ (2 * 1817 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1818 (hd : (¬ 3 ∣ 1818)) : ∃ q : ℕ, q.Prime ∧ (2 * 1818 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1819 (hd : (¬ 3 ∣ 1819)) : ∃ q : ℕ, q.Prime ∧ (2 * 1819 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1820 (hd : (¬ 3 ∣ 1820)) : ∃ q : ℕ, q.Prime ∧ (2 * 1820 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1821 (hd : (¬ 3 ∣ 1821)) : ∃ q : ℕ, q.Prime ∧ (2 * 1821 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1822 (hd : (¬ 3 ∣ 1822)) : ∃ q : ℕ, q.Prime ∧ (2 * 1822 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1823 (hd : (¬ 3 ∣ 1823)) : ∃ q : ℕ, q.Prime ∧ (2 * 1823 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1824 (hd : (¬ 3 ∣ 1824)) : ∃ q : ℕ, q.Prime ∧ (2 * 1824 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1825 (hd : (¬ 3 ∣ 1825)) : ∃ q : ℕ, q.Prime ∧ (2 * 1825 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1826 (hd : (¬ 3 ∣ 1826)) : ∃ q : ℕ, q.Prime ∧ (2 * 1826 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1827 (hd : (¬ 3 ∣ 1827)) : ∃ q : ℕ, q.Prime ∧ (2 * 1827 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1828 (hd : (¬ 3 ∣ 1828)) : ∃ q : ℕ, q.Prime ∧ (2 * 1828 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1829 (hd : (¬ 3 ∣ 1829)) : ∃ q : ℕ, q.Prime ∧ (2 * 1829 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1830 (hd : (¬ 3 ∣ 1830)) : ∃ q : ℕ, q.Prime ∧ (2 * 1830 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1831 (hd : (¬ 3 ∣ 1831)) : ∃ q : ℕ, q.Prime ∧ (2 * 1831 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1832 (hd : (¬ 3 ∣ 1832)) : ∃ q : ℕ, q.Prime ∧ (2 * 1832 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1833 (hd : (¬ 3 ∣ 1833)) : ∃ q : ℕ, q.Prime ∧ (2 * 1833 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1834 (hd : (¬ 3 ∣ 1834)) : ∃ q : ℕ, q.Prime ∧ (2 * 1834 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1835 (hd : (¬ 3 ∣ 1835)) : ∃ q : ℕ, q.Prime ∧ (2 * 1835 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1836 (hd : (¬ 3 ∣ 1836)) : ∃ q : ℕ, q.Prime ∧ (2 * 1836 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1837 (hd : (¬ 3 ∣ 1837)) : ∃ q : ℕ, q.Prime ∧ (2 * 1837 - q * 9).Prime :=
  ⟨13, by norm_num, by norm_num⟩
private theorem exists_1838 (hd : (¬ 3 ∣ 1838)) : ∃ q : ℕ, q.Prime ∧ (2 * 1838 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1839 (hd : (¬ 3 ∣ 1839)) : ∃ q : ℕ, q.Prime ∧ (2 * 1839 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1840 (hd : (¬ 3 ∣ 1840)) : ∃ q : ℕ, q.Prime ∧ (2 * 1840 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1841 (hd : (¬ 3 ∣ 1841)) : ∃ q : ℕ, q.Prime ∧ (2 * 1841 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1842 (hd : (¬ 3 ∣ 1842)) : ∃ q : ℕ, q.Prime ∧ (2 * 1842 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1843 (hd : (¬ 3 ∣ 1843)) : ∃ q : ℕ, q.Prime ∧ (2 * 1843 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1844 (hd : (¬ 3 ∣ 1844)) : ∃ q : ℕ, q.Prime ∧ (2 * 1844 - q * 9).Prime :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_1845 (hd : (¬ 3 ∣ 1845)) : ∃ q : ℕ, q.Prime ∧ (2 * 1845 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1846 (hd : (¬ 3 ∣ 1846)) : ∃ q : ℕ, q.Prime ∧ (2 * 1846 - q * 9).Prime :=
  ⟨11, by norm_num, by norm_num⟩
private theorem exists_1847 (hd : (¬ 3 ∣ 1847)) : ∃ q : ℕ, q.Prime ∧ (2 * 1847 - q * 9).Prime :=
  ⟨7, by norm_num, by norm_num⟩
private theorem exists_1848 (hd : (¬ 3 ∣ 1848)) : ∃ q : ℕ, q.Prime ∧ (2 * 1848 - q * 9).Prime :=
  absurd hd (by norm_num)
private theorem exists_1849 (hd : (¬ 3 ∣ 1849)) : ∃ q : ℕ, q.Prime ∧ (2 * 1849 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_1850 (hd : (¬ 3 ∣ 1850)) : ∃ q : ℕ, q.Prime ∧ (2 * 1850 - q * 9).Prime :=
  ⟨3, by norm_num, by norm_num⟩

private theorem block_1701_1725 (m : ℕ) (hlo : 1701 ≤ m) (hhi : m ≤ 1725) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1701 h0
  · exact exists_1702 h0
  · exact exists_1703 h0
  · exact exists_1704 h0
  · exact exists_1705 h0
  · exact exists_1706 h0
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
private theorem block_1726_1750 (m : ℕ) (hlo : 1726 ≤ m) (hhi : m ≤ 1750) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  interval_cases m
  · exact exists_1726 h0
  · exact exists_1727 h0
  · exact exists_1728 h0
  · exact exists_1729 h0
  · exact exists_1730 h0
  · exact exists_1731 h0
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
private theorem block_1751_1775 (m : ℕ) (hlo : 1751 ≤ m) (hhi : m ≤ 1775) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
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
private theorem block_1776_1800 (m : ℕ) (hlo : 1776 ≤ m) (hhi : m ≤ 1800) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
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
private theorem block_1801_1825 (m : ℕ) (hlo : 1801 ≤ m) (hhi : m ≤ 1825) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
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
private theorem block_1826_1850 (m : ℕ) (hlo : 1826 ≤ m) (hhi : m ≤ 1850) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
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

private theorem of_range (m : ℕ) (hlo : 1701 ≤ m) (hN : m ≤ 1850) (h0 : (¬ 3 ∣ m)) :
    ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime := by
  rcases Nat.lt_or_ge m 1726 with h1726 | h1726
  · exact block_1701_1725 m hlo (Nat.lt_succ_iff.mp h1726) h0
  rcases Nat.lt_or_ge m 1751 with h1751 | h1751
  · exact block_1726_1750 m h1726 (Nat.lt_succ_iff.mp h1751) h0
  rcases Nat.lt_or_ge m 1776 with h1776 | h1776
  · exact block_1751_1775 m h1751 (Nat.lt_succ_iff.mp h1776) h0
  rcases Nat.lt_or_ge m 1801 with h1801 | h1801
  · exact block_1776_1800 m h1776 (Nat.lt_succ_iff.mp h1801) h0
  rcases Nat.lt_or_ge m 1826 with h1826 | h1826
  · exact block_1801_1825 m h1801 (Nat.lt_succ_iff.mp h1826) h0
  exact block_1826_1850 m h1826 hN h0

def H1 : Prop := ∀ m : ℕ, 1700 < m → m ≤ 1850 → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

def H2 : Prop := ∀ m : ℕ, 1850 < m → (¬ 3 ∣ m) → ∃ q : ℕ, q.Prime ∧ (2 * m - q * 9).Prime

theorem H1_holds : H1 := by
  intro m hlo hhi h0
  have hl : 1701 ≤ m := by omega
  exact of_range m hl hhi h0

theorem main : H1 → H2 → OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo a0
  by_cases hle : m ≤ 1850
  · exact h1 m hlo hle a0
  · exact h2 m (by omega) a0

end OMA.R_oeis_a064915_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
