import OMAReductions.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1900 (cases in [1751, 1900]). -/

namespace OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1751 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1751*(1751+1) ∧ 1751*(1751+1) < q ∧ q-p < 1751 :=
  ⟨3066067, 3067777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1752*(1752+1) ∧ 1752*(1752+1) < q ∧ q-p < 1752 :=
  ⟨3069529, 3071261, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1753*(1753+1) ∧ 1753*(1753+1) < q ∧ q-p < 1753 :=
  ⟨3073027, 3074777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1754*(1754+1) ∧ 1754*(1754+1) < q ∧ q-p < 1754 :=
  ⟨3076589, 3078329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1755*(1755+1) ∧ 1755*(1755+1) < q ∧ q-p < 1755 :=
  ⟨3080093, 3081797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1756*(1756+1) ∧ 1756*(1756+1) < q ∧ q-p < 1756 :=
  ⟨3083581, 3085297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1757*(1757+1) ∧ 1757*(1757+1) < q ∧ q-p < 1757 :=
  ⟨3087053, 3088807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1758*(1758+1) ∧ 1758*(1758+1) < q ∧ q-p < 1758 :=
  ⟨3090599, 3092347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1759*(1759+1) ∧ 1759*(1759+1) < q ∧ q-p < 1759 :=
  ⟨3094099, 3095849, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1760*(1760+1) ∧ 1760*(1760+1) < q ∧ q-p < 1760 :=
  ⟨3097631, 3099367, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1761*(1761+1) ∧ 1761*(1761+1) < q ∧ q-p < 1761 :=
  ⟨3101141, 3102889, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1762*(1762+1) ∧ 1762*(1762+1) < q ∧ q-p < 1762 :=
  ⟨3104669, 3106421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1763*(1763+1) ∧ 1763*(1763+1) < q ∧ q-p < 1763 :=
  ⟨3108199, 3109937, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1764*(1764+1) ∧ 1764*(1764+1) < q ∧ q-p < 1764 :=
  ⟨3111721, 3113471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1765*(1765+1) ∧ 1765*(1765+1) < q ∧ q-p < 1765 :=
  ⟨3115237, 3116999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1766*(1766+1) ∧ 1766*(1766+1) < q ∧ q-p < 1766 :=
  ⟨3118763, 3120527, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1767*(1767+1) ∧ 1767*(1767+1) < q ∧ q-p < 1767 :=
  ⟨3122299, 3124057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1768*(1768+1) ∧ 1768*(1768+1) < q ∧ q-p < 1768 :=
  ⟨3125839, 3127601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1769*(1769+1) ∧ 1769*(1769+1) < q ∧ q-p < 1769 :=
  ⟨3129383, 3131137, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1770*(1770+1) ∧ 1770*(1770+1) < q ∧ q-p < 1770 :=
  ⟨3132907, 3134671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1771 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1771*(1771+1) ∧ 1771*(1771+1) < q ∧ q-p < 1771 :=
  ⟨3136457, 3138221, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1772*(1772+1) ∧ 1772*(1772+1) < q ∧ q-p < 1772 :=
  ⟨3139993, 3141763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1773 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1773*(1773+1) ∧ 1773*(1773+1) < q ∧ q-p < 1773 :=
  ⟨3143561, 3145327, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1774*(1774+1) ∧ 1774*(1774+1) < q ∧ q-p < 1774 :=
  ⟨3147097, 3148867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1775 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1775*(1775+1) ∧ 1775*(1775+1) < q ∧ q-p < 1775 :=
  ⟨3150671, 3152441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1776*(1776+1) ∧ 1776*(1776+1) < q ∧ q-p < 1776 :=
  ⟨3154187, 3155959, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1777 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1777*(1777+1) ∧ 1777*(1777+1) < q ∧ q-p < 1777 :=
  ⟨3157751, 3159517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1778*(1778+1) ∧ 1778*(1778+1) < q ∧ q-p < 1778 :=
  ⟨3161293, 3163067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1779 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1779*(1779+1) ∧ 1779*(1779+1) < q ∧ q-p < 1779 :=
  ⟨3164851, 3166627, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1780*(1780+1) ∧ 1780*(1780+1) < q ∧ q-p < 1780 :=
  ⟨3168449, 3170183, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1781 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1781*(1781+1) ∧ 1781*(1781+1) < q ∧ q-p < 1781 :=
  ⟨3171989, 3173761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1782*(1782+1) ∧ 1782*(1782+1) < q ∧ q-p < 1782 :=
  ⟨3175531, 3177311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1783 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1783*(1783+1) ∧ 1783*(1783+1) < q ∧ q-p < 1783 :=
  ⟨3179117, 3180893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1784*(1784+1) ∧ 1784*(1784+1) < q ∧ q-p < 1784 :=
  ⟨3182687, 3184469, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1785 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1785*(1785+1) ∧ 1785*(1785+1) < q ∧ q-p < 1785 :=
  ⟨3186263, 3188033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1786*(1786+1) ∧ 1786*(1786+1) < q ∧ q-p < 1786 :=
  ⟨3189811, 3191593, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1787 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1787*(1787+1) ∧ 1787*(1787+1) < q ∧ q-p < 1787 :=
  ⟨3193381, 3195161, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1788*(1788+1) ∧ 1788*(1788+1) < q ∧ q-p < 1788 :=
  ⟨3196951, 3198733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1789 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1789*(1789+1) ∧ 1789*(1789+1) < q ∧ q-p < 1789 :=
  ⟨3200543, 3202319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1790*(1790+1) ∧ 1790*(1790+1) < q ∧ q-p < 1790 :=
  ⟨3204127, 3205897, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1791 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1791*(1791+1) ∧ 1791*(1791+1) < q ∧ q-p < 1791 :=
  ⟨3207727, 3209509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1792*(1792+1) ∧ 1792*(1792+1) < q ∧ q-p < 1792 :=
  ⟨3211279, 3213059, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1793 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1793*(1793+1) ∧ 1793*(1793+1) < q ∧ q-p < 1793 :=
  ⟨3214867, 3216649, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1794*(1794+1) ∧ 1794*(1794+1) < q ∧ q-p < 1794 :=
  ⟨3218477, 3220267, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1795 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1795*(1795+1) ∧ 1795*(1795+1) < q ∧ q-p < 1795 :=
  ⟨3222053, 3223837, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1796*(1796+1) ∧ 1796*(1796+1) < q ∧ q-p < 1796 :=
  ⟨3225647, 3227417, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1797 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1797*(1797+1) ∧ 1797*(1797+1) < q ∧ q-p < 1797 :=
  ⟨3229231, 3231023, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1798*(1798+1) ∧ 1798*(1798+1) < q ∧ q-p < 1798 :=
  ⟨3232819, 3234611, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1799 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1799*(1799+1) ∧ 1799*(1799+1) < q ∧ q-p < 1799 :=
  ⟨3236423, 3238219, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1800*(1800+1) ∧ 1800*(1800+1) < q ∧ q-p < 1800 :=
  ⟨3240019, 3241801, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1801 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1801*(1801+1) ∧ 1801*(1801+1) < q ∧ q-p < 1801 :=
  ⟨3243629, 3245423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1802*(1802+1) ∧ 1802*(1802+1) < q ∧ q-p < 1802 :=
  ⟨3247243, 3249013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1803 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1803*(1803+1) ∧ 1803*(1803+1) < q ∧ q-p < 1803 :=
  ⟨3250817, 3252617, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1804*(1804+1) ∧ 1804*(1804+1) < q ∧ q-p < 1804 :=
  ⟨3254437, 3256229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1805 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1805*(1805+1) ∧ 1805*(1805+1) < q ∧ q-p < 1805 :=
  ⟨3258041, 3259843, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1806*(1806+1) ∧ 1806*(1806+1) < q ∧ q-p < 1806 :=
  ⟨3261641, 3263443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1807 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1807*(1807+1) ∧ 1807*(1807+1) < q ∧ q-p < 1807 :=
  ⟨3265331, 3267067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1808*(1808+1) ∧ 1808*(1808+1) < q ∧ q-p < 1808 :=
  ⟨3268891, 3270691, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1809 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1809*(1809+1) ∧ 1809*(1809+1) < q ∧ q-p < 1809 :=
  ⟨3272491, 3274291, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1810*(1810+1) ∧ 1810*(1810+1) < q ∧ q-p < 1810 :=
  ⟨3276107, 3277913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1811 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1811*(1811+1) ∧ 1811*(1811+1) < q ∧ q-p < 1811 :=
  ⟨3279737, 3281533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1812*(1812+1) ∧ 1812*(1812+1) < q ∧ q-p < 1812 :=
  ⟨3283361, 3285167, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1813 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1813*(1813+1) ∧ 1813*(1813+1) < q ∧ q-p < 1813 :=
  ⟨3286991, 3288787, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1814*(1814+1) ∧ 1814*(1814+1) < q ∧ q-p < 1814 :=
  ⟨3290641, 3292411, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1815 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1815*(1815+1) ∧ 1815*(1815+1) < q ∧ q-p < 1815 :=
  ⟨3294233, 3296047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1816*(1816+1) ∧ 1816*(1816+1) < q ∧ q-p < 1816 :=
  ⟨3297869, 3299677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1817 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1817*(1817+1) ∧ 1817*(1817+1) < q ∧ q-p < 1817 :=
  ⟨3301511, 3303319, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1818*(1818+1) ∧ 1818*(1818+1) < q ∧ q-p < 1818 :=
  ⟨3305147, 3306943, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1819 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1819*(1819+1) ∧ 1819*(1819+1) < q ∧ q-p < 1819 :=
  ⟨3308777, 3310589, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1820*(1820+1) ∧ 1820*(1820+1) < q ∧ q-p < 1820 :=
  ⟨3312451, 3314237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1821 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1821*(1821+1) ∧ 1821*(1821+1) < q ∧ q-p < 1821 :=
  ⟨3316057, 3317869, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1822*(1822+1) ∧ 1822*(1822+1) < q ∧ q-p < 1822 :=
  ⟨3319703, 3321517, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1823 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1823*(1823+1) ∧ 1823*(1823+1) < q ∧ q-p < 1823 :=
  ⟨3323399, 3325159, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1824*(1824+1) ∧ 1824*(1824+1) < q ∧ q-p < 1824 :=
  ⟨3327011, 3328807, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1825 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1825*(1825+1) ∧ 1825*(1825+1) < q ∧ q-p < 1825 :=
  ⟨3330659, 3332471, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1826*(1826+1) ∧ 1826*(1826+1) < q ∧ q-p < 1826 :=
  ⟨3334297, 3336103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1827 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1827*(1827+1) ∧ 1827*(1827+1) < q ∧ q-p < 1827 :=
  ⟨3337973, 3339797, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1828*(1828+1) ∧ 1828*(1828+1) < q ∧ q-p < 1828 :=
  ⟨3341599, 3343421, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1829 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1829*(1829+1) ∧ 1829*(1829+1) < q ∧ q-p < 1829 :=
  ⟨3345253, 3347081, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1830*(1830+1) ∧ 1830*(1830+1) < q ∧ q-p < 1830 :=
  ⟨3348913, 3350741, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1831 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1831*(1831+1) ∧ 1831*(1831+1) < q ∧ q-p < 1831 :=
  ⟨3352571, 3354397, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1832*(1832+1) ∧ 1832*(1832+1) < q ∧ q-p < 1832 :=
  ⟨3356237, 3358057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1833 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1833*(1833+1) ∧ 1833*(1833+1) < q ∧ q-p < 1833 :=
  ⟨3359921, 3361739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1834*(1834+1) ∧ 1834*(1834+1) < q ∧ q-p < 1834 :=
  ⟨3363571, 3365393, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1835 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1835*(1835+1) ∧ 1835*(1835+1) < q ∧ q-p < 1835 :=
  ⟨3367253, 3369073, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1836*(1836+1) ∧ 1836*(1836+1) < q ∧ q-p < 1836 :=
  ⟨3370907, 3372737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1837 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1837*(1837+1) ∧ 1837*(1837+1) < q ∧ q-p < 1837 :=
  ⟨3374599, 3376409, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1838*(1838+1) ∧ 1838*(1838+1) < q ∧ q-p < 1838 :=
  ⟨3378253, 3380089, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1839 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1839*(1839+1) ∧ 1839*(1839+1) < q ∧ q-p < 1839 :=
  ⟨3381971, 3383773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1840*(1840+1) ∧ 1840*(1840+1) < q ∧ q-p < 1840 :=
  ⟨3385609, 3387443, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1841 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1841*(1841+1) ∧ 1841*(1841+1) < q ∧ q-p < 1841 :=
  ⟨3389299, 3391123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1842*(1842+1) ∧ 1842*(1842+1) < q ∧ q-p < 1842 :=
  ⟨3392993, 3394813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1843 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1843*(1843+1) ∧ 1843*(1843+1) < q ∧ q-p < 1843 :=
  ⟨3396661, 3398497, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1844*(1844+1) ∧ 1844*(1844+1) < q ∧ q-p < 1844 :=
  ⟨3400379, 3402211, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1845 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1845*(1845+1) ∧ 1845*(1845+1) < q ∧ q-p < 1845 :=
  ⟨3404041, 3405881, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1846*(1846+1) ∧ 1846*(1846+1) < q ∧ q-p < 1846 :=
  ⟨3407743, 3409573, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1847 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1847*(1847+1) ∧ 1847*(1847+1) < q ∧ q-p < 1847 :=
  ⟨3411433, 3413257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1848*(1848+1) ∧ 1848*(1848+1) < q ∧ q-p < 1848 :=
  ⟨3415123, 3416953, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1849 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1849*(1849+1) ∧ 1849*(1849+1) < q ∧ q-p < 1849 :=
  ⟨3418829, 3420653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1850*(1850+1) ∧ 1850*(1850+1) < q ∧ q-p < 1850 :=
  ⟨3422519, 3424363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1851 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1851*(1851+1) ∧ 1851*(1851+1) < q ∧ q-p < 1851 :=
  ⟨3426217, 3428057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1852*(1852+1) ∧ 1852*(1852+1) < q ∧ q-p < 1852 :=
  ⟨3429961, 3431759, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1853 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1853*(1853+1) ∧ 1853*(1853+1) < q ∧ q-p < 1853 :=
  ⟨3433613, 3435463, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1854 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1854*(1854+1) ∧ 1854*(1854+1) < q ∧ q-p < 1854 :=
  ⟨3437353, 3439193, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1855 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1855*(1855+1) ∧ 1855*(1855+1) < q ∧ q-p < 1855 :=
  ⟨3441041, 3442883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1856*(1856+1) ∧ 1856*(1856+1) < q ∧ q-p < 1856 :=
  ⟨3444767, 3446609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1857 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1857*(1857+1) ∧ 1857*(1857+1) < q ∧ q-p < 1857 :=
  ⟨3448463, 3450311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1858*(1858+1) ∧ 1858*(1858+1) < q ∧ q-p < 1858 :=
  ⟨3452179, 3454027, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1859 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1859*(1859+1) ∧ 1859*(1859+1) < q ∧ q-p < 1859 :=
  ⟨3455909, 3457763, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1860*(1860+1) ∧ 1860*(1860+1) < q ∧ q-p < 1860 :=
  ⟨3459713, 3461509, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1861 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1861*(1861+1) ∧ 1861*(1861+1) < q ∧ q-p < 1861 :=
  ⟨3463357, 3465199, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1862*(1862+1) ∧ 1862*(1862+1) < q ∧ q-p < 1862 :=
  ⟨3467053, 3468911, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1863 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1863*(1863+1) ∧ 1863*(1863+1) < q ∧ q-p < 1863 :=
  ⟨3470821, 3472633, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1864 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1864*(1864+1) ∧ 1864*(1864+1) < q ∧ q-p < 1864 :=
  ⟨3474517, 3476377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1865 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1865*(1865+1) ∧ 1865*(1865+1) < q ∧ q-p < 1865 :=
  ⟨3478243, 3480101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1866*(1866+1) ∧ 1866*(1866+1) < q ∧ q-p < 1866 :=
  ⟨3481979, 3483839, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1867 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1867*(1867+1) ∧ 1867*(1867+1) < q ∧ q-p < 1867 :=
  ⟨3485737, 3487597, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1868 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1868*(1868+1) ∧ 1868*(1868+1) < q ∧ q-p < 1868 :=
  ⟨3489457, 3491311, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1869 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1869*(1869+1) ∧ 1869*(1869+1) < q ∧ q-p < 1869 :=
  ⟨3493183, 3495043, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1870 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1870*(1870+1) ∧ 1870*(1870+1) < q ∧ q-p < 1870 :=
  ⟨3496937, 3498773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1871 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1871*(1871+1) ∧ 1871*(1871+1) < q ∧ q-p < 1871 :=
  ⟨3500671, 3502519, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1872 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1872*(1872+1) ∧ 1872*(1872+1) < q ∧ q-p < 1872 :=
  ⟨3504419, 3506287, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1873 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1873*(1873+1) ∧ 1873*(1873+1) < q ∧ q-p < 1873 :=
  ⟨3508163, 3510029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1874 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1874*(1874+1) ∧ 1874*(1874+1) < q ∧ q-p < 1874 :=
  ⟨3511891, 3513761, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1875 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1875*(1875+1) ∧ 1875*(1875+1) < q ∧ q-p < 1875 :=
  ⟨3515657, 3517531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1876 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1876*(1876+1) ∧ 1876*(1876+1) < q ∧ q-p < 1876 :=
  ⟨3519413, 3521257, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1877 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1877*(1877+1) ∧ 1877*(1877+1) < q ∧ q-p < 1877 :=
  ⟨3523141, 3525017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1878 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1878*(1878+1) ∧ 1878*(1878+1) < q ∧ q-p < 1878 :=
  ⟨3526909, 3528773, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1879 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1879*(1879+1) ∧ 1879*(1879+1) < q ∧ q-p < 1879 :=
  ⟨3530647, 3532523, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1880 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1880*(1880+1) ∧ 1880*(1880+1) < q ∧ q-p < 1880 :=
  ⟨3534431, 3536303, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1881 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1881*(1881+1) ∧ 1881*(1881+1) < q ∧ q-p < 1881 :=
  ⟨3538187, 3540067, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1882 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1882*(1882+1) ∧ 1882*(1882+1) < q ∧ q-p < 1882 :=
  ⟨3541939, 3543811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1883 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1883*(1883+1) ∧ 1883*(1883+1) < q ∧ q-p < 1883 :=
  ⟨3545719, 3547591, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1884 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1884*(1884+1) ∧ 1884*(1884+1) < q ∧ q-p < 1884 :=
  ⟨3549509, 3551363, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1885 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1885*(1885+1) ∧ 1885*(1885+1) < q ∧ q-p < 1885 :=
  ⟨3553229, 3555113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1886 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1886*(1886+1) ∧ 1886*(1886+1) < q ∧ q-p < 1886 :=
  ⟨3556999, 3558883, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1887 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1887*(1887+1) ∧ 1887*(1887+1) < q ∧ q-p < 1887 :=
  ⟨3560779, 3562661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1888 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1888*(1888+1) ∧ 1888*(1888+1) < q ∧ q-p < 1888 :=
  ⟨3564557, 3566441, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1889 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1889*(1889+1) ∧ 1889*(1889+1) < q ∧ q-p < 1889 :=
  ⟨3568337, 3570223, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1890 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1890*(1890+1) ∧ 1890*(1890+1) < q ∧ q-p < 1890 :=
  ⟨3572131, 3574013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1891 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1891*(1891+1) ∧ 1891*(1891+1) < q ∧ q-p < 1891 :=
  ⟨3575909, 3577793, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1892 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1892*(1892+1) ∧ 1892*(1892+1) < q ∧ q-p < 1892 :=
  ⟨3579691, 3581579, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1893 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1893*(1893+1) ∧ 1893*(1893+1) < q ∧ q-p < 1893 :=
  ⟨3583529, 3585347, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1894 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1894*(1894+1) ∧ 1894*(1894+1) < q ∧ q-p < 1894 :=
  ⟨3587249, 3589133, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1895 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1895*(1895+1) ∧ 1895*(1895+1) < q ∧ q-p < 1895 :=
  ⟨3591047, 3592921, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1896 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1896*(1896+1) ∧ 1896*(1896+1) < q ∧ q-p < 1896 :=
  ⟨3594863, 3596731, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1897 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1897*(1897+1) ∧ 1897*(1897+1) < q ∧ q-p < 1897 :=
  ⟨3598643, 3600511, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1898 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1898*(1898+1) ∧ 1898*(1898+1) < q ∧ q-p < 1898 :=
  ⟨3602437, 3604309, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1899 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1899*(1899+1) ∧ 1899*(1899+1) < q ∧ q-p < 1899 :=
  ⟨3606223, 3608117, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1900 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1900*(1900+1) ∧ 1900*(1900+1) < q ∧ q-p < 1900 :=
  ⟨3610051, 3611941, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1751_1775 (k : ℕ) (hlo : 1751 ≤ k) (hhi : k ≤ 1775) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_1776_1800 (k : ℕ) (hlo : 1776 ≤ k) (hhi : k ≤ 1800) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_1801_1825 (k : ℕ) (hlo : 1801 ≤ k) (hhi : k ≤ 1825) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_1826_1850 (k : ℕ) (hlo : 1826 ≤ k) (hhi : k ≤ 1850) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_1851_1875 (k : ℕ) (hlo : 1851 ≤ k) (hhi : k ≤ 1875) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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
private theorem block_1876_1900 (k : ℕ) (hlo : 1876 ≤ k) (hhi : k ≤ 1900) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  interval_cases k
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

private theorem of_range (k : ℕ) (hlo : 1751 ≤ k) (hN : k ≤ 1900) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k := by
  rcases Nat.lt_or_ge k 1776 with h1776 | h1776
  · exact block_1751_1775 k hlo (Nat.lt_succ_iff.mp h1776)
  rcases Nat.lt_or_ge k 1801 with h1801 | h1801
  · exact block_1776_1800 k h1776 (Nat.lt_succ_iff.mp h1801)
  rcases Nat.lt_or_ge k 1826 with h1826 | h1826
  · exact block_1801_1825 k h1801 (Nat.lt_succ_iff.mp h1826)
  rcases Nat.lt_or_ge k 1851 with h1851 | h1851
  · exact block_1826_1850 k h1826 (Nat.lt_succ_iff.mp h1851)
  rcases Nat.lt_or_ge k 1876 with h1876 | h1876
  · exact block_1851_1875 k h1851 (Nat.lt_succ_iff.mp h1876)
  exact block_1876_1900 k h1876 hN

def H1 : Prop := ∀ k : ℕ, 1750 < k → k ≤ 1900 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 1900 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k*(k+1) ∧ k*(k+1) < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1751 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1900
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
