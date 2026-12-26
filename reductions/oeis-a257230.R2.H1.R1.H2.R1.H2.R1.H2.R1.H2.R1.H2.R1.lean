import OMAReductions.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Threshold split for H2 of oeis-a257230.R2.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1 at k = 1900 (cases in [1751, 1900]). -/

namespace OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1751 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1751^2 ∧ 1751^2 < q ∧ q-p < 1751 :=
  ⟨3064291, 3066017, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1752 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1752^2 ∧ 1752^2 < q ∧ q-p < 1752 :=
  ⟨3067783, 3069529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1753 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1753^2 ∧ 1753^2 < q ∧ q-p < 1753 :=
  ⟨3071261, 3073013, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1754 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1754^2 ∧ 1754^2 < q ∧ q-p < 1754 :=
  ⟨3074777, 3076529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1755 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1755^2 ∧ 1755^2 < q ∧ q-p < 1755 :=
  ⟨3078329, 3080029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1756 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1756^2 ∧ 1756^2 < q ∧ q-p < 1756 :=
  ⟨3081797, 3083537, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1757 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1757^2 ∧ 1757^2 < q ∧ q-p < 1757 :=
  ⟨3085297, 3087053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1758 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1758^2 ∧ 1758^2 < q ∧ q-p < 1758 :=
  ⟨3088837, 3090587, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1759 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1759^2 ∧ 1759^2 < q ∧ q-p < 1759 :=
  ⟨3092347, 3094099, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1760 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1760^2 ∧ 1760^2 < q ∧ q-p < 1760 :=
  ⟨3095893, 3097631, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1761 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1761^2 ∧ 1761^2 < q ∧ q-p < 1761 :=
  ⟨3099391, 3101141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1762 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1762^2 ∧ 1762^2 < q ∧ q-p < 1762 :=
  ⟨3102917, 3104669, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1763 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1763^2 ∧ 1763^2 < q ∧ q-p < 1763 :=
  ⟨3106421, 3108173, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1764 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1764^2 ∧ 1764^2 < q ∧ q-p < 1764 :=
  ⟨3109969, 3111721, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1765 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1765^2 ∧ 1765^2 < q ∧ q-p < 1765 :=
  ⟨3113483, 3115237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1766 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1766^2 ∧ 1766^2 < q ∧ q-p < 1766 :=
  ⟨3116999, 3118757, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1767 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1767^2 ∧ 1767^2 < q ∧ q-p < 1767 :=
  ⟨3120539, 3122299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1768 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1768^2 ∧ 1768^2 < q ∧ q-p < 1768 :=
  ⟨3124103, 3125831, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1769 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1769^2 ∧ 1769^2 < q ∧ q-p < 1769 :=
  ⟨3127633, 3129383, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1770 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1770^2 ∧ 1770^2 < q ∧ q-p < 1770 :=
  ⟨3131153, 3132907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1771 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1771^2 ∧ 1771^2 < q ∧ q-p < 1771 :=
  ⟨3134683, 3136447, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1772 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1772^2 ∧ 1772^2 < q ∧ q-p < 1772 :=
  ⟨3138221, 3139991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1773 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1773^2 ∧ 1773^2 < q ∧ q-p < 1773 :=
  ⟨3141763, 3143533, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1774 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1774^2 ∧ 1774^2 < q ∧ q-p < 1774 :=
  ⟨3145327, 3147077, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1775 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1775^2 ∧ 1775^2 < q ∧ q-p < 1775 :=
  ⟨3148883, 3150643, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1776 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1776^2 ∧ 1776^2 < q ∧ q-p < 1776 :=
  ⟨3152441, 3154187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1777 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1777^2 ∧ 1777^2 < q ∧ q-p < 1777 :=
  ⟨3155987, 3157751, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1778 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1778^2 ∧ 1778^2 < q ∧ q-p < 1778 :=
  ⟨3159517, 3161293, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1779 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1779^2 ∧ 1779^2 < q ∧ q-p < 1779 :=
  ⟨3163087, 3164851, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1780 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1780^2 ∧ 1780^2 < q ∧ q-p < 1780 :=
  ⟨3166679, 3168449, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1781 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1781^2 ∧ 1781^2 < q ∧ q-p < 1781 :=
  ⟨3170201, 3171967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1782 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1782^2 ∧ 1782^2 < q ∧ q-p < 1782 :=
  ⟨3173761, 3175531, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1783 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1783^2 ∧ 1783^2 < q ∧ q-p < 1783 :=
  ⟨3177329, 3179107, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1784 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1784^2 ∧ 1784^2 < q ∧ q-p < 1784 :=
  ⟨3180893, 3182657, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1785 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1785^2 ∧ 1785^2 < q ∧ q-p < 1785 :=
  ⟨3184469, 3186229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1786 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1786^2 ∧ 1786^2 < q ∧ q-p < 1786 :=
  ⟨3188033, 3189799, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1787 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1787^2 ∧ 1787^2 < q ∧ q-p < 1787 :=
  ⟨3191603, 3193381, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1788 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1788^2 ∧ 1788^2 < q ∧ q-p < 1788 :=
  ⟨3195169, 3196951, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1789 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1789^2 ∧ 1789^2 < q ∧ q-p < 1789 :=
  ⟨3198799, 3200543, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1790 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1790^2 ∧ 1790^2 < q ∧ q-p < 1790 :=
  ⟨3202319, 3204101, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1791 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1791^2 ∧ 1791^2 < q ∧ q-p < 1791 :=
  ⟨3205903, 3207689, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1792 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1792^2 ∧ 1792^2 < q ∧ q-p < 1792 :=
  ⟨3209509, 3211279, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1793 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1793^2 ∧ 1793^2 < q ∧ q-p < 1793 :=
  ⟨3213083, 3214867, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1794 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1794^2 ∧ 1794^2 < q ∧ q-p < 1794 :=
  ⟨3216649, 3218437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1795 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1795^2 ∧ 1795^2 < q ∧ q-p < 1795 :=
  ⟨3220267, 3222031, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1796 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1796^2 ∧ 1796^2 < q ∧ q-p < 1796 :=
  ⟨3223853, 3225647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1797 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1797^2 ∧ 1797^2 < q ∧ q-p < 1797 :=
  ⟨3227459, 3229231, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1798 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1798^2 ∧ 1798^2 < q ∧ q-p < 1798 :=
  ⟨3231023, 3232813, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1799 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1799^2 ∧ 1799^2 < q ∧ q-p < 1799 :=
  ⟨3234611, 3236407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1800 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1800^2 ∧ 1800^2 < q ∧ q-p < 1800 :=
  ⟨3238223, 3240019, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1801 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1801^2 ∧ 1801^2 < q ∧ q-p < 1801 :=
  ⟨3241817, 3243613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1802 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1802^2 ∧ 1802^2 < q ∧ q-p < 1802 :=
  ⟨3245423, 3247207, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1803 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1803^2 ∧ 1803^2 < q ∧ q-p < 1803 :=
  ⟨3249013, 3250811, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1804 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1804^2 ∧ 1804^2 < q ∧ q-p < 1804 :=
  ⟨3252631, 3254423, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1805 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1805^2 ∧ 1805^2 < q ∧ q-p < 1805 :=
  ⟨3256229, 3258029, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1806 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1806^2 ∧ 1806^2 < q ∧ q-p < 1806 :=
  ⟨3259843, 3261641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1807 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1807^2 ∧ 1807^2 < q ∧ q-p < 1807 :=
  ⟨3263551, 3265331, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1808 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1808^2 ∧ 1808^2 < q ∧ q-p < 1808 :=
  ⟨3267067, 3268871, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1809 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1809^2 ∧ 1809^2 < q ∧ q-p < 1809 :=
  ⟨3270691, 3272491, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1810 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1810^2 ∧ 1810^2 < q ∧ q-p < 1810 :=
  ⟨3274331, 3276103, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1811 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1811^2 ∧ 1811^2 < q ∧ q-p < 1811 :=
  ⟨3277943, 3279737, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1812 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1812^2 ∧ 1812^2 < q ∧ q-p < 1812 :=
  ⟨3281543, 3283349, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1813 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1813^2 ∧ 1813^2 < q ∧ q-p < 1813 :=
  ⟨3285181, 3286991, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1814 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1814^2 ∧ 1814^2 < q ∧ q-p < 1814 :=
  ⟨3288833, 3290641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1815 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1815^2 ∧ 1815^2 < q ∧ q-p < 1815 :=
  ⟨3292433, 3294233, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1816 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1816^2 ∧ 1816^2 < q ∧ q-p < 1816 :=
  ⟨3296047, 3297857, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1817 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1817^2 ∧ 1817^2 < q ∧ q-p < 1817 :=
  ⟨3299687, 3301499, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1818 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1818^2 ∧ 1818^2 < q ∧ q-p < 1818 :=
  ⟨3303337, 3305147, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1819 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1819^2 ∧ 1819^2 < q ∧ q-p < 1819 :=
  ⟨3306971, 3308777, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1820 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1820^2 ∧ 1820^2 < q ∧ q-p < 1820 :=
  ⟨3310639, 3312451, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1821 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1821^2 ∧ 1821^2 < q ∧ q-p < 1821 :=
  ⟨3314237, 3316057, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1822 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1822^2 ∧ 1822^2 < q ∧ q-p < 1822 :=
  ⟨3317887, 3319703, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1823 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1823^2 ∧ 1823^2 < q ∧ q-p < 1823 :=
  ⟨3321583, 3323399, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1824 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1824^2 ∧ 1824^2 < q ∧ q-p < 1824 :=
  ⟨3325159, 3326977, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1825 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1825^2 ∧ 1825^2 < q ∧ q-p < 1825 :=
  ⟨3328837, 3330641, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1826 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1826^2 ∧ 1826^2 < q ∧ q-p < 1826 :=
  ⟨3332489, 3334297, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1827 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1827^2 ∧ 1827^2 < q ∧ q-p < 1827 :=
  ⟨3336161, 3337931, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1828 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1828^2 ∧ 1828^2 < q ∧ q-p < 1828 :=
  ⟨3339797, 3341599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1829 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1829^2 ∧ 1829^2 < q ∧ q-p < 1829 :=
  ⟨3343421, 3345247, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1830 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1830^2 ∧ 1830^2 < q ∧ q-p < 1830 :=
  ⟨3347087, 3348913, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1831 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1831^2 ∧ 1831^2 < q ∧ q-p < 1831 :=
  ⟨3350741, 3352571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1832 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1832^2 ∧ 1832^2 < q ∧ q-p < 1832 :=
  ⟨3354409, 3356237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1833 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1833^2 ∧ 1833^2 < q ∧ q-p < 1833 :=
  ⟨3358067, 3359899, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1834 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1834^2 ∧ 1834^2 < q ∧ q-p < 1834 :=
  ⟨3361739, 3363571, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1835 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1835^2 ∧ 1835^2 < q ∧ q-p < 1835 :=
  ⟨3365423, 3367253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1836 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1836^2 ∧ 1836^2 < q ∧ q-p < 1836 :=
  ⟨3369073, 3370907, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1837 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1837^2 ∧ 1837^2 < q ∧ q-p < 1837 :=
  ⟨3372763, 3374599, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1838 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1838^2 ∧ 1838^2 < q ∧ q-p < 1838 :=
  ⟨3376453, 3378253, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1839 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1839^2 ∧ 1839^2 < q ∧ q-p < 1839 :=
  ⟨3380089, 3381923, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1840 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1840^2 ∧ 1840^2 < q ∧ q-p < 1840 :=
  ⟨3383773, 3385609, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1841 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1841^2 ∧ 1841^2 < q ∧ q-p < 1841 :=
  ⟨3387467, 3389299, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1842 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1842^2 ∧ 1842^2 < q ∧ q-p < 1842 :=
  ⟨3391163, 3392993, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1843 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1843^2 ∧ 1843^2 < q ∧ q-p < 1843 :=
  ⟨3394819, 3396661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1844 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1844^2 ∧ 1844^2 < q ∧ q-p < 1844 :=
  ⟨3398543, 3400361, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1845 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1845^2 ∧ 1845^2 < q ∧ q-p < 1845 :=
  ⟨3402211, 3404033, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1846 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1846^2 ∧ 1846^2 < q ∧ q-p < 1846 :=
  ⟨3405907, 3407743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1847 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1847^2 ∧ 1847^2 < q ∧ q-p < 1847 :=
  ⟨3409591, 3411433, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1848 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1848^2 ∧ 1848^2 < q ∧ q-p < 1848 :=
  ⟨3413279, 3415123, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1849 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1849^2 ∧ 1849^2 < q ∧ q-p < 1849 :=
  ⟨3416993, 3418829, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1850 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1850^2 ∧ 1850^2 < q ∧ q-p < 1850 :=
  ⟨3420653, 3422501, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1851 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1851^2 ∧ 1851^2 < q ∧ q-p < 1851 :=
  ⟨3424381, 3426217, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1852 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1852^2 ∧ 1852^2 < q ∧ q-p < 1852 :=
  ⟨3428137, 3429961, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1853 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1853^2 ∧ 1853^2 < q ∧ q-p < 1853 :=
  ⟨3431767, 3433613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1854 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1854^2 ∧ 1854^2 < q ∧ q-p < 1854 :=
  ⟨3435469, 3437321, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1855 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1855^2 ∧ 1855^2 < q ∧ q-p < 1855 :=
  ⟨3439193, 3441041, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1856 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1856^2 ∧ 1856^2 < q ∧ q-p < 1856 :=
  ⟨3442889, 3444739, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1857 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1857^2 ∧ 1857^2 < q ∧ q-p < 1857 :=
  ⟨3446609, 3448453, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1858 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1858^2 ∧ 1858^2 < q ∧ q-p < 1858 :=
  ⟨3450329, 3452179, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1859 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1859^2 ∧ 1859^2 < q ∧ q-p < 1859 :=
  ⟨3454081, 3455887, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1860 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1860^2 ∧ 1860^2 < q ∧ q-p < 1860 :=
  ⟨3457763, 3459601, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1861 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1861^2 ∧ 1861^2 < q ∧ q-p < 1861 :=
  ⟨3461509, 3463333, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1862 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1862^2 ∧ 1862^2 < q ∧ q-p < 1862 :=
  ⟨3465199, 3467053, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1863 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1863^2 ∧ 1863^2 < q ∧ q-p < 1863 :=
  ⟨3468961, 3470821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1864 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1864^2 ∧ 1864^2 < q ∧ q-p < 1864 :=
  ⟨3472643, 3474503, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1865 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1865^2 ∧ 1865^2 < q ∧ q-p < 1865 :=
  ⟨3476377, 3478229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1866 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1866^2 ∧ 1866^2 < q ∧ q-p < 1866 :=
  ⟨3480131, 3481967, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1867 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1867^2 ∧ 1867^2 < q ∧ q-p < 1867 :=
  ⟨3483839, 3485701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1868 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1868^2 ∧ 1868^2 < q ∧ q-p < 1868 :=
  ⟨3487597, 3489457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1869 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1869^2 ∧ 1869^2 < q ∧ q-p < 1869 :=
  ⟨3491311, 3493163, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1870 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1870^2 ∧ 1870^2 < q ∧ q-p < 1870 :=
  ⟨3495043, 3496901, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1871 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1871^2 ∧ 1871^2 < q ∧ q-p < 1871 :=
  ⟨3498811, 3500671, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1872 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1872^2 ∧ 1872^2 < q ∧ q-p < 1872 :=
  ⟨3502549, 3504407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1873 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1873^2 ∧ 1873^2 < q ∧ q-p < 1873 :=
  ⟨3506287, 3508139, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1874 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1874^2 ∧ 1874^2 < q ∧ q-p < 1874 :=
  ⟨3510029, 3511891, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1875 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1875^2 ∧ 1875^2 < q ∧ q-p < 1875 :=
  ⟨3513787, 3515639, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1876 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1876^2 ∧ 1876^2 < q ∧ q-p < 1876 :=
  ⟨3517531, 3519377, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1877 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1877^2 ∧ 1877^2 < q ∧ q-p < 1877 :=
  ⟨3521281, 3523141, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1878 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1878^2 ∧ 1878^2 < q ∧ q-p < 1878 :=
  ⟨3525043, 3526909, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1879 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1879^2 ∧ 1879^2 < q ∧ q-p < 1879 :=
  ⟨3528773, 3530647, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1880 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1880^2 ∧ 1880^2 < q ∧ q-p < 1880 :=
  ⟨3532531, 3534407, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1881 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1881^2 ∧ 1881^2 < q ∧ q-p < 1881 :=
  ⟨3536341, 3538187, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1882 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1882^2 ∧ 1882^2 < q ∧ q-p < 1882 :=
  ⟨3540067, 3541939, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1883 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1883^2 ∧ 1883^2 < q ∧ q-p < 1883 :=
  ⟨3543811, 3545693, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1884 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1884^2 ∧ 1884^2 < q ∧ q-p < 1884 :=
  ⟨3547591, 3549457, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1885 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1885^2 ∧ 1885^2 < q ∧ q-p < 1885 :=
  ⟨3551363, 3553229, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1886 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1886^2 ∧ 1886^2 < q ∧ q-p < 1886 :=
  ⟨3555121, 3556999, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1887 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1887^2 ∧ 1887^2 < q ∧ q-p < 1887 :=
  ⟨3558901, 3560779, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1888 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1888^2 ∧ 1888^2 < q ∧ q-p < 1888 :=
  ⟨3562681, 3564551, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1889 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1889^2 ∧ 1889^2 < q ∧ q-p < 1889 :=
  ⟨3566461, 3568337, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1890 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1890^2 ∧ 1890^2 < q ∧ q-p < 1890 :=
  ⟨3570227, 3572113, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1891 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1891^2 ∧ 1891^2 < q ∧ q-p < 1891 :=
  ⟨3574013, 3575893, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1892 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1892^2 ∧ 1892^2 < q ∧ q-p < 1892 :=
  ⟨3577793, 3579679, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1893 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1893^2 ∧ 1893^2 < q ∧ q-p < 1893 :=
  ⟨3581639, 3583529, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1894 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1894^2 ∧ 1894^2 < q ∧ q-p < 1894 :=
  ⟨3585347, 3587237, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1895 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1895^2 ∧ 1895^2 < q ∧ q-p < 1895 :=
  ⟨3589153, 3591047, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1896 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1896^2 ∧ 1896^2 < q ∧ q-p < 1896 :=
  ⟨3592969, 3594821, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1897 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1897^2 ∧ 1897^2 < q ∧ q-p < 1897 :=
  ⟨3596731, 3598613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1898 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1898^2 ∧ 1898^2 < q ∧ q-p < 1898 :=
  ⟨3600547, 3602437, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1899 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1899^2 ∧ 1899^2 < q ∧ q-p < 1899 :=
  ⟨3604313, 3606209, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1900 : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < 1900^2 ∧ 1900^2 < q ∧ q-p < 1900 :=
  ⟨3608117, 3610003, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem block_1751_1775 (k : ℕ) (hlo : 1751 ≤ k) (hhi : k ≤ 1775) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k := by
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

def H1 : Prop := ∀ k : ℕ, 1750 < k → k ≤ 1900 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

def H2 : Prop := ∀ k : ℕ, 1900 < k → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < k^2 ∧ k^2 < q ∧ q-p < k

theorem H1_holds : H1 := by
  intro k hlo hhi
  have hl : 1751 ≤ k := by omega
  exact of_range k hl hhi

theorem main : H1 → H2 → OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 1900
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a257230_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
